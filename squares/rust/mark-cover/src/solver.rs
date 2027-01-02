use rayon::prelude::*;
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use crate::cert::{CoreCert, LeafReason, ProofNode, SymmetryElem};
use crate::geom::{
    mul_div_euclid_i128, AngleMask, GeomTable, MAX_ANCHORS, MAX_CHUNKS, MAX_COARSE, MAX_RAYS,
};
use crate::marks::{canonical_mask, indices_to_mask, mask_to_indices, permute_mask};
use crate::poly::{is_strictly_tighter, Poly};

/// Build complete dyadic offset permutation of `0..n_dir` starting at offset 0.
fn build_dyadic_offsets(n_dir: usize) -> Vec<usize> {
    let mut order = Vec::with_capacity(n_dir);
    let mut seen = vec![false; n_dir];
    order.push(0);
    seen[0] = true;
    let half_semi = n_dir / 4;
    let mut step = (half_semi / 2).max(1);
    while step >= 1 {
        let mut off = step;
        while off <= half_semi {
            for cand in [off, n_dir - off] {
                if !seen[cand] {
                    seen[cand] = true;
                    order.push(cand);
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
        for cand in [off, n_dir - off] {
            if !seen[cand] {
                seen[cand] = true;
                order.push(cand);
            }
        }
    }
    debug_assert_eq!(order.len(), n_dir);
    order
}

/// Find the direction index in `0..n_dir` best aligned with `(dx, dy)` using exact `i128` arithmetic.
#[inline]
fn best_dir_exact(n_dir: usize, rx: &[i64], ry: &[i64], rl: &[i64], dx: i64, dy: i64) -> usize {
    let dx128 = dx as i128;
    let dy128 = dy as i128;
    let mut best_a = 0usize;
    let mut best_dot: i128 = -1;
    let mut best_len: i128 = 1;
    for a in 0..n_dir {
        let dot = dx128 * (rx[a] as i128) + dy128 * (ry[a] as i128);
        if dot > 0 {
            let l = rl[a] as i128;
            if best_dot < 0 || dot * best_len > best_dot * l {
                best_dot = dot;
                best_len = l;
                best_a = a;
            }
        }
    }
    best_a
}

/// Precomputed per-mark initial domains after C1 (board + reach), C2 (own mark), C4 (global Voronoi),
/// plus cached full-set C3 domains and C3 neighbor masks for fast core initialization.
#[derive(Debug, Clone)]
pub struct PrecomputedMarks {
    pub marks: Vec<[i64; 2]>,
    pub live: Vec<AngleMask>,
    pub polys: Vec<Vec<Poly>>, // [mark_idx][bin]
    /// Bitmask of marks `t != mi` that can ever be excluded by C3 for mark `mi`.
    pub c3_nbr_mask: Vec<u64>,
    /// Domains after applying C3 against ALL marks in `c3_nbr_mask[mi]`.
    pub c3_all_live: Vec<AngleMask>,
    pub c3_all_polys: Vec<Vec<Poly>>,
}

impl PrecomputedMarks {
    /// Precompute C1 + C2 + C4 domains (and full-set C3 cache) for all marks in parallel.
    pub fn build(marks: &[[i64; 2]], geom: &GeomTable) -> Self {
        let m = marks.len();
        let k = geom.k;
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

        let results: Vec<(AngleMask, Vec<Poly>, AngleMask, Vec<Poly>)> = (0..m)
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
    live: &mut AngleMask,
    polys: &mut [Poly],
) {
    if nbr_mask == 0 || live.is_empty() {
        return;
    }
    let [mx, my] = all_marks[mi];
    let k = geom.k;
    let ws = live.words64();
    for wi in 0..geom.n_words {
        let mut bits = ws[wi];
        let base_b = wi << 6;
        while bits != 0 {
            let b = base_b + bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let rays = geom.incident_rays(b);
            let mut p = polys[b];
            let hw_b = &geom.half_width_quad_flat[b * k..(b + 1) * k];
            let mut nm = nbr_mask;
            while nm != 0 {
                let t = nm.trailing_zeros() as usize;
                nm &= nm - 1;
                let dx = mx - all_marks[t][0];
                let dy = my - all_marks[t][1];
                let (bx0, bx1, by0, by1) = p.bbox();
                let mut already_sep = false;
                let mut hps = [(0i64, 0i64, 0i128); 8];
                for (idx, &j) in rays.iter().enumerate() {
                    let rx = geom.ray_x[j];
                    let ry = geom.ray_y[j];
                    let d_dot = (dx as i128) * (rx as i128) + (dy as i128) * (ry as i128);
                    let rhs = (hw_b[j % k] as i128) - d_dot;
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
                live.clear(b);
                polys[b] = Poly::EMPTY;
            } else {
                polys[b] = p;
            }
        }
    }
}

/// Exact C1 + C2 + C4 initialization for a single global mark `mi`.
pub fn compute_mark_c1_c2_c4(
    mi: usize,
    marks: &[[i64; 2]],
    geom: &GeomTable,
) -> (AngleMask, Vec<Poly>) {
    let k = geom.k;
    let n_rays = 4 * k;
    let [mx, my] = marks[mi];
    let h = geom.half_board;
    let r = geom.own_radius as i128;
    let close_dist = 2 * geom.unit;

    let close_marks: Vec<[i64; 2]> = marks
        .iter()
        .enumerate()
        .filter(|&(j, &[jx, jy])| {
            j != mi && (mx - jx).abs() <= close_dist && (my - jy).abs() <= close_dist
        })
        .map(|(_, &pt)| pt)
        .collect();

    let mut live = AngleMask::EMPTY;
    let mut polys = vec![Poly::EMPTY; k];

    for b in 0..k {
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
                if d_r0 < 0 && d_r1 < 0 {
                    continue;
                }
                let j0p = (j0 + k) % n_rays;
                let j1p = (j1 + k) % n_rays;

                let mut pq = p;
                pq = pq.clip_union(&[
                    (2 * geom.ray_x[j0], 2 * geom.ray_y[j0], -d_r0),
                    (2 * geom.ray_x[j1], 2 * geom.ray_y[j1], -d_r1),
                ]);
                if pq.is_empty() {
                    continue;
                }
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
            live.set(b);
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
    /// Close neighbor pairs within `core_marks`: `(local_t, best_anchor_idx, best_coarse_idx)`.
    pub neighbors: Vec<Vec<(usize, usize, usize)>>,
    /// Canonical dyadic offset permutations around offset 0 (zero per-pair Vec allocations!).
    pub dyadic_anc_offsets: Vec<usize>,
    pub dyadic_coarse_offsets: Vec<usize>,
    /// Canonical horizontal lines (y = c) and vertical lines (x = c) + near-square bitmasks.
    pub h_lines: Vec<i64>,
    pub h_near: Vec<u64>,
    pub v_lines: Vec<i64>,
    pub v_near: Vec<u64>,
    /// Max possible outer half-extent over all endpoints: ceil(U*sqrt(2)/2).
    pub max_xout: i64,
    pub max_reach_plus_u: i64,
}

impl<'a> CoreContext<'a> {
    pub fn new(core_marks: &[usize], marks: &[[i64; 2]], geom: &'a GeomTable) -> Self {
        let nc = core_marks.len();
        let occ_mask = indices_to_mask(core_marks);
        let coords: Vec<[i64; 2]> = core_marks.iter().map(|&mi| marks[mi]).collect();
        let reach_sum = (2 * geom.own_radius + geom.unit) as i128;
        let pair_dist_sq = 2 * reach_sum * reach_sum;
        let n_anc = geom.n_anchors;
        let n_coarse = geom.n_coarse;

        let dyadic_anc_offsets = build_dyadic_offsets(n_anc);
        let dyadic_coarse_offsets = build_dyadic_offsets(n_coarse);

        let mut neighbors = vec![Vec::new(); nc];
        for i in 0..nc {
            for j in 0..nc {
                if i == j {
                    continue;
                }
                let dx = coords[j][0] - coords[i][0];
                let dy = coords[j][1] - coords[i][1];
                let dist_sq = (dx as i128) * (dx as i128) + (dy as i128) * (dy as i128);
                if dist_sq <= pair_dist_sq {
                    let best_a =
                        best_dir_exact(n_anc, &geom.anchor_rx, &geom.anchor_ry, &geom.anchor_rl, dx, dy);
                    let best_c =
                        best_dir_exact(n_coarse, &geom.coarse_rx, &geom.coarse_ry, &geom.coarse_rl, dx, dy);
                    neighbors[i].push((j, best_a, best_c));
                }
            }
        }

        let (h_lines, v_lines) = canonical_lines(&coords, geom.unit, geom.half_board);
        let max_xout = geom.end_xout.iter().copied().max().unwrap_or(geom.unit);
        let max_reach_plus_u = geom.unit + geom.own_reach.iter().copied().max().unwrap_or(geom.unit);

        let build_near = |lines: &[i64], is_x: bool| -> Vec<u64> {
            lines
                .iter()
                .map(|&c| {
                    let mut mask = 0u64;
                    for s in 0..nc {
                        let mc = if is_x { coords[s][0] } else { coords[s][1] };
                        if (mc - c).abs() <= max_reach_plus_u {
                            mask |= 1u64 << s;
                        }
                    }
                    mask
                })
                .collect()
        };
        let h_near = build_near(&h_lines, false);
        let v_near = build_near(&v_lines, true);

        Self {
            geom,
            core_marks: core_marks.to_vec(),
            occ_mask,
            coords,
            neighbors,
            dyadic_anc_offsets,
            dyadic_coarse_offsets,
            h_lines,
            h_near,
            v_lines,
            v_near,
            max_xout,
            max_reach_plus_u,
        }
    }
}

/// Pre-allocated per-core scratch buffers reused across all propagation & probe calls
/// (eliminates hundreds of thousands of `Vec` allocs and >128KB `mmap` page-faults for K=256!).
pub struct PropScratch {
    s_inc: Vec<i64>,
    s_c: Vec<i64>,
    s_env: Vec<i64>,
    s_all_anc: Vec<i64>,
    s_all_cache: Vec<i64>,
    s_all_lb_cache: Vec<i64>,
    active_c: Vec<(usize, i64, i64, i64, i64)>,       // (a_mod, rx, ry, base, tol)
    active_anchors: Vec<(usize, i64, i64, i64, i64)>, // (a_mod, rx, ry, base, tol)
    dip_sectors: Vec<usize>,
    pair_dip_rays: Vec<(usize, i64, i64, i64, i64)>,  // (j_mod, rx, ry, base, tol)
    sector_active: Vec<bool>,
    pair_gen: u32,
    pair_inc_gen: Vec<u32>,
    pair_inc_base: Vec<i64>,
    pair_all_gen: Vec<u32>,
    pair_all_base: Vec<i64>,
    chunk_bbox: [[i32; 4]; MAX_CHUNKS],
    chunk_active: [bool; MAX_CHUNKS],
}

impl PropScratch {
    pub fn new(geom: &GeomTable) -> Self {
        let n_rays = 4 * geom.k;
        let n_anc = geom.n_anchors;
        let n_c = geom.n_coarse;
        Self {
            s_inc: vec![i64::MAX; n_rays],
            s_c: vec![i64::MAX; n_c],
            s_env: vec![i64::MAX; n_anc],
            s_all_anc: vec![i64::MAX; n_anc],
            s_all_cache: vec![i64::MAX; n_rays],
            s_all_lb_cache: vec![i64::MAX; n_rays],
            active_c: Vec::with_capacity(n_c),
            active_anchors: Vec::with_capacity(n_anc),
            dip_sectors: Vec::with_capacity(n_anc),
            pair_dip_rays: Vec::with_capacity(n_rays),
            sector_active: vec![false; n_anc],
            pair_gen: 0,
            pair_inc_gen: vec![0u32; n_rays],
            pair_inc_base: vec![i64::MAX; n_rays],
            pair_all_gen: vec![0u32; n_rays],
            pair_all_base: vec![i64::MAX; n_rays],
            chunk_bbox: [[0i32; 4]; MAX_CHUNKS],
            chunk_active: [false; MAX_CHUNKS],
        }
    }

    #[inline]
    fn bump_pair_gen(&mut self) -> u32 {
        self.pair_gen = self.pair_gen.wrapping_add(1);
        if self.pair_gen == 0 {
            self.pair_inc_gen.fill(0);
            self.pair_all_gen.fill(0);
            self.pair_gen = 1;
        }
        self.pair_gen
    }
}

/// Mutable search state for all squares in a core (single flat allocation for fast copy_from/cloning).
#[derive(Debug, Clone)]
pub struct DomainState {
    pub k: usize,
    pub n_words: usize,
    pub live: Vec<AngleMask>,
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
            n_words: ctx.geom.n_words,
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

    /// Zero-allocation in-place copy from `src` (avoids glibc `mmap`/page-faults on 714KB K=256 states!).
    #[inline]
    pub fn copy_from(&mut self, src: &Self) {
        self.k = src.k;
        self.n_words = src.n_words;
        self.live.copy_from_slice(&src.live);
        self.polys.copy_from_slice(&src.polys);
        self.bboxes.copy_from_slice(&src.bboxes);
        self.bbox_dirty = src.bbox_dirty;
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
    pub fn get_bbox(&mut self, s: usize) -> Option<(i32, i32, i32, i32)> {
        if self.live[s].is_empty() {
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
        let m = self.live[s];
        if m.is_empty() {
            return None;
        }
        if (self.bbox_dirty & (1u64 << s)) == 0 {
            let [x0, x1, y0, y1] = self.bboxes[s];
            return Some((x0, x1, y0, y1));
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
                x0 = x0.min(bx0);
                x1 = x1.max(bx1);
                y0 = y0.min(by0);
                y1 = y1.max(by1);
            }
        }
        Some((x0, x1, y0, y1))
    }

    /// Apply a branch half-space / bin restriction to local square `sq`.
    pub fn apply_branch(&mut self, sq: usize, kind: u8, thresh: i64, is_left: bool) {
        let base = sq * self.k;
        self.bbox_dirty |= 1u64 << sq;
        if kind == 0 {
            let t = thresh.clamp(0, self.k as i64) as usize;
            let mask = AngleMask::mask_below(t);
            let keep = if is_left { mask } else { !mask };
            let dead = self.live[sq].and_not(keep);
            self.live[sq] &= keep;
            let ws = dead.words64();
            for wi in 0..self.n_words {
                let mut bits = ws[wi];
                let base_b = wi << 6;
                while bits != 0 {
                    let b = base_b + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    self.polys[base + b] = Poly::EMPTY;
                }
            }
            return;
        }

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

        let ws = self.live[sq].words64();
        for wi in 0..self.n_words {
            let mut bits = ws[wi];
            let base_b = wi << 6;
            while bits != 0 {
                let bin = base_b + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let next = self.polys[base + bin].clip_halfplane(ha, hb, hc, true);
                if next.is_empty() {
                    self.live[sq].clear(bin);
                    self.polys[base + bin] = Poly::EMPTY;
                } else {
                    self.polys[base + bin] = next;
                }
            }
        }
    }

    /// Compute guaranteed chord lower bound of local square `s` on line `coord = c`.
    #[inline]
    pub fn square_chord_lb(&self, ctx: &CoreContext, s: usize, is_vertical: bool, c: i64) -> i64 {
        let m = self.live[s];
        if m.is_empty() {
            return i64::MAX / 64;
        }
        let m_coord = if is_vertical {
            ctx.coords[s][0]
        } else {
            ctx.coords[s][1]
        };
        if (self.bbox_dirty & (1u64 << s)) == 0 {
            let [bx0, bx1, by0, by1] = self.bboxes[s];
            let (lo, hi) = if is_vertical {
                (m_coord + bx0 as i64, m_coord + bx1 as i64)
            } else {
                (m_coord + by0 as i64, m_coord + by1 as i64)
            };
            if lo >= c + ctx.max_xout || hi <= c - ctx.max_xout {
                return 0;
            }
        }
        let base = s * self.k;
        // Quick-check extremal angle bins first (0° and 90° have minimum half-extent U/2,
        // so most zero-chord squares exit in 1-2 evaluations instead of scanning all 256 bins!).
        let b_first = m.first_bit().unwrap();
        let eval_bin = |b: usize| -> i64 {
            let (x0, x1, y0, y1) = self.polys[base + b].bbox();
            let (lo, hi) = if is_vertical {
                (m_coord + x0 as i64, m_coord + x1 as i64)
            } else {
                (m_coord + y0 as i64, m_coord + y1 as i64)
            };
            let delta = (lo - c).abs().max((hi - c).abs());
            ctx.geom.chord_lb(b, delta)
        };
        let mut best_min = eval_bin(b_first);
        if best_min == 0 {
            return 0;
        }
        let b_last = m.last_bit().unwrap();
        if b_last != b_first {
            let lb_last = eval_bin(b_last);
            if lb_last == 0 {
                return 0;
            }
            if lb_last < best_min {
                best_min = lb_last;
            }
        }
        let ws = m.words64();
        for wi in 0..self.n_words {
            let mut bits = ws[wi];
            let base_b = wi << 6;
            while bits != 0 {
                let b = base_b + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                if b == b_first || b == b_last {
                    continue;
                }
                let lb = eval_bin(b);
                if lb < best_min {
                    best_min = lb;
                    if best_min == 0 {
                        return 0;
                    }
                }
            }
        }
        best_min
    }
}

/// Propagate SAT pairwise separation + canonical H/V chord line cuts & forbidden slabs to fixpoint.
pub fn propagate(ctx: &CoreContext, state: &mut DomainState) -> Option<LeafReason> {
    propagate_from(ctx, state, None)
}

/// Ultra-fast 100% sound coarse Phase A propagation using `n_coarse = 32` all-sector anchors
/// (~14 active anchors per pair) and O(N_CHUNKS) chunk `s_all_lb`.
fn propagate_coarse(
    ctx: &CoreContext,
    state: &mut DomainState,
    sc: &mut PropScratch,
    dirty_sq: Option<usize>,
    max_rounds: usize,
) -> Option<LeafReason> {
    let nc = ctx.core_marks.len();
    let geom = ctx.geom;
    let k = geom.k;
    let n_words = geom.n_words;
    let n_rays = 4 * k;
    let n_c = geom.n_coarse;
    let c_per_quad = geom.coarse_per_quad;
    let c_stride = geom.coarse_stride;
    let n_chunks = geom.n_chunks;
    let board_len = 2 * geom.half_board;
    let wc_quad = &geom.w_coarse_quad_flat;
    let hw_quad = &geom.half_width_quad_flat;
    let all_sq_mask: u64 = if nc >= 64 { u64::MAX } else { (1u64 << nc) - 1 };

    let mut dirty: u64 = match dirty_sq {
        Some(sq) => 1u64 << sq,
        None => all_sq_mask,
    };

    for round in 0..max_rounds {
        let mut any_changed = false;
        let mut any_bin_died = false;
        let mut max_drop: i64 = 0;
        let mut next_dirty: u64 = 0;

        for step_idx in 0..nc {
            let s1 = if round % 2 == 0 {
                step_idx
            } else {
                nc - 1 - step_idx
            };
            if (dirty & (1u64 << s1)) == 0 {
                continue;
            }
            let l1 = state.live[s1];
            if l1.is_empty() {
                return Some(LeafReason::EmptyDomain { sq: s1 });
            }
            let base1 = s1 * k;
            let [mx1, my1] = ctx.coords[s1];
            let Some((s1_x0, s1_x1, s1_y0, s1_y1)) = state.get_bbox(s1) else {
                return Some(LeafReason::EmptyDomain { sq: s1 });
            };
            let c1x = ((s1_x0 as i64) + (s1_x1 as i64)) / 2;
            let c1y = ((s1_y0 as i64) + (s1_y1 as i64)) / 2;

            for j in 0..n_rays {
                let j_mod = j % k;
                let b_a = j_mod;
                let b_b = if b_a == 0 { k - 1 } else { b_a - 1 };
                let mut best = i64::MAX;
                if l1.contains(b_a) {
                    let v = state.polys[base1 + b_a].min_proj_i64(geom.ray_x[j], geom.ray_y[j])
                        + hw_quad[b_a * k + j_mod];
                    if v < best {
                        best = v;
                    }
                }
                if l1.contains(b_b) {
                    let v = state.polys[base1 + b_b].min_proj_i64(geom.ray_x[j], geom.ray_y[j])
                        + hw_quad[b_b * k + j_mod];
                    if v < best {
                        best = v;
                    }
                }
                sc.s_inc[j] = best;
                sc.s_all_lb_cache[j] = i64::MAX;
            }

            for m in 0..n_c {
                sc.s_c[m] = sc.s_inc[m * c_stride];
            }
            if c_stride > 1 {
                for m in 0..n_c {
                    let m_next = (m + 1) % n_c;
                    let ja = m * c_stride;
                    let jb = m_next * c_stride;
                    let mut any_int = false;
                    for off in 1..c_stride {
                        if sc.s_inc[ja + off] != i64::MAX {
                            any_int = true;
                            break;
                        }
                    }
                    if !any_int {
                        continue;
                    }
                    let si_a = sc.s_inc[ja];
                    let si_b = sc.s_inc[jb];
                    let (sa, sb) = if si_a != i64::MAX && si_b != i64::MAX {
                        let sa0 = si_a as i128;
                        let sb0 = si_b as i128;
                        let mut max_du = 0i128;
                        for off in 1..c_stride {
                            let j = ja + off;
                            let si = sc.s_inc[j];
                            if si == i64::MAX {
                                continue;
                            }
                            let exc = geom.c_cone_a[j] * sa0 + geom.c_cone_b[j] * sb0
                                - geom.c_cone_d[j] * (si as i128);
                            if exc > 0 {
                                let du = (exc + geom.c_cone_den[j] - 1) / geom.c_cone_den[j];
                                if du > max_du {
                                    max_du = du;
                                }
                            }
                        }
                        (
                            (sa0 - max_du * (geom.coarse_rl[m] as i128)) as i64,
                            (sb0 - max_du * (geom.coarse_rl[m_next] as i128)) as i64,
                        )
                    } else {
                        let mut best_a = i64::MAX;
                        let mut best_b = i64::MAX;
                        for off in 1..c_stride {
                            let j = ja + off;
                            let si = sc.s_inc[j];
                            if si == i64::MAX {
                                continue;
                            }
                            let s_cent = (si - (c1x * geom.ray_x[j] + c1y * geom.ray_y[j])) as i128;
                            let va =
                                mul_div_euclid_i128(s_cent, geom.c_cone_num_a[j], geom.c_cone_den_a[j])
                                    as i64;
                            let vb =
                                mul_div_euclid_i128(s_cent, geom.c_cone_num_b[j], geom.c_cone_den_b[j])
                                    as i64;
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
                    if sa < sc.s_c[m] {
                        sc.s_c[m] = sa;
                    }
                    if sb < sc.s_c[m_next] {
                        sc.s_c[m_next] = sb;
                    }
                }
            }

            for c in 0..n_chunks {
                let cm = l1 & geom.chunk_masks[c];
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

            for &(s2, _, best_c) in &ctx.neighbors[s1] {
                let l2 = state.live[s2];
                if l2.is_empty() {
                    return Some(LeafReason::EmptyDomain { sq: s2 });
                }
                let base2 = s2 * k;
                let [mx2, my2] = ctx.coords[s2];
                let dmx = mx2 - mx1;
                let dmy = my2 - my1;
                let Some((s2_x0, s2_x1, s2_y0, s2_y1)) = state.get_bbox(s2) else {
                    return Some(LeafReason::EmptyDomain { sq: s2 });
                };

                sc.active_c.clear();
                let mut pair_sep = false;
                for &off in &ctx.dyadic_coarse_offsets {
                    let mut a = best_c + off;
                    if a >= n_c {
                        a -= n_c;
                    }
                    let sa = sc.s_c[a];
                    if sa == i64::MAX {
                        continue;
                    }
                    let rx = geom.coarse_rx[a];
                    let ry = geom.coarse_ry[a];
                    let base = sa - (dmx * rx + dmy * ry);
                    let tol = (rx.abs() + ry.abs()) << 2;
                    let min_p2 = (if rx >= 0 { s2_x0 } else { s2_x1 } as i64) * rx
                        + (if ry >= 0 { s2_y0 } else { s2_y1 } as i64) * ry;
                    if min_p2 >= geom.max_w_coarse[a] + base - tol {
                        pair_sep = true;
                        break;
                    }
                    let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
                        + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                    if max_p2 >= geom.min_w_coarse[a] + base - tol {
                        sc.active_c.push((a % c_per_quad, rx, ry, base, tol));
                    }
                }
                if pair_sep {
                    continue;
                }

                let pair_gen = sc.bump_pair_gen();
                let mut last_sep_ci: usize = usize::MAX;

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
                        let wc_b2 = &wc_quad[b2 * c_per_quad..(b2 + 1) * c_per_quad];
                        let hw_b2 = &hw_quad[b2 * k..(b2 + 1) * k];

                        let mut vx = [poly2.verts[0][0] as i64; 8];
                        let mut vy = [poly2.verts[0][1] as i64; 8];
                        for i in 1..nv {
                            vx[i] = poly2.verts[i][0] as i64;
                            vy[i] = poly2.verts[i][1] as i64;
                        }

                        if last_sep_ci < sc.active_c.len() {
                            let (a_mod, rx, ry, base, tol) = sc.active_c[last_sep_ci];
                            let thresh_tol = wc_b2[a_mod] + base - tol;
                            let mut all_ok = true;
                            for vi in 0..nv {
                                if vx[vi] * rx + vy[vi] * ry < thresh_tol {
                                    all_ok = false;
                                    break;
                                }
                            }
                            if all_ok {
                                continue;
                            }
                        }

                        let mut anchor_cov = [0u8; MAX_COARSE];
                        let mut cov_all = 0u8;
                        if nv <= 4 {
                            let (vx0, vx1, vx2, vx3) = (vx[0], vx[1], vx[2], vx[3]);
                            let (vy0, vy1, vy2, vy3) = (vy[0], vy[1], vy[2], vy[3]);
                            for (ai, &(a_mod, rx, ry, base, tol)) in sc.active_c.iter().enumerate() {
                                let thresh_tol = wc_b2[a_mod] + base - tol;
                                let cmask = (((vx0 * rx + vy0 * ry >= thresh_tol) as u8)
                                    | (((vx1 * rx + vy1 * ry >= thresh_tol) as u8) << 1)
                                    | (((vx2 * rx + vy2 * ry >= thresh_tol) as u8) << 2)
                                    | (((vx3 * rx + vy3 * ry >= thresh_tol) as u8) << 3))
                                    & all_mask;
                                anchor_cov[ai] = cmask;
                                cov_all |= cmask;
                                if cov_all == all_mask {
                                    if cmask == all_mask {
                                        last_sep_ci = ai;
                                    }
                                    break;
                                }
                            }
                        } else {
                            let (vx0, vx1, vx2, vx3) = (vx[0], vx[1], vx[2], vx[3]);
                            let (vx4, vx5, vx6, vx7) = (vx[4], vx[5], vx[6], vx[7]);
                            let (vy0, vy1, vy2, vy3) = (vy[0], vy[1], vy[2], vy[3]);
                            let (vy4, vy5, vy6, vy7) = (vy[4], vy[5], vy[6], vy[7]);
                            for (ai, &(a_mod, rx, ry, base, tol)) in sc.active_c.iter().enumerate() {
                                let thresh_tol = wc_b2[a_mod] + base - tol;
                                let cmask = (((vx0 * rx + vy0 * ry >= thresh_tol) as u8)
                                    | (((vx1 * rx + vy1 * ry >= thresh_tol) as u8) << 1)
                                    | (((vx2 * rx + vy2 * ry >= thresh_tol) as u8) << 2)
                                    | (((vx3 * rx + vy3 * ry >= thresh_tol) as u8) << 3)
                                    | (((vx4 * rx + vy4 * ry >= thresh_tol) as u8) << 4)
                                    | (((vx5 * rx + vy5 * ry >= thresh_tol) as u8) << 5)
                                    | (((vx6 * rx + vy6 * ry >= thresh_tol) as u8) << 6)
                                    | (((vx7 * rx + vy7 * ry >= thresh_tol) as u8) << 7))
                                    & all_mask;
                                anchor_cov[ai] = cmask;
                                cov_all |= cmask;
                                if cov_all == all_mask {
                                    if cmask == all_mask {
                                        last_sep_ci = ai;
                                    }
                                    break;
                                }
                            }
                        }
                        if cov_all == all_mask {
                            continue;
                        }
                        let mut uncovered = all_mask & !cov_all;

                        let inc2 = geom.incident_rays(b2);
                        let mut inc2_thresh = [i64::MAX; 8];
                        for (idx, &j) in inc2.iter().enumerate() {
                            let j_mod = j % k;
                            let base = if sc.pair_all_gen[j] == pair_gen {
                                sc.pair_all_base[j]
                            } else {
                                sc.pair_all_gen[j] = pair_gen;
                                let rx = geom.ray_x[j];
                                let ry = geom.ray_y[j];
                                let dm_dot = dmx * rx + dmy * ry;
                                let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
                                    + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                                let min_p1 = (if rx >= 0 { s1_x0 } else { s1_x1 } as i64) * rx
                                    + (if ry >= 0 { s1_y0 } else { s1_y1 } as i64) * ry;
                                let bval = if dm_dot + max_p2 - min_p1 < 2 * geom.min_half_width_quad[j_mod]
                                {
                                    i64::MAX
                                } else {
                                    let mut sa = sc.s_all_lb_cache[j];
                                    if sa == i64::MAX {
                                        let mut lb = sc.s_inc[j];
                                        for c in 0..n_chunks {
                                            if !sc.chunk_active[c] {
                                                continue;
                                            }
                                            let [cx0, cx1, cy0, cy1] = sc.chunk_bbox[c];
                                            let mp = (if rx >= 0 { cx0 } else { cx1 } as i64) * rx
                                                + (if ry >= 0 { cy0 } else { cy1 } as i64) * ry;
                                            let v = mp + geom.chunk_min_w_quad[c][j_mod];
                                            if v < lb {
                                                lb = v;
                                            }
                                        }
                                        sa = lb;
                                        sc.s_all_lb_cache[j] = sa;
                                    }
                                    let b = sa - dm_dot;
                                    if max_p2 >= geom.min_half_width_quad[j_mod] + b {
                                        b
                                    } else {
                                        i64::MAX
                                    }
                                };
                                sc.pair_all_base[j] = bval;
                                bval
                            };
                            if base == i64::MAX {
                                continue;
                            }
                            let rx = geom.ray_x[j];
                            let ry = geom.ray_y[j];
                            let thresh = hw_b2[j_mod] + base;
                            let thresh_tol = thresh - ((rx.abs() + ry.abs()) << 2);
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
                        if uncovered == 0 {
                            continue;
                        }

                        let covered_mask = all_mask & !uncovered;
                        if covered_mask == 0 {
                            state.live[s2].clear(b2);
                            state.polys[base2 + b2] = Poly::EMPTY;
                            state.bbox_dirty |= 1u64 << s2;
                            any_changed = true;
                            any_bin_died = true;
                            next_dirty |= 1u64 << s2;
                            if state.live[s2].is_empty() {
                                return Some(LeafReason::EmptyDomain { sq: s2 });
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
                            for (ai, &(a_mod, rx, ry, base, _tol)) in sc.active_c.iter().enumerate() {
                                let cm = anchor_cov[ai];
                                if (cm & trans_in_mask) == 0 {
                                    continue;
                                }
                                let thresh = wc_b2[a_mod] + base;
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
                            state.live[s2].clear(b2);
                            state.polys[base2 + b2] = Poly::EMPTY;
                            state.bbox_dirty |= 1u64 << s2;
                            any_changed = true;
                            any_bin_died = true;
                            next_dirty |= 1u64 << s2;
                            if state.live[s2].is_empty() {
                                return Some(LeafReason::EmptyDomain { sq: s2 });
                            }
                        } else if next != poly2 {
                            let drop = poly2.bbox_perim() - next.bbox_perim();
                            state.polys[base2 + b2] = next;
                            state.bbox_dirty |= 1u64 << s2;
                            if drop > max_drop {
                                max_drop = drop;
                            }
                            if drop >= 20_000 {
                                any_changed = true;
                                next_dirty |= 1u64 << s2;
                            }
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

        // Quick line-cut check inside coarse Phase A using precomputed near-square bitmasks.
        for &(is_vertical, lines, near_masks) in &[
            (false, &ctx.h_lines, &ctx.h_near),
            (true, &ctx.v_lines, &ctx.v_near),
        ] {
            for (li, &c) in lines.iter().enumerate() {
                let mut sm = near_masks[li];
                let mut total: i64 = 0;
                while sm != 0 {
                    let s = sm.trailing_zeros() as usize;
                    sm &= sm - 1;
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

        if !any_changed || (!any_bin_died && max_drop < 100_000) {
            break;
        }
        dirty = next_dirty;
    }

    None
}

/// Propagation precision tier:
/// - `Fast` (0): fast sweep (`min_drop=6000, zeno=7/14000, smooth_du=5000`)
/// - `Tight` (1): dip-exact (`min_drop=2000, zeno=14/4000, smooth_du=1500`)
/// - `Exact` (2): full raw-ray exact convergence (`min_drop=1, zeno=48/1, smooth_du=-1`)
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
    let mut scratch = PropScratch::new(ctx.geom);
    propagate_from_tier_with_scratch(ctx, state, &mut scratch, dirty_sq, tier)
}

pub fn propagate_from_tier_with_scratch(
    ctx: &CoreContext,
    state: &mut DomainState,
    sc: &mut PropScratch,
    dirty_sq: Option<usize>,
    tier: PropTier,
) -> Option<LeafReason> {
    let nc = ctx.core_marks.len();
    let geom = ctx.geom;
    let all_sq_mask: u64 = if nc >= 64 { u64::MAX } else { (1u64 << nc) - 1 };

    for s in 0..nc {
        if state.live[s].is_empty() {
            return Some(LeafReason::EmptyDomain { sq: s });
        }
    }

    // Two-phase coarse-to-fine on fresh root ONLY (child domains are already tight).
    let dirty = if dirty_sq.is_none() && nc > 8 && geom.coarse_stride > geom.anchor_stride {
        if let Some(leaf) = propagate_coarse(ctx, state, sc, None, 5) {
            return Some(leaf);
        }
        all_sq_mask
    } else {
        match dirty_sq {
            Some(sq) => 1u64 << sq,
            None => all_sq_mask,
        }
    };

    let (leaf, _, _) = propagate_exact_rounds(ctx, state, sc, dirty, 0, 48, true, tier);
    leaf
}

/// Run up to `max_rounds` of exact anchor-envelope + dip-exact SAT + chord-sum propagation.
/// Returns `(leaf_opt, next_dirty_mask, converged)` so lookahead probes resume with zero duplicate work.
#[allow(clippy::too_many_arguments)]
fn propagate_exact_rounds(
    ctx: &CoreContext,
    state: &mut DomainState,
    sc: &mut PropScratch,
    mut dirty: u64,
    start_round: usize,
    max_rounds: usize,
    run_extra_lines: bool,
    tier: PropTier,
) -> (Option<LeafReason>, u64, bool) {
    let nc = ctx.core_marks.len();
    let geom = ctx.geom;
    let k = geom.k;
    let n_words = geom.n_words;
    let n_rays = 4 * k;
    let n_anc = geom.n_anchors;
    let anc_per_quad = geom.anchors_per_quad;
    let anc_stride = geom.anchor_stride;
    let n_chunks = geom.n_chunks;
    let board_len = 2 * geom.half_board;
    let all_sq_mask: u64 = if nc >= 64 { u64::MAX } else { (1u64 << nc) - 1 };

    for s in 0..nc {
        if state.live[s].is_empty() {
            return (Some(LeafReason::EmptyDomain { sq: s }), dirty, true);
        }
    }

    let sectors_per_quad = anc_per_quad;
    let hw_quad = &geom.half_width_quad_flat;
    let we_quad = &geom.w_env_quad_flat;
    let (min_drop_dirty, zeno_round, zeno_drop): (i64, usize, i64) = if nc <= 8 {
        (1_000, 48, 1)
    } else {
        match tier {
            PropTier::Fast => (6_000, 7, 14_000),
            PropTier::Tight => (2_000, 14, 4_000),
            PropTier::Exact => (1, 48, 1),
        }
    };
    let tol_mult: i64 = match tier {
        PropTier::Fast => 4,
        PropTier::Tight => 2,
        PropTier::Exact => 0,
    };
    let mut converged = false;
    let mut lines_dirty_mask = all_sq_mask;

    for round in start_round..(start_round + max_rounds) {
        let mut any_changed = false;
        let mut any_bin_died = false;
        let mut max_drop: i64 = 0;
        let mut next_dirty: u64 = 0;
        let mut round_changed_mask: u64 = if round == start_round {
            lines_dirty_mask
        } else {
            0
        };

        // --- 1. Pairwise SAT propagation (symmetric Gauss-Seidel + positive-cone envelope) ---
        for step_idx in 0..nc {
            let s1 = if round % 2 == 0 {
                step_idx
            } else {
                nc - 1 - step_idx
            };
            if (dirty & (1u64 << s1)) == 0 {
                continue;
            }
            let l1 = state.live[s1];
            if l1.is_empty() {
                return (Some(LeafReason::EmptyDomain { sq: s1 }), next_dirty, true);
            }
            let base1 = s1 * k;
            let [mx1, my1] = ctx.coords[s1];

            let Some((s1_x0, s1_x1, s1_y0, s1_y1)) = state.get_bbox(s1) else {
                return (Some(LeafReason::EmptyDomain { sq: s1 }), next_dirty, true);
            };

            // Compute exact s_inc[j] for sender s1 across all 4K rays in i64.
            for j in 0..n_rays {
                let j_mod = j % k;
                let b_a = j_mod;
                let b_b = if b_a == 0 { k - 1 } else { b_a - 1 };
                let mut best = i64::MAX;
                if l1.contains(b_a) {
                    let v = state.polys[base1 + b_a].min_proj_i64(geom.ray_x[j], geom.ray_y[j])
                        + hw_quad[b_a * k + j_mod];
                    if v < best {
                        best = v;
                    }
                }
                if l1.contains(b_b) {
                    let v = state.polys[base1 + b_b].min_proj_i64(geom.ray_x[j], geom.ray_y[j])
                        + hw_quad[b_b * k + j_mod];
                    if v < best {
                        best = v;
                    }
                }
                sc.s_inc[j] = best;
                sc.s_all_cache[j] = i64::MAX;
            }

            // Build near-exact positive-cone envelope s_env[0..n_anc]:
            // absorb smooth sectors while keeping sharp bin-to-bin dips / dead-bin sectors exact!
            for a in 0..n_anc {
                sc.s_env[a] = sc.s_inc[a * anc_stride];
                sc.s_all_anc[a] = i64::MAX;
            }
            sc.dip_sectors.clear();
            if anc_stride > 1 {
                let max_smooth_du: i128 = match tier {
                    PropTier::Fast => 5_000,
                    PropTier::Tight => 1_500,
                    PropTier::Exact => -1, // 100% raw exact rays (zero cone loss!)
                };
                for m in 0..n_anc {
                    let m_next = (m + 1) % n_anc;
                    let ja = m * anc_stride;
                    let jb = m_next * anc_stride;
                    let mut any_int = false;
                    for off in 1..anc_stride {
                        if sc.s_inc[ja + off] != i64::MAX {
                            any_int = true;
                            break;
                        }
                    }
                    if !any_int {
                        continue;
                    }
                    let si_a = sc.s_inc[ja];
                    let si_b = sc.s_inc[jb];
                    if si_a != i64::MAX && si_b != i64::MAX && max_smooth_du >= 0 {
                        let sa0 = si_a as i128;
                        let sb0 = si_b as i128;
                        let mut max_du = 0i128;
                        for off in 1..anc_stride {
                            let j = ja + off;
                            let si = sc.s_inc[j];
                            if si == i64::MAX {
                                continue;
                            }
                            let exc = geom.cone_a[j] * sa0 + geom.cone_b[j] * sb0
                                - geom.cone_d[j] * (si as i128);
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
                            if sa < sc.s_env[m] {
                                sc.s_env[m] = sa;
                            }
                            if sb < sc.s_env[m_next] {
                                sc.s_env[m_next] = sb;
                            }
                        } else {
                            sc.dip_sectors.push(m);
                        }
                    } else {
                        sc.dip_sectors.push(m);
                    }
                }
            }

            // Compute per-chunk bboxes for fast chunk-pruned exact s_all on anchor rays.
            for c in 0..n_chunks {
                let cm = l1 & geom.chunk_masks[c];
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

            for &(s2, best_a, _) in &ctx.neighbors[s1] {
                let l2 = state.live[s2];
                if l2.is_empty() {
                    return (Some(LeafReason::EmptyDomain { sq: s2 }), next_dirty, true);
                }
                let base2 = s2 * k;
                let [mx2, my2] = ctx.coords[s2];
                let dmx = mx2 - mx1;
                let dmy = my2 - my1;

                let Some((s2_x0, s2_x1, s2_y0, s2_y1)) = state.get_bbox(s2) else {
                    return (Some(LeafReason::EmptyDomain { sq: s2 }), next_dirty, true);
                };

                // Pre-filter active envelope anchors ONCE for this (s1, s2) pair in dyadic order.
                sc.active_anchors.clear();
                sc.pair_dip_rays.clear();
                sc.sector_active.fill(false);
                let mut pair_fully_sep = false;
                for &off in &ctx.dyadic_anc_offsets {
                    let mut a = best_a + off;
                    if a >= n_anc {
                        a -= n_anc;
                    }
                    let rx = geom.anchor_rx[a];
                    let ry = geom.anchor_ry[a];
                    let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
                        + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                    let min_p1 = (if rx >= 0 { s1_x0 } else { s1_x1 } as i64) * rx
                        + (if ry >= 0 { s1_y0 } else { s1_y1 } as i64) * ry;
                    if dmx * rx + dmy * ry + max_p2 - min_p1 >= 0 {
                        sc.sector_active[a] = true;
                        sc.sector_active[(a + n_anc - 1) % n_anc] = true;
                    }
                    let sa = sc.s_env[a];
                    if sa == i64::MAX {
                        continue;
                    }
                    let base = sa - (dmx * rx + dmy * ry);
                    let tol = (rx.abs() + ry.abs()) * tol_mult;
                    let min_p2 = (if rx >= 0 { s2_x0 } else { s2_x1 } as i64) * rx
                        + (if ry >= 0 { s2_y0 } else { s2_y1 } as i64) * ry;
                    if min_p2 >= geom.max_w_env[a] + base - tol {
                        pair_fully_sep = true;
                        break;
                    }
                    if max_p2 >= geom.min_w_env[a] + base - tol {
                        sc.active_anchors.push((a % anc_per_quad, rx, ry, base, tol));
                    }
                }
                if !pair_fully_sep && !sc.dip_sectors.is_empty() {
                    'dip_outer: for &m in &sc.dip_sectors {
                        let ja = m * anc_stride;
                        for off in 1..anc_stride {
                            let j = ja + off;
                            let si = sc.s_inc[j];
                            if si == i64::MAX {
                                continue;
                            }
                            let j_mod = j % k;
                            let rx = geom.ray_x[j];
                            let ry = geom.ray_y[j];
                            let base = si - (dmx * rx + dmy * ry);
                            let tol = (rx.abs() + ry.abs()) * tol_mult;
                            let min_p2 = (if rx >= 0 { s2_x0 } else { s2_x1 } as i64) * rx
                                + (if ry >= 0 { s2_y0 } else { s2_y1 } as i64) * ry;
                            if min_p2 >= geom.max_half_width_quad[j_mod] + base - tol {
                                pair_fully_sep = true;
                                break 'dip_outer;
                            }
                            let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
                                + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                            if max_p2 >= geom.min_half_width_quad[j_mod] + base - tol {
                                sc.pair_dip_rays.push((j_mod, rx, ry, base, tol));
                            }
                        }
                    }
                }
                if pair_fully_sep {
                    continue;
                }

                let pair_gen = sc.bump_pair_gen();
                let mut last_sep_ai: usize = usize::MAX;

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
                        let we_b2 = &we_quad[b2 * anc_per_quad..(b2 + 1) * anc_per_quad];
                        let hw_b2 = &hw_quad[b2 * k..(b2 + 1) * k];

                        let mut vx = [poly2.verts[0][0] as i64; 8];
                        let mut vy = [poly2.verts[0][1] as i64; 8];
                        for i in 1..nv {
                            vx[i] = poly2.verts[i][0] as i64;
                            vy[i] = poly2.verts[i][1] as i64;
                        }

                        if last_sep_ai < sc.active_anchors.len() {
                            let (a_mod, rx, ry, base, tol) = sc.active_anchors[last_sep_ai];
                            let thresh_tol = we_b2[a_mod] + base - tol;
                            let mut all_ok = true;
                            for vi in 0..nv {
                                if vx[vi] * rx + vy[vi] * ry < thresh_tol {
                                    all_ok = false;
                                    break;
                                }
                            }
                            if all_ok {
                                continue;
                            }
                        }

                        // --- STAGE 1A-1: Branchless unrolled 4-wide / 8-wide exact vertex-cover check ---
                        let mut anchor_cov = [0u8; MAX_ANCHORS];
                        let mut cov_all = 0u8;
                        if nv <= 4 {
                            let (vx0, vx1, vx2, vx3) = (vx[0], vx[1], vx[2], vx[3]);
                            let (vy0, vy1, vy2, vy3) = (vy[0], vy[1], vy[2], vy[3]);
                            for (ai, &(a_mod, rx, ry, base, tol)) in sc.active_anchors.iter().enumerate() {
                                let thresh_tol = we_b2[a_mod] + base - tol;
                                let cmask = (((vx0 * rx + vy0 * ry >= thresh_tol) as u8)
                                    | (((vx1 * rx + vy1 * ry >= thresh_tol) as u8) << 1)
                                    | (((vx2 * rx + vy2 * ry >= thresh_tol) as u8) << 2)
                                    | (((vx3 * rx + vy3 * ry >= thresh_tol) as u8) << 3))
                                    & all_mask;
                                anchor_cov[ai] = cmask;
                                cov_all |= cmask;
                                if cov_all == all_mask {
                                    if cmask == all_mask {
                                        last_sep_ai = ai;
                                    }
                                    break;
                                }
                            }
                        } else {
                            let (vx0, vx1, vx2, vx3) = (vx[0], vx[1], vx[2], vx[3]);
                            let (vx4, vx5, vx6, vx7) = (vx[4], vx[5], vx[6], vx[7]);
                            let (vy0, vy1, vy2, vy3) = (vy[0], vy[1], vy[2], vy[3]);
                            let (vy4, vy5, vy6, vy7) = (vy[4], vy[5], vy[6], vy[7]);
                            for (ai, &(a_mod, rx, ry, base, tol)) in sc.active_anchors.iter().enumerate() {
                                let thresh_tol = we_b2[a_mod] + base - tol;
                                let cmask = (((vx0 * rx + vy0 * ry >= thresh_tol) as u8)
                                    | (((vx1 * rx + vy1 * ry >= thresh_tol) as u8) << 1)
                                    | (((vx2 * rx + vy2 * ry >= thresh_tol) as u8) << 2)
                                    | (((vx3 * rx + vy3 * ry >= thresh_tol) as u8) << 3)
                                    | (((vx4 * rx + vy4 * ry >= thresh_tol) as u8) << 4)
                                    | (((vx5 * rx + vy5 * ry >= thresh_tol) as u8) << 5)
                                    | (((vx6 * rx + vy6 * ry >= thresh_tol) as u8) << 6)
                                    | (((vx7 * rx + vy7 * ry >= thresh_tol) as u8) << 7))
                                    & all_mask;
                                anchor_cov[ai] = cmask;
                                cov_all |= cmask;
                                if cov_all == all_mask {
                                    if cmask == all_mask {
                                        last_sep_ai = ai;
                                    }
                                    break;
                                }
                            }
                        }
                        if cov_all == all_mask {
                            continue;
                        }
                        let mut uncovered: u8 = all_mask & !cov_all;

                        // --- STAGE 1A-2: Exact raw interior rays for dip sectors + active incident sectors of b2 ---
                        let mut dip_cov = [0u8; MAX_RAYS];
                        if !sc.pair_dip_rays.is_empty() {
                            if nv <= 4 {
                                let (vx0, vx1, vx2, vx3) = (vx[0], vx[1], vx[2], vx[3]);
                                let (vy0, vy1, vy2, vy3) = (vy[0], vy[1], vy[2], vy[3]);
                                for (di, &(j_mod, rx, ry, base, tol)) in sc.pair_dip_rays.iter().enumerate()
                                {
                                    let thresh_tol = hw_b2[j_mod] + base - tol;
                                    let cmask = (((vx0 * rx + vy0 * ry >= thresh_tol) as u8)
                                        | (((vx1 * rx + vy1 * ry >= thresh_tol) as u8) << 1)
                                        | (((vx2 * rx + vy2 * ry >= thresh_tol) as u8) << 2)
                                        | (((vx3 * rx + vy3 * ry >= thresh_tol) as u8) << 3))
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
                                for (di, &(j_mod, rx, ry, base, tol)) in sc.pair_dip_rays.iter().enumerate()
                                {
                                    let thresh_tol = hw_b2[j_mod] + base - tol;
                                    let cmask = (((vx0 * rx + vy0 * ry >= thresh_tol) as u8)
                                        | (((vx1 * rx + vy1 * ry >= thresh_tol) as u8) << 1)
                                        | (((vx2 * rx + vy2 * ry >= thresh_tol) as u8) << 2)
                                        | (((vx3 * rx + vy3 * ry >= thresh_tol) as u8) << 3)
                                        | (((vx4 * rx + vy4 * ry >= thresh_tol) as u8) << 4)
                                        | (((vx5 * rx + vy5 * ry >= thresh_tol) as u8) << 5)
                                        | (((vx6 * rx + vy6 * ry >= thresh_tol) as u8) << 6)
                                        | (((vx7 * rx + vy7 * ry >= thresh_tol) as u8) << 7))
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
                                if !sc.sector_active[mq] {
                                    continue;
                                }
                                inc_sec_list[n_inc_sec] = mq;
                                n_inc_sec += 1;
                                let ja = mq * anc_stride;
                                for off in 1..anc_stride {
                                    let j = ja + off;
                                    let j_mod = j % k;
                                    let base = if sc.pair_inc_gen[j] == pair_gen {
                                        sc.pair_inc_base[j]
                                    } else {
                                        sc.pair_inc_gen[j] = pair_gen;
                                        let si = sc.s_inc[j];
                                        let bval = if si == i64::MAX {
                                            i64::MAX
                                        } else {
                                            let rx = geom.ray_x[j];
                                            let ry = geom.ray_y[j];
                                            let b = si - (dmx * rx + dmy * ry);
                                            let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64)
                                                * rx
                                                + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                                            if max_p2 >= geom.min_half_width_quad[j_mod] + b {
                                                b
                                            } else {
                                                i64::MAX
                                            }
                                        };
                                        sc.pair_inc_base[j] = bval;
                                        bval
                                    };
                                    if base == i64::MAX {
                                        continue;
                                    }
                                    let rx = geom.ray_x[j];
                                    let ry = geom.ray_y[j];
                                    let thresh_tol =
                                        hw_b2[j_mod] + base - (rx.abs() + ry.abs()) * tol_mult;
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
                                if uncovered == 0 {
                                    break;
                                }
                            }
                        }
                        if uncovered == 0 {
                            continue;
                        }

                        // --- STAGE 1B: 8 rays incident to b2 via chunk-pruned exact s_all + sector cone ---
                        let inc2 = geom.incident_rays(b2);
                        let mut inc2_thresh = [i64::MAX; 8];
                        let polys_s1 = &state.polys[base1..base1 + k];
                        for (idx, &j) in inc2.iter().enumerate() {
                            let j_mod = j % k;
                            let base = if sc.pair_all_gen[j] == pair_gen {
                                sc.pair_all_base[j]
                            } else {
                                sc.pair_all_gen[j] = pair_gen;
                                let rx = geom.ray_x[j];
                                let ry = geom.ray_y[j];
                                let dm_dot = dmx * rx + dmy * ry;
                                let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
                                    + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                                let min_p1 = (if rx >= 0 { s1_x0 } else { s1_x1 } as i64) * rx
                                    + (if ry >= 0 { s1_y0 } else { s1_y1 } as i64) * ry;
                                let bval = if dm_dot + max_p2 - min_p1
                                    < 2 * geom.min_half_width_quad[j_mod]
                                {
                                    i64::MAX
                                } else {
                                    let mut sa = sc.s_all_cache[j];
                                    if sa == i64::MAX {
                                        let m = j / anc_stride;
                                        let off = j % anc_stride;
                                        let get_anc = |a: usize, sc: &mut PropScratch| -> i64 {
                                            let cached = sc.s_all_anc[a];
                                            if cached != i64::MAX {
                                                return cached;
                                            }
                                            let ja = a * anc_stride;
                                            let ja_mod = ja % k;
                                            let arx = geom.ray_x[ja];
                                            let ary = geom.ray_y[ja];
                                            let mut best = sc.s_inc[ja];
                                            for c in 0..n_chunks {
                                                if !sc.chunk_active[c] {
                                                    continue;
                                                }
                                                let [cx0, cx1, cy0, cy1] = sc.chunk_bbox[c];
                                                let mp = (if arx >= 0 { cx0 } else { cx1 } as i64)
                                                    * arx
                                                    + (if ary >= 0 { cy0 } else { cy1 } as i64)
                                                        * ary;
                                                if mp + geom.chunk_min_w_quad[c][ja_mod] >= best {
                                                    continue;
                                                }
                                                let cm = l1 & geom.chunk_masks[c];
                                                let cws = cm.words64();
                                                for wi in 0..n_words {
                                                    let mut cbits = cws[wi];
                                                    let cb = wi << 6;
                                                    while cbits != 0 {
                                                        let b1 =
                                                            cb + cbits.trailing_zeros() as usize;
                                                        cbits &= cbits - 1;
                                                        let v = polys_s1[b1]
                                                            .min_proj_i64(arx, ary)
                                                            + hw_quad[b1 * k + ja_mod];
                                                        if v < best {
                                                            best = v;
                                                        }
                                                    }
                                                }
                                            }
                                            sc.s_all_anc[a] = best;
                                            best
                                        };
                                        if off == 0 {
                                            sa = get_anc(m, sc);
                                        } else {
                                            let m_next = (m + 1) % n_anc;
                                            let sa_a = get_anc(m, sc);
                                            let sa_b = get_anc(m_next, sc);
                                            let num_out = geom.cone_a[j] * (sa_a as i128)
                                                + geom.cone_b[j] * (sa_b as i128)
                                                - geom.sector_out_slack[j];
                                            let mut best = num_out.div_euclid(geom.cone_d[j]) as i64;
                                            let sm = l1 & geom.sector_bin_mask[m];
                                            let sws = sm.words64();
                                            for wi in 0..n_words {
                                                let mut sbits = sws[wi];
                                                let sb = wi << 6;
                                                while sbits != 0 {
                                                    let b1 = sb + sbits.trailing_zeros() as usize;
                                                    sbits &= sbits - 1;
                                                    let v = polys_s1[b1].min_proj_i64(rx, ry)
                                                        + hw_quad[b1 * k + j_mod];
                                                    if v < best {
                                                        best = v;
                                                    }
                                                }
                                            }
                                            sa = best;
                                        }
                                        sc.s_all_cache[j] = sa;
                                    }
                                    if sa == i64::MAX {
                                        i64::MAX
                                    } else {
                                        let covered_by_1a =
                                            j % anc_stride == 0 || sc.sector_active[j / anc_stride];
                                        if sa >= sc.s_inc[j] && covered_by_1a {
                                            i64::MAX
                                        } else {
                                            let b = sa - dm_dot;
                                            if max_p2 >= geom.min_half_width_quad[j_mod] + b {
                                                b
                                            } else {
                                                i64::MAX
                                            }
                                        }
                                    }
                                };
                                sc.pair_all_base[j] = bval;
                                bval
                            };
                            if base == i64::MAX {
                                continue;
                            }
                            let rx = geom.ray_x[j];
                            let ry = geom.ray_y[j];
                            let thresh = hw_b2[j_mod] + base;
                            let thresh_tol = thresh - (rx.abs() + ry.abs()) * tol_mult;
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
                        if uncovered == 0 {
                            continue;
                        }

                        let covered_mask = all_mask & !uncovered;
                        if covered_mask == 0 {
                            state.live[s2].clear(b2);
                            state.polys[base2 + b2] = Poly::EMPTY;
                            state.bbox_dirty |= 1u64 << s2;
                            any_changed = true;
                            any_bin_died = true;
                            next_dirty |= 1u64 << s2;
                            round_changed_mask |= 1u64 << s2;
                            if state.live[s2].is_empty() {
                                return (Some(LeafReason::EmptyDomain { sq: s2 }), next_dirty, true);
                            }
                            continue;
                        }

                        // --- STAGE 2: Exact max crossing on the <= 2 transition edges ---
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
                            for (ai, &(a_mod, rx, ry, base, _tol)) in
                                sc.active_anchors.iter().enumerate()
                            {
                                let cm = anchor_cov[ai];
                                if (cm & trans_in_mask) == 0 {
                                    continue;
                                }
                                let thresh = we_b2[a_mod] + base;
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
                            for (di, &(j_mod, rx, ry, base, _tol)) in
                                sc.pair_dip_rays.iter().enumerate()
                            {
                                let cm = dip_cov[di];
                                if (cm & trans_in_mask) == 0 {
                                    continue;
                                }
                                let thresh = hw_b2[j_mod] + base;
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
                                    let base = sc.pair_inc_base[j];
                                    if base == i64::MAX {
                                        continue;
                                    }
                                    let rx = geom.ray_x[j];
                                    let ry = geom.ray_y[j];
                                    let thresh = hw_b2[j % k] + base;
                                    for ti in 0..n_trans {
                                        let (vi, vj) = trans_edges[ti];
                                        let v_in = vx[vi] * rx + vy[vi] * ry - thresh;
                                        if v_in > 0 {
                                            let v_out = vx[vj] * rx + vy[vj] * ry - thresh;
                                            let den = v_in - v_out;
                                            if best_den[ti] == 0
                                                || (v_in as u128).wrapping_mul(best_den[ti] as u128)
                                                    > (best_num[ti] as u128)
                                                        .wrapping_mul(den as u128)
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
                            state.live[s2].clear(b2);
                            state.polys[base2 + b2] = Poly::EMPTY;
                            state.bbox_dirty |= 1u64 << s2;
                            any_changed = true;
                            any_bin_died = true;
                            next_dirty |= 1u64 << s2;
                            round_changed_mask |= 1u64 << s2;
                            if state.live[s2].is_empty() {
                                return (Some(LeafReason::EmptyDomain { sq: s2 }), next_dirty, true);
                            }
                        } else if next != poly2 {
                            let old_p = poly2.bbox_perim();
                            let new_p = next.bbox_perim();
                            state.polys[base2 + b2] = next;
                            state.bbox_dirty |= 1u64 << s2;
                            round_changed_mask |= 1u64 << s2;
                            let drop = old_p - new_p;
                            if drop > max_drop {
                                max_drop = drop;
                            }
                            if drop >= min_drop_dirty {
                                any_changed = true;
                                next_dirty |= 1u64 << s2;
                            }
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
        for &(is_vertical, lines, near_masks) in &[
            (false, &ctx.h_lines, &ctx.h_near),
            (true, &ctx.v_lines, &ctx.v_near),
        ] {
            for (li, &c) in lines.iter().enumerate() {
                let near = near_masks[li];
                if near == 0 || (round > start_round && (near & round_changed_mask) == 0) {
                    continue;
                }
                let mut total: i64 = 0;
                let mut contrib = [0i64; 64];
                let mut sm = near;
                while sm != 0 {
                    let s = sm.trailing_zeros() as usize;
                    sm &= sm - 1;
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
                    return (Some(leaf), next_dirty, true);
                }

                if total + 2 * geom.unit > board_len {
                    let mut sm2 = near;
                    while sm2 != 0 {
                        let s = sm2.trailing_zeros() as usize;
                        sm2 &= sm2 - 1;
                        let m_coord = if is_vertical {
                            ctx.coords[s][0]
                        } else {
                            ctx.coords[s][1]
                        };
                        let slack = board_len - (total - contrib[s]);
                        let base_s = s * k;
                        let ws = state.live[s].words64();
                        for wi in 0..n_words {
                            let mut bits = ws[wi];
                            let base_b = wi << 6;
                            while bits != 0 {
                                let b = base_b + bits.trailing_zeros() as usize;
                                bits &= bits - 1;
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
                                let left_dead = lo >= c - df;
                                let right_dead = hi <= c + df;
                                if left_dead && right_dead {
                                    state.live[s].clear(b);
                                    state.polys[base_s + b] = Poly::EMPTY;
                                    state.bbox_dirty |= 1u64 << s;
                                    any_changed = true;
                                    any_bin_died = true;
                                    next_dirty |= 1u64 << s;
                                    if state.live[s].is_empty() {
                                        return (
                                            Some(LeafReason::EmptyDomain { sq: s }),
                                            next_dirty,
                                            true,
                                        );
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
                                            state.live[s].clear(b);
                                            state.polys[base_s + b] = Poly::EMPTY;
                                            any_bin_died = true;
                                            if state.live[s].is_empty() {
                                                return (
                                                    Some(LeafReason::EmptyDomain { sq: s }),
                                                    next_dirty,
                                                    true,
                                                );
                                            }
                                        } else {
                                            state.polys[base_s + b] = next;
                                        }
                                        state.bbox_dirty |= 1u64 << s;
                                        any_changed = true;
                                        next_dirty |= 1u64 << s;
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
                                            state.live[s].clear(b);
                                            state.polys[base_s + b] = Poly::EMPTY;
                                            any_bin_died = true;
                                            if state.live[s].is_empty() {
                                                return (
                                                    Some(LeafReason::EmptyDomain { sq: s }),
                                                    next_dirty,
                                                    true,
                                                );
                                            }
                                        } else {
                                            state.polys[base_s + b] = next;
                                        }
                                        state.bbox_dirty |= 1u64 << s;
                                        any_changed = true;
                                        next_dirty |= 1u64 << s;
                                    }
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
        lines_dirty_mask = next_dirty;
        dirty = next_dirty;
    }

    if run_extra_lines {
        if let Some(leaf) = find_extra_line_cut(ctx, state) {
            return (Some(leaf), dirty, true);
        }
    }

    (None, dirty, converged)
}

/// Check additional candidate lines (current square center midpoints) for an immediate LineCut leaf.
fn find_extra_line_cut(ctx: &CoreContext, state: &DomainState) -> Option<LeafReason> {
    let nc = ctx.core_marks.len();
    let board_len = 2 * ctx.geom.half_board;
    let max_reach_plus_u = ctx.max_reach_plus_u;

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

/// Measure state "size" (smaller = closer to UNSAT), normalized across K = 128 and K = 256.
fn state_measure(ctx: &CoreContext, state: &DomainState) -> f64 {
    let nc = ctx.core_marks.len();
    let mut sum_bins = 0.0f64;
    let mut sum_span = 0.0f64;
    let scale = ctx.geom.unit as f64;
    let bin_norm = 128.0 / (ctx.geom.k as f64);
    for s in 0..nc {
        let nb = (state.live[s].count_ones() as f64) * bin_norm;
        sum_bins += nb;
        if let Some((x0, x1, y0, y1)) = state.overall_rel_bbox(s) {
            sum_span += ((x1 - x0) as f64 + (y1 - y0) as f64) / scale;
        }
    }
    sum_bins + 20.0 * sum_span
}

/// Pure spatial perimeter measure (used by `RowLock` to prioritize spatial row compression).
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
    /// Spatial-first (Y-splits on tightest intact over-packed row + fallback).
    SpatialFirst,
    /// Most-crushed-square spatial splits (smallest non-trivial bbox_perim).
    WallFirst,
    /// Permanently lock onto ONE fixed intact over-packed row/col (`is_vert, coord`) for the entire tree!
    RowLock { is_vert: bool, coord: i64 },
}

/// Pick the best `(sq, kind, thresh)` branch using pressure + strong-branching avalanche search
/// with zero-allocation `DomainState` buffer reuse across probes.
#[allow(clippy::too_many_arguments)]
fn choose_branch(
    ctx: &CoreContext,
    state: &DomainState,
    sc: &mut PropScratch,
    probe_ls: &mut DomainState,
    probe_rs: &mut DomainState,
    depth: usize,
    last_sq: Option<usize>,
    prev_live: &[AngleMask],
    strategy: BranchStrategy,
    tier: PropTier,
) -> Option<(usize, u8, i64, DomainState, Option<LeafReason>, DomainState, Option<LeafReason>)> {
    let nc = ctx.core_marks.len();
    let board_len = 2 * ctx.geom.half_board;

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
    overpacked.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.2.cmp(&b.2)));

    let mut best_line_total = -1i64;
    let mut best_line_vert = false;
    let mut best_line_c = 0i64;
    if let Some(&(sum_lb, is_vert, coord, _)) = overpacked.first() {
        best_line_total = sum_lb;
        best_line_vert = is_vert;
        best_line_c = coord;
    } else {
        for &(is_vertical, lines, near_masks) in &[
            (false, &ctx.h_lines, &ctx.h_near),
            (true, &ctx.v_lines, &ctx.v_near),
        ] {
            for (li, &c) in lines.iter().enumerate() {
                let mut sm = near_masks[li];
                let mut total = 0i64;
                while sm != 0 {
                    let s = sm.trailing_zeros() as usize;
                    sm &= sm - 1;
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
        if nb == 0 {
            continue;
        }
        let Some((x0, x1, y0, y1)) = state.overall_rel_bbox(s) else {
            continue;
        };
        let span = (x1 - x0) as i64 + (y1 - y0) as i64;
        let span_u = (span as f64) / (ctx.geom.unit as f64);
        if nb <= 1 && span <= 4000 {
            continue;
        }
        let mut score = 0.0f64;

        let b_lo = live.first_bit().unwrap();
        let b_hi = live.last_bit().unwrap();
        let spans_regime = (b_lo < q1 && b_hi >= q1) || (b_lo < q3 && b_hi >= q3);

        let prev_nb = prev_live[s].count_ones();
        if prev_nb > nb && nb > 1 {
            score += 30.0 * ((prev_nb - nb) as f64).ln_1p();
        }

        if spans_regime {
            score += 28.0;
            if nb < k_u32 {
                score += 20.0 * ((k_u32 - nb) as f64 / k_u32 as f64).sqrt();
            }
        } else if nb > (k_u32 / 16).max(4) {
            score += 14.0;
            if nb < k_u32 / 2 {
                score += 8.0;
            }
        } else if nb > 1 {
            score += 5.0;
        } else {
            score += 3.0 * span_u;
        }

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

        let near_x_wall = ctx.coords[s][0].abs() >= ctx.geom.half_board - (ctx.geom.unit * 11) / 10;
        let near_y_wall = ctx.coords[s][1].abs() >= ctx.geom.half_board - (ctx.geom.unit * 11) / 10;
        if strategy == BranchStrategy::WallFirst {
            if (near_x_wall || near_y_wall) && span_u >= 0.12 {
                score += 60.0;
                if near_x_wall && near_y_wall {
                    score += 10.0;
                }
            }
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
        let b_lo = live.first_bit()?;
        let b_hi = live.last_bit()?;
        let thresh = if b_lo < q1 && b_hi >= q1 {
            q1 as i64
        } else if b_lo < q3 && b_hi >= q3 {
            q3 as i64
        } else {
            live.nth_set_bit(nb / 2).unwrap_or(b_lo + 1) as i64
        };
        Some((s, 0, thresh))
    };

    let spatial_splits_for = |s: usize, out: &mut Vec<(usize, u8, i64)>| {
        if let Some((x0, x1, y0, y1)) = state.overall_rel_bbox(s) {
            let dx = (x1 as i64) - (x0 as i64);
            let dy = (y1 as i64) - (y0 as i64);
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
                            + ((ctx.geom.unit - cur_lb).max(0) as f64 / ctx.geom.unit as f64)
                                * 20.0;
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
                let mut sc_val = 100.0 / (perim_u + 0.15);
                if prev_nb > nb {
                    sc_val += 35.0 * ((prev_nb - nb) as f64).ln_1p();
                }
                if let Some(lsq) = last_sq {
                    let mdx = (ctx.coords[s][0] - ctx.coords[lsq][0]).abs();
                    let mdy = (ctx.coords[s][1] - ctx.coords[lsq][1]).abs();
                    if mdx <= ctx.geom.unit * 5 / 4 && mdy <= ctx.geom.unit * 5 / 4 {
                        sc_val += 25.0;
                    }
                }
                crushed.push((sc_val, s));
            }
            crushed.sort_by(|a, b| b.0.total_cmp(&a.0));
            let top_c = if depth == 0 { 10 } else if depth <= 2 { 4 } else { 2 };
            for &(_, s) in crushed.iter().take(top_c) {
                if let Some((x0, x1, y0, y1)) = state.overall_rel_bbox(s) {
                    let (x0, x1, y0, y1) = (x0 as i64, x1 as i64, y0 as i64, y1 as i64);
                    let dx = x1 - x0;
                    let dy = y1 - y0;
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
            let outer_lo = if coord > 0 {
                coord + ctx.geom.unit / 2
            } else if coord < 0 {
                coord - 3 * ctx.geom.unit / 2
            } else {
                ctx.geom.unit / 2
            };
            let outer_hi = if coord > 0 {
                coord + 3 * ctx.geom.unit / 2
            } else if coord < 0 {
                coord - ctx.geom.unit / 2
            } else {
                3 * ctx.geom.unit / 2
            };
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
                    row_cands.push((
                        10.0 + (span_q as f64) / (ctx.geom.unit as f64) * 10.0,
                        s,
                        kind_q,
                        mid_q,
                    ));
                }
                if span_p >= 4000 {
                    row_cands.push((
                        8.0 + (span_p as f64) / (ctx.geom.unit as f64) * 10.0,
                        s,
                        kind_p,
                        mid_p,
                    ));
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
        let left_res = propagate_from_tier_with_scratch(ctx, &mut left_st, sc, Some(sq), tier);
        let mut right_st = state.clone();
        right_st.apply_branch(sq, kind, thresh, false);
        let right_res = propagate_from_tier_with_scratch(ctx, &mut right_st, sc, Some(sq), tier);
        return Some((sq, kind, thresh, left_st, left_res, right_st, right_res));
    }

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
        ld: u64,
        l_conv: bool,
        rs: DomainState,
        rr: Option<LeafReason>,
        rd: u64,
        r_conv: bool,
    }
    let probe_rounds = if nc <= 8 {
        48
    } else if is_row_lock && tier != PropTier::Fast {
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
        probe_ls.copy_from(state);
        probe_ls.apply_branch(sq, kind, thresh, true);
        let (lr, ld, l_conv) = propagate_exact_rounds(
            ctx,
            probe_ls,
            sc,
            1u64 << sq,
            0,
            probe_rounds,
            nc <= 8 || probe_rounds >= 48,
            tier,
        );

        probe_rs.copy_from(state);
        probe_rs.apply_branch(sq, kind, thresh, false);
        let (rr, rd, r_conv) = propagate_exact_rounds(
            ctx,
            probe_rs,
            sc,
            1u64 << sq,
            0,
            probe_rounds,
            nc <= 8 || probe_rounds >= 48,
            tier,
        );

        if lr.is_some() && rr.is_some() {
            return Some((sq, kind, thresh, probe_ls.clone(), lr, probe_rs.clone(), rr));
        }

        let score = match (&lr, &rr) {
            (Some(_), None) => 1e9 + (parent_meas - measure(probe_rs)),
            (None, Some(_)) => 1e9 + (parent_meas - measure(probe_ls)),
            (None, None) => {
                let dl = (parent_meas - measure(probe_ls)).max(1e-6);
                let dr = (parent_meas - measure(probe_rs)).max(1e-6);
                dl.min(dr) * 10.0 + (dl * dr).sqrt()
            }
            (Some(_), Some(_)) => unreachable!(),
        };

        if best_probe.as_ref().map_or(true, |b| score > b.score) {
            if let Some(ref mut bp) = best_probe {
                bp.score = score;
                bp.sq = sq;
                bp.kind = kind;
                bp.thresh = thresh;
                bp.ls.copy_from(probe_ls);
                bp.lr = lr;
                bp.ld = ld;
                bp.l_conv = l_conv;
                bp.rs.copy_from(probe_rs);
                bp.rr = rr;
                bp.rd = rd;
                bp.r_conv = r_conv;
            } else {
                best_probe = Some(Probe {
                    score,
                    sq,
                    kind,
                    thresh,
                    ls: probe_ls.clone(),
                    lr,
                    ld,
                    l_conv,
                    rs: probe_rs.clone(),
                    rr,
                    rd,
                    r_conv,
                });
            }
            if depth >= 1 && score >= 1e9 {
                break;
            }
        }
    }

    let mut w = best_probe?;
    if w.lr.is_none() && !w.l_conv {
        let (lr2, _, _) = propagate_exact_rounds(
            ctx,
            &mut w.ls,
            sc,
            w.ld,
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
        let (rr2, _, _) = propagate_exact_rounds(
            ctx,
            &mut w.rs,
            sc,
            w.rd,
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

#[allow(clippy::too_many_arguments)]
fn solve_from_root(
    ctx: &CoreContext,
    root: &DomainState,
    init_live: &[AngleMask],
    sc: &mut PropScratch,
    probe_ls: &mut DomainState,
    probe_rs: &mut DomainState,
    max_nodes: usize,
    max_depth: usize,
    strategy: BranchStrategy,
    tier: PropTier,
) -> Option<ProofNode> {
    if max_nodes <= 1 || max_depth == 0 {
        return None;
    }

    let mut nodes_used = 1usize;

    #[allow(clippy::too_many_arguments)]
    fn rec(
        ctx: &CoreContext,
        state: &DomainState,
        sc: &mut PropScratch,
        probe_ls: &mut DomainState,
        probe_rs: &mut DomainState,
        depth: usize,
        max_depth: usize,
        nodes_used: &mut usize,
        max_nodes: usize,
        last_sq: Option<usize>,
        prev_live: &[AngleMask],
        strategy: BranchStrategy,
        tier: PropTier,
    ) -> Option<ProofNode> {
        if depth >= max_depth || *nodes_used >= max_nodes {
            return None;
        }
        let (sq, kind, thresh, left_st, left_res, right_st, right_res) = choose_branch(
            ctx, state, sc, probe_ls, probe_rs, depth, last_sq, prev_live, strategy, tier,
        )?;
        *nodes_used += 2;

        let left_node = match left_res {
            Some(reason) => ProofNode::Leaf { reason },
            None => rec(
                ctx,
                &left_st,
                sc,
                probe_ls,
                probe_rs,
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
                sc,
                probe_ls,
                probe_rs,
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
        sc,
        probe_ls,
        probe_rs,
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
    let mut sc = PropScratch::new(geom);
    if let Some(reason) = propagate_from_tier_with_scratch(&ctx, &mut root, &mut sc, None, PropTier::Fast) {
        return Some(ProofNode::Leaf { reason });
    }
    let mut probe_ls = root.clone();
    let mut probe_rs = root.clone();
    solve_from_root(
        &ctx,
        &root,
        &init_live,
        &mut sc,
        &mut probe_ls,
        &mut probe_rs,
        max_nodes,
        max_depth,
        strategy,
        PropTier::Fast,
    )
}

/// Solve a candidate core using the fast Lemma-2 PQ strong-branching solver.
pub fn solve_core(
    core_marks: &[usize],
    pre: &PrecomputedMarks,
    geom: &GeomTable,
    max_nodes: usize,
    max_depth: usize,
) -> Option<ProofNode> {
    let ctx = CoreContext::new(core_marks, &pre.marks, geom);
    let root = DomainState::from_precomputed(&ctx, pre);
    crate::pq_solver::solve_core_pq_budget(&ctx, &pre.marks, &root, max_nodes, max_depth)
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

/// Fast full-board depth-0 2-leaf scan with zero-allocation buffer reuse.
fn scan_depth0_two_leaf(
    ctx: &CoreContext,
    root: &DomainState,
    sc: &mut PropScratch,
    ls: &mut DomainState,
    rs: &mut DomainState,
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
            ls.copy_from(root);
            ls.apply_branch(s, kind, thresh, true);
            let Some(lr) = propagate_from_tier_with_scratch(ctx, ls, sc, Some(s), tier) else {
                continue;
            };
            rs.copy_from(root);
            rs.apply_branch(s, kind, thresh, false);
            if let Some(rr) = propagate_from_tier_with_scratch(ctx, rs, sc, Some(s), tier) {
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

/// Four-stage zero-waste portfolio solver backed by exact-integer Lemma-2 PQ strong branching,
/// with legacy RowLock / depth-0 two-leaf fallback at Stage 4.
/// Returns `(stage_id, ProofNode)` where `stage_id` is 0 (root leaf), 1, 2, 3, or 4.
pub fn solve_core_portfolio_with_stage(
    core_marks: &[usize],
    pre: &PrecomputedMarks,
    geom: &GeomTable,
    max_stage: usize,
) -> Option<(usize, ProofNode)> {
    let ctx = CoreContext::new(core_marks, &pre.marks, geom);
    let mut root = DomainState::from_precomputed(&ctx, pre);
    if let Some(res) =
        crate::pq_solver::solve_core_pq_portfolio(&ctx, &pre.marks, &root, max_stage)
    {
        return Some(res);
    }
    if max_stage < 4 {
        return None;
    }

    // Legacy Stage-4 fallback (only reached if all 4 PQ stages exhausted).
    let nc = ctx.core_marks.len();
    let all_sq_mask: u64 = if nc >= 64 { u64::MAX } else { (1u64 << nc) - 1 };
    let init_live = root.live.clone();
    let mut sc = PropScratch::new(geom);
    if let Some(reason) =
        propagate_exact_rounds(&ctx, &mut root, &mut sc, all_sq_mask, 0, 48, true, PropTier::Exact).0
    {
        return Some((4, ProofNode::Leaf { reason }));
    }
    let mut probe_ls = root.clone();
    let mut probe_rs = root.clone();
    if let Some(t) =
        scan_depth0_two_leaf(&ctx, &root, &mut sc, &mut probe_ls, &mut probe_rs, PropTier::Exact)
    {
        return Some((4, t));
    }
    let locked_rows = detect_overpacked_lines(&ctx, &root);
    let mut stage4: Vec<(usize, usize, BranchStrategy)> = Vec::new();
    for &(is_vert, coord) in locked_rows.iter().take(2) {
        stage4.push((360, 24, BranchStrategy::RowLock { is_vert, coord }));
    }
    stage4.push((360, 24, BranchStrategy::WallFirst));
    for (budget, depth, strat) in stage4 {
        if let Some(t) = solve_from_root(
            &ctx,
            &root,
            &init_live,
            &mut sc,
            &mut probe_ls,
            &mut probe_rs,
            budget,
            depth,
            strat,
            PropTier::Exact,
        ) {
            return Some((4, t));
        }
    }
    None
}

pub fn solve_core_portfolio_capped(
    core_marks: &[usize],
    pre: &PrecomputedMarks,
    geom: &GeomTable,
    max_stage: usize,
) -> Option<ProofNode> {
    solve_core_portfolio_with_stage(core_marks, pre, geom, max_stage).map(|(_, t)| t)
}

pub fn solve_core_portfolio(
    core_marks: &[usize],
    pre: &PrecomputedMarks,
    geom: &GeomTable,
) -> Option<ProofNode> {
    solve_core_portfolio_capped(core_marks, pre, geom, 4)
}

/// Stratified benchmark / probe result over a subset of canonical orbits.
#[derive(Debug, Clone)]
pub struct ProbeSummary {
    pub tested: usize,
    pub solved: usize,
    pub failed_masks: Vec<Vec<usize>>,
    pub stage_counts: [usize; 5],
    pub total_leaves: usize,
    pub max_leaves: usize,
    pub max_depth: usize,
    pub precomp_secs: f64,
    pub solve_secs: f64,
    pub cores: Vec<CoreCert>,
}

/// Solve an explicit subset of canonical hole-orbit masks in parallel with full stage/timing metrics.
pub fn probe_orbits(
    marks: &[[i64; 2]],
    geom: &GeomTable,
    sample_orbits: &[u64],
    max_stage: usize,
) -> ProbeSummary {
    let t_pre = Instant::now();
    let num_marks = marks.len();
    let full_mask: u64 = if num_marks == 64 {
        u64::MAX
    } else {
        (1u64 << num_marks) - 1
    };
    let pre = PrecomputedMarks::build(marks, geom);
    let precomp_secs = t_pre.elapsed().as_secs_f64();

    let t_solve = Instant::now();
    let done = AtomicUsize::new(0);
    let total = sample_orbits.len();

    let raw: Vec<(usize, u64, Option<(usize, Vec<usize>, ProofNode)>)> = sample_orbits
        .par_iter()
        .enumerate()
        .map(|(idx, &u_mask)| {
            let occ_mask = full_mask & !u_mask;
            let full_core = mask_to_indices(occ_mask);
            let res = solve_core_portfolio_with_stage(&full_core, &pre, geom, max_stage)
                .map(|(st, tree)| (st, full_core, tree));
            let c = done.fetch_add(1, Ordering::Relaxed) + 1;
            if c % 5 == 0 || c == total {
                eprintln!(
                    "  [probe] {c:3}/{total} done ({:.2}s elapsed)",
                    t_solve.elapsed().as_secs_f64()
                );
            }
            (idx, u_mask, res)
        })
        .collect();
    let solve_secs = t_solve.elapsed().as_secs_f64();

    let mut stage_counts = [0usize; 5];
    let mut failed_masks = Vec::new();
    let mut cores = Vec::new();
    let mut total_leaves = 0usize;
    let mut max_leaves = 0usize;
    let mut max_depth = 0usize;

    for (idx, u_mask, opt) in raw {
        match opt {
            Some((st, cm, tree)) => {
                stage_counts[st.min(4)] += 1;
                let lv = tree.count_leaves();
                let dp = tree.max_depth();
                total_leaves += lv;
                max_leaves = max_leaves.max(lv);
                max_depth = max_depth.max(dp);
                cores.push(CoreCert {
                    id: idx,
                    marks: cm,
                    tree,
                });
            }
            None => {
                failed_masks.push(mask_to_indices(u_mask));
            }
        }
    }

    ProbeSummary {
        tested: total,
        solved: cores.len(),
        failed_masks,
        stage_counts,
        total_leaves,
        max_leaves,
        max_depth,
        precomp_secs,
        solve_secs,
        cores,
    }
}

/// Fast greedy hole-growing / core shrinking along a specified candidate drop order.
#[allow(clippy::too_many_arguments)]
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

fn core_sym_images(core_mask: u64, syms: &[SymmetryElem]) -> Vec<u64> {
    let mut imgs: Vec<u64> = syms.iter().map(|s| permute_mask(core_mask, &s.perm)).collect();
    imgs.sort_unstable();
    imgs.dedup();
    imgs
}

#[inline]
fn core_covers_orbit(core_imgs: &[u64], u_mask: u64) -> bool {
    core_imgs.iter().any(|&cm| (cm & u_mask) == 0)
}

fn build_diverse_drop_orders(marks: &[[i64; 2]], count: usize) -> Vec<Vec<usize>> {
    let m = marks.len();
    let mut orders: Vec<Vec<usize>> = Vec::with_capacity(count);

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
    let full_mask: u64 = if num_marks == 64 {
        u64::MAX
    } else {
        (1u64 << num_marks) - 1
    };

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

    // Phase 1: Fast hole-growing from the full mark set (only on small mark sets).
    if num_marks <= 12 {
        let all_marks: Vec<usize> = (0..num_marks).collect();
        if let Some(root_tree) = solve_core(&all_marks, &pre, geom, 20, 8) {
            let drop_orders = build_diverse_drop_orders(marks, 6);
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

    // Phase 2: Single-pass full-saturation parallel orbit sweep.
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

    // Phase 3: Fast greedy set-cover deduplication.
    let mut pool: Vec<(Vec<usize>, ProofNode, Vec<u64>)> = discovered
        .into_values()
        .map(|(cm, tree)| {
            let imgs = core_sym_images(indices_to_mask(&cm), syms);
            (cm, tree, imgs)
        })
        .collect();
    pool.sort_by(|a, b| a.0.len().cmp(&b.0.len()).then_with(|| a.0.cmp(&b.0)));

    let n_pool = pool.len();
    let n_orb = orbits.len();
    let mut orbit_to_cores: Vec<Vec<usize>> = vec![Vec::new(); n_orb];
    let mut gain = vec![0usize; n_pool];
    let mut core_orbits: Vec<Vec<usize>> = vec![Vec::new(); n_pool];
    let mut leaf_pen = Vec::with_capacity(n_pool);

    let mut orbit_map: HashMap<u64, usize> = HashMap::with_capacity(n_orb);
    for (oi, &u_mask) in orbits.iter().enumerate() {
        orbit_map.insert(u_mask, oi);
    }
    let hole_cnt = orbits.first().map(|m| m.count_ones() as usize).unwrap_or(0);
    for (pi, (cm, tree, imgs)) in pool.iter().enumerate() {
        leaf_pen.push((tree.count_leaves() as f64).powf(0.25));
        if cm.len() + hole_cnt == num_marks {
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

    loop {
        let mut best_idx: Option<usize> = None;
        let mut best_score = 0.0f64;
        for pi in 0..n_pool {
            if used_pool[pi] || gain[pi] <= 1 {
                continue;
            }
            let sc_val = (gain[pi] as f64) / leaf_pen[pi];
            if sc_val > best_score {
                best_score = sc_val;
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
