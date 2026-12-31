use rayon::prelude::*;
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use crate::cert::{CoreCert, LeafReason, ProofNode};
use crate::geom::GeomTable;
use crate::marks::{canonical_mask, indices_to_mask, mask_to_indices, permute_mask};
use crate::poly::{is_strictly_tighter, Poly};
use crate::cert::SymmetryElem;

/// Precomputed per-mark initial domains after C1 (board + reach), C2 (own mark), and C4 (global Voronoi).
#[derive(Debug, Clone)]
pub struct PrecomputedMarks {
    pub marks: Vec<[i64; 2]>,
    pub live: Vec<u128>,
    pub polys: Vec<Vec<Poly>>, // [mark_idx][bin]
}

impl PrecomputedMarks {
    /// Precompute C1 + C2 + C4 domains for all marks in parallel.
    pub fn build(marks: &[[i64; 2]], geom: &GeomTable) -> Self {
        let m = marks.len();
        let k = geom.k;
        let results: Vec<(u128, Vec<Poly>)> = (0..m)
            .into_par_iter()
            .map(|mi| compute_mark_c1_c2_c4(mi, marks, geom))
            .collect();

        let mut live = Vec::with_capacity(m);
        let mut polys = Vec::with_capacity(m);
        for (l, p) in results {
            live.push(l);
            polys.push(p);
        }
        debug_assert_eq!(polys[0].len(), k);
        Self {
            marks: marks.to_vec(),
            live,
            polys,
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
    pub coords: Vec<[i64; 2]>,
    /// Close neighbor pairs within `core_marks`: `neighbors[s]` lists local indices `t != s`.
    pub neighbors: Vec<Vec<usize>>,
    /// Ordered rays pointing roughly from `s1` to `s2` (for fast early exit in SAT clip_union).
    pub pair_ray_order: Vec<Vec<Vec<usize>>>,
    /// Canonical horizontal lines (y = c) and vertical lines (x = c) for forbidden-slab propagation.
    pub h_lines: Vec<i64>,
    pub v_lines: Vec<i64>,
}

impl<'a> CoreContext<'a> {
    pub fn new(core_marks: &[usize], marks: &[[i64; 2]], geom: &'a GeomTable) -> Self {
        let nc = core_marks.len();
        let coords: Vec<[i64; 2]> = core_marks.iter().map(|&mi| marks[mi]).collect();
        // Two unit squares owning m_i and m_j can only intersect if
        // d_E(m_i, m_j) <= (2*R + U) * sqrt(2) <=> dx^2 + dy^2 <= 2 * (2*R + U)^2.
        let reach_sum = (2 * geom.own_radius + geom.unit) as i128;
        let pair_dist_sq = 2 * reach_sum * reach_sum;
        let n_rays = 4 * geom.k;

        let mut neighbors = vec![Vec::new(); nc];
        let mut pair_ray_order = vec![vec![Vec::new(); nc]; nc];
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
                    // Find primary ray j0 aligned with (dx, dy), then build dyadic hierarchical
                    // ordering around j0: 0, +64, -64, +32, -32, +96, -96, +16, -16, ...
                    // so widely-spaced directions cover all polygon vertices in 3-5 rays!
                    let mut best_r = 0usize;
                    let mut best_sc = f64::NEG_INFINITY;
                    for r in 0..n_rays {
                        let sc = ((dx as f64) * (geom.ray_x[r] as f64)
                            + (dy as f64) * (geom.ray_y[r] as f64))
                            / (geom.ray_l[r] as f64);
                        if sc > best_sc {
                            best_sc = sc;
                            best_r = r;
                        }
                    }
                    let mut order = Vec::with_capacity(n_rays);
                    let mut seen = vec![false; n_rays];
                    order.push(best_r);
                    seen[best_r] = true;
                    // Hierarchical stride pass within the forward semicircle (±n_rays/4) first!
                    let half_semi = n_rays / 4; // 90 deg
                    let mut step = half_semi / 2; // 45 deg
                    while step >= 1 {
                        let mut off = step;
                        while off <= half_semi {
                            for r in [(best_r + off) % n_rays, (best_r + n_rays - off) % n_rays] {
                                if !seen[r] {
                                    seen[r] = true;
                                    order.push(r);
                                }
                            }
                            off += step;
                        }
                        step /= 2;
                    }
                    // Remaining rays (back semicircle, almost always filtered out)
                    for off in (half_semi + 1)..=(n_rays / 2) {
                        for r in [(best_r + off) % n_rays, (best_r + n_rays - off) % n_rays] {
                            if !seen[r] {
                                seen[r] = true;
                                order.push(r);
                            }
                        }
                    }
                    debug_assert_eq!(order.len(), n_rays);
                    pair_ray_order[i][j] = order;
                }
            }
        }

        let (h_lines, v_lines) = canonical_lines(&coords, geom.unit, geom.half_board);

        Self {
            geom,
            core_marks: core_marks.to_vec(),
            coords,
            neighbors,
            pair_ray_order,
            h_lines,
            v_lines,
        }
    }
}

/// Mutable search state for all squares in a core.
#[derive(Debug, Clone)]
pub struct DomainState {
    pub live: Vec<u128>,
    pub polys: Vec<Vec<Poly>>, // [local_sq][bin]
}

impl DomainState {
    /// Initialize from precomputed C1+C2+C4 domains, then apply C3 (occupied mark exclusion).
    pub fn from_precomputed(ctx: &CoreContext, pre: &PrecomputedMarks) -> Self {
        let nc = ctx.core_marks.len();
        let mut live = Vec::with_capacity(nc);
        let mut polys = Vec::with_capacity(nc);
        for &mi in &ctx.core_marks {
            live.push(pre.live[mi]);
            polys.push(pre.polys[mi].clone());
        }
        let mut state = Self { live, polys };
        state.apply_c3(ctx);
        state
    }

    /// Apply C3: every other occupied mark in the core is excluded from open square `s`.
    pub fn apply_c3(&mut self, ctx: &CoreContext) {
        let geom = ctx.geom;
    let nc = ctx.core_marks.len();
        let c3_dist = 2 * geom.unit;

        for s in 0..nc {
            let [mx, my] = ctx.coords[s];
            let mut m = self.live[s];
            while m != 0 {
                let b = m.trailing_zeros() as usize;
                m &= m - 1;
                let rays = geom.incident_rays(b);
                let mut p = self.polys[s][b];
                for &t in &ctx.neighbors[s] {
                    let [tx, ty] = ctx.coords[t];
                    let dx = mx - tx;
                    let dy = my - ty;
                    if dx.abs() > c3_dist || dy.abs() > c3_dist {
                        continue;
                    }
                    let mut hps = [(0i64, 0i64, 0i128); 8];
                    for (idx, &j) in rays.iter().enumerate() {
                        let d_dot = (dx as i128) * (geom.ray_x[j] as i128)
                            + (dy as i128) * (geom.ray_y[j] as i128);
                        hps[idx] = (
                            geom.ray_x[j],
                            geom.ray_y[j],
                            (geom.half_width[b][j] as i128) - d_dot,
                        );
                    }
                    p = p.clip_union(&hps);
                    if p.is_empty() {
                        break;
                    }
                }
                if p.is_empty() {
                    self.live[s] &= !(1u128 << b);
                    self.polys[s][b] = Poly::EMPTY;
                } else {
                    self.polys[s][b] = p;
                }
            }
        }
    }

    /// Overall relative bounding box (xmin, xmax, ymin, ymax) across all live bins of `s`.
    pub fn overall_rel_bbox(&self, s: usize) -> Option<(i32, i32, i32, i32)> {
        let mut m = self.live[s];
        if m == 0 {
            return None;
        }
        let b0 = m.trailing_zeros() as usize;
        m &= m - 1;
        let (mut x0, mut x1, mut y0, mut y1) = self.polys[s][b0].bbox();
        while m != 0 {
            let b = m.trailing_zeros() as usize;
            m &= m - 1;
            let (bx0, bx1, by0, by1) = self.polys[s][b].bbox();
            x0 = x0.min(bx0);
            x1 = x1.max(bx1);
            y0 = y0.min(by0);
            y1 = y1.max(by1);
        }
        Some((x0, x1, y0, y1))
    }

    /// Apply a branch half-space / bin restriction to local square `sq`.
    pub fn apply_branch(&mut self, sq: usize, kind: u8, thresh: i64, is_left: bool) {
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
                self.polys[sq][b] = Poly::EMPTY;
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
            let next = self.polys[sq][bin].clip_halfplane(ha, hb, hc, true);
            if next.is_empty() {
                self.live[sq] &= !(1u128 << bin);
                self.polys[sq][bin] = Poly::EMPTY;
            } else {
                self.polys[sq][bin] = next;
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
        let mut best_min = i64::MAX;
        while m != 0 {
            let b = m.trailing_zeros() as usize;
            m &= m - 1;
            let (x0, x1, y0, y1) = self.polys[s][b].bbox();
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

pub fn propagate_from(
    ctx: &CoreContext,
    state: &mut DomainState,
    dirty_sq: Option<usize>,
) -> Option<LeafReason> {
    let nc = ctx.core_marks.len();
    let geom = ctx.geom;
    let k = geom.k;
    let n_rays = 4 * k;
    let board_len = 2 * geom.half_board;
    let max_reach_plus_u = geom.unit + geom.own_reach.iter().copied().max().unwrap();

    // Check immediate empty domains.
    for s in 0..nc {
        if state.live[s] == 0 {
            return Some(LeafReason::EmptyDomain { sq: s });
        }
    }

    let mut dirty = match dirty_sq {
        Some(sq) => {
            let mut d = vec![false; nc];
            d[sq] = true;
            d
        }
        None => vec![true; nc],
    };
    // Pre-allocated scratch buffers for sender rays (pure i64!).
    let mut s_inc = vec![i64::MAX; n_rays];
    let mut s_all_cache = vec![i64::MAX; n_rays]; // i64::MAX = not yet computed
    let mut active_inc_rays: Vec<(usize, i64)> = Vec::with_capacity(n_rays);

    for _round in 0..48 {
        let mut any_changed = false;
        let mut next_dirty = vec![false; nc];

        // --- 1. Pairwise SAT propagation (100% exact 2-stage vertex-first i64!) ---
        for s1 in 0..nc {
            if !dirty[s1] {
                continue;
            }
            let l1 = state.live[s1];
            if l1 == 0 {
                return Some(LeafReason::EmptyDomain { sq: s1 });
            }
            let [mx1, my1] = ctx.coords[s1];

            // Compute exact s_inc[j] for sender s1 across all 4K rays in i64.
            for j in 0..n_rays {
                let b_a = j % k;
                let b_b = (b_a + k - 1) % k;
                let mut best = i64::MAX;
                if (l1 & (1u128 << b_a)) != 0 {
                    let v = state.polys[s1][b_a].min_proj_i64(geom.ray_x[j], geom.ray_y[j])
                        + geom.half_width[b_a][j];
                    if v < best {
                        best = v;
                    }
                }
                if (l1 & (1u128 << b_b)) != 0 {
                    let v = state.polys[s1][b_b].min_proj_i64(geom.ray_x[j], geom.ray_y[j])
                        + geom.half_width[b_b][j];
                    if v < best {
                        best = v;
                    }
                }
                s_inc[j] = best;
                s_all_cache[j] = i64::MAX;
            }

            let Some((s1_x0, s1_x1, s1_y0, s1_y1)) = state.overall_rel_bbox(s1) else {
                return Some(LeafReason::EmptyDomain { sq: s1 });
            };

            for &s2 in &ctx.neighbors[s1] {
                let l2 = state.live[s2];
                if l2 == 0 {
                    return Some(LeafReason::EmptyDomain { sq: s2 });
                }
                let [mx2, my2] = ctx.coords[s2];
                let dmx = mx2 - mx1;
                let dmy = my2 - my1;
                let ray_order = &ctx.pair_ray_order[s1][s2];

                let Some((s2_x0, s2_x1, s2_y0, s2_y1)) = state.overall_rel_bbox(s2) else {
                    return Some(LeafReason::EmptyDomain { sq: s2 });
                };

                // O(1) exact pair early-skip via primary ray j0!
                let j0 = ray_order[0];
                if s_inc[j0] < i64::MAX {
                    let rx = geom.ray_x[j0];
                    let ry = geom.ray_y[j0];
                    let dm_dot = dmx * rx + dmy * ry;
                    let min_p2 = (if rx >= 0 { s2_x0 } else { s2_x1 } as i64) * rx
                        + (if ry >= 0 { s2_y0 } else { s2_y1 } as i64) * ry;
                    if min_p2 >= geom.max_half_width[j0] + s_inc[j0] - dm_dot {
                        continue;
                    }
                }

                // Pre-filter active exact raw s_inc rays ONCE for this (s1, s2) pair!
                active_inc_rays.clear();
                for &j in ray_order {
                    let si = s_inc[j];
                    if si == i64::MAX {
                        continue;
                    }
                    let rx = geom.ray_x[j];
                    let ry = geom.ray_y[j];
                    let dm_dot = dmx * rx + dmy * ry;
                    let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
                        + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                    let base = si - dm_dot;
                    if max_p2 >= geom.min_half_width[j] + base {
                        active_inc_rays.push((j, base));
                    }
                }

                let mut m2 = l2;
                while m2 != 0 {
                    let b2 = m2.trailing_zeros() as usize;
                    m2 &= m2 - 1;
                    let poly2 = state.polys[s2][b2];
                    let nv = poly2.len as usize;
                    let all_mask: u16 = ((1u32 << nv) - 1) as u16;
                    let mut uncovered: u16 = all_mask;
                    let hw_b2 = &geom.half_width[b2];

                    // Pre-extract vertices as i64 for fast inner loop.
                    let mut vx = [0i64; 16];
                    let mut vy = [0i64; 16];
                    for i in 0..nv {
                        vx[i] = poly2.verts[i][0] as i64;
                        vy[i] = poly2.verts[i][1] as i64;
                    }

                    // --- STAGE 1: Ultra-fast vertex-cover check ONLY (pure i64, checks ONLY uncovered verts!) ---
                    for &(j, base) in &active_inc_rays {
                        let rx = geom.ray_x[j];
                        let ry = geom.ray_y[j];
                        let thresh = hw_b2[j] + base;
                        let mut u = uncovered;
                        while u != 0 {
                            let vi = u.trailing_zeros() as usize;
                            u &= u - 1;
                            if vx[vi] * rx + vy[vi] * ry >= thresh {
                                uncovered &= !(1u16 << vi);
                            }
                        }
                        if uncovered == 0 {
                            break;
                        }
                    }
                    if uncovered == 0 {
                        continue;
                    }

                    // Check the 8 rays incident to b2 using memoized exact s_all!
                    let inc2 = geom.incident_rays(b2);
                    let mut inc2_thresh = [i64::MAX; 8];
                    for (idx, &j) in inc2.iter().enumerate() {
                        let rx = geom.ray_x[j];
                        let ry = geom.ray_y[j];
                        let dm_dot = dmx * rx + dmy * ry;
                        let w2 = hw_b2[j];
                        let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
                            + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                        let min_p1 = (if rx >= 0 { s1_x0 } else { s1_x1 } as i64) * rx
                            + (if ry >= 0 { s1_y0 } else { s1_y1 } as i64) * ry;
                        if dm_dot + max_p2 - min_p1 < w2 + geom.min_half_width[j] {
                            continue;
                        }
                        let mut sa = s_all_cache[j];
                        if sa == i64::MAX {
                            let mut best = i64::MAX;
                            let mut m1 = l1;
                            while m1 != 0 {
                                let b1 = m1.trailing_zeros() as usize;
                                m1 &= m1 - 1;
                                let v = state.polys[s1][b1].min_proj_i64(rx, ry)
                                    + geom.half_width[b1][j];
                                if v < best {
                                    best = v;
                                }
                            }
                            sa = best;
                            s_all_cache[j] = sa;
                        }
                        let thresh = w2 + sa - dm_dot;
                        inc2_thresh[idx] = thresh;
                        let mut u = uncovered;
                        while u != 0 {
                            let vi = u.trailing_zeros() as usize;
                            u &= u - 1;
                            if vx[vi] * rx + vy[vi] * ry >= thresh {
                                uncovered &= !(1u16 << vi);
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
                        // ALL vertices uncovered => bin b2 is DEAD!
                        state.live[s2] &= !(1u128 << b2);
                        state.polys[s2][b2] = Poly::EMPTY;
                        any_changed = true;
                        next_dirty[s2] = true;
                        if state.live[s2] == 0 {
                            return Some(LeafReason::EmptyDomain { sq: s2 });
                        }
                        continue;
                    }

                    // --- STAGE 2: Compute exact max crossing ONLY on the <= 2 transition edges! ---
                    let mut trans_edges = [(0usize, 0usize); 16];
                    let mut n_trans = 0usize;
                    if nv >= 2 {
                        for i in 0..nv {
                            let j_v = (i + 1) % nv;
                            let ci = (covered_mask & (1u16 << i)) != 0;
                            let cj = (covered_mask & (1u16 << j_v)) != 0;
                            if ci && !cj {
                                trans_edges[n_trans] = (i, j_v);
                                n_trans += 1;
                            } else if cj && !ci {
                                trans_edges[n_trans] = (j_v, i);
                                n_trans += 1;
                            }
                        }
                    }

                    let mut best_num = [0i64; 16];
                    let mut best_den = [0i64; 16];
                    if n_trans > 0 {
                        for &(j, base) in &active_inc_rays {
                            let rx = geom.ray_x[j];
                            let ry = geom.ray_y[j];
                            let thresh = hw_b2[j] + base;
                            for ti in 0..n_trans {
                                let (vi, vj) = trans_edges[ti];
                                let v_in = vx[vi] * rx + vy[vi] * ry - thresh;
                                if v_in > 0 {
                                    let v_out = vx[vj] * rx + vy[vj] * ry - thresh;
                                    // v_out < 0 guaranteed since vj is uncovered by all rays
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
                            let rx = geom.ray_x[j];
                            let ry = geom.ray_y[j];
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
                            return Some(LeafReason::EmptyDomain { sq: s2 });
                        }
                    } else if next != poly2 {
                        let old_p = poly2.bbox_perim();
                        let new_p = next.bbox_perim();
                        state.polys[s2][b2] = next;
                        if old_p - new_p >= 1500 {
                            any_changed = true;
                            next_dirty[s2] = true;
                        }
                    }
                }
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
                    return Some(if is_vertical {
                        LeafReason::LineCutV { c }
                    } else {
                        LeafReason::LineCutH { c }
                    });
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
                        let mut m = state.live[s];
                        while m != 0 {
                            let b = m.trailing_zeros() as usize;
                            m &= m - 1;
                            let Some(df) = geom.forbidden_slab_radius(b, slack) else {
                                continue;
                            };
                            let poly = state.polys[s][b];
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
                                state.polys[s][b] = Poly::EMPTY;
                                any_changed = true;
                                next_dirty[s] = true;
                                if state.live[s] == 0 {
                                    return Some(LeafReason::EmptyDomain { sq: s });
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
                                        state.polys[s][b] = Poly::EMPTY;
                                        if state.live[s] == 0 {
                                            return Some(LeafReason::EmptyDomain { sq: s });
                                        }
                                    } else {
                                        state.polys[s][b] = next;
                                    }
                                    any_changed = true;
                                    next_dirty[s] = true;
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
                                        state.polys[s][b] = Poly::EMPTY;
                                        if state.live[s] == 0 {
                                            return Some(LeafReason::EmptyDomain { sq: s });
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

    // Final fine line-cut scan around current square midpoints to catch any tight LineCut leaf.
    if let Some(leaf) = find_extra_line_cut(ctx, state) {
        return Some(leaf);
    }

    None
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BranchStrategy {
    /// Mixed BinSplit + spatial X/Y splits with strong branching at shallow depth.
    Mixed,
    /// Pure BinSplit-first wave (separating axis vs diag, then bisecting bins).
    BinFirst,
    /// Spatial-first (X/Y/Diag splits on tightest squares + BinSplit fallback).
    SpatialFirst,
    /// Horizontal-row Y-split wave targeting full 7-square rows.
    RowY,
}

/// Pick the best `(sq, kind, thresh)` branch using pressure + strong-branching avalanche search.
fn choose_branch(
    ctx: &CoreContext,
    state: &DomainState,
    depth: usize,
    last_sq: Option<usize>,
    prev_live: &[u128],
    strategy: BranchStrategy,
) -> Option<(usize, u8, i64, DomainState, Option<LeafReason>, DomainState, Option<LeafReason>)> {
    let nc = ctx.core_marks.len();
    let board_len = 2 * ctx.geom.half_board;
    let max_reach_plus_u = ctx.geom.unit + ctx.geom.own_reach.iter().copied().max().unwrap();

    // Find the tightest H or V line that has >= 7 near squares (or max overall if nc < 7).
    let mut best_line_total = -1i64;
    let mut best_line_vert = false;
    let mut best_line_c = 0i64;
    for &(is_vertical, lines) in &[(false, &ctx.h_lines), (true, &ctx.v_lines)] {
        for &c in lines {
            let mut total = 0i64;
            let mut near_cnt = 0usize;
            for s in 0..nc {
                let m_coord = if is_vertical {
                    ctx.coords[s][0]
                } else {
                    ctx.coords[s][1]
                };
                if (m_coord - c).abs() > max_reach_plus_u {
                    continue;
                }
                near_cnt += 1;
                total += state.square_chord_lb(ctx, s, is_vertical, c);
            }
            if nc >= 7 && near_cnt < 7 && total < board_len - ctx.geom.unit {
                continue;
            }
            if total > best_line_total {
                best_line_total = total;
                best_line_vert = is_vertical;
                best_line_c = c;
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

        // 4. Pressure near the tightest 7+ square H/V line
        if best_line_total > board_len - 3 * ctx.geom.unit {
            let m_coord = if best_line_vert {
                ctx.coords[s][0]
            } else {
                ctx.coords[s][1]
            };
            if (m_coord - best_line_c).abs() <= max_reach_plus_u {
                let cur_lb = state.square_chord_lb(ctx, s, best_line_vert, best_line_c);
                let potential = (ctx.geom.unit - cur_lb).max(0) as f64 / (ctx.geom.unit as f64);
                score += 10.0 * potential + 2.0;
            }
        }

        // 5. Wall-pinned boundary squares & remaining span
        if ctx.coords[s][0].abs() >= ctx.geom.half_board - ctx.geom.unit
            || ctx.coords[s][1].abs() >= ctx.geom.half_board - ctx.geom.unit
        {
            score += 6.0;
        }
        score += 1.5 * span_u;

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

    let spatial_split_for = |s: usize| -> Option<(usize, u8, i64)> {
        let (x0, x1, y0, y1) = state.overall_rel_bbox(s)?;
        let dx = (x1 as i64) - (x0 as i64);
        let dy = (y1 as i64) - (y0 as i64);
        if dx >= dy && dx >= 2000 {
            Some((s, 1, (x0 as i64 + x1 as i64) / 2))
        } else if dy >= 2000 {
            Some((s, 2, (y0 as i64 + y1 as i64) / 2))
        } else {
            None
        }
    };

    // Build candidate splits according to strategy!
    let top_sq = if depth <= 4 { 4 } else if depth <= 10 { 2 } else { 1 };
    let mut cands: Vec<(usize, u8, i64)> = Vec::new();
    match strategy {
        BranchStrategy::Mixed => {
            // Put BinSplits of top squares FIRST, then top spatial splits so neither crowds out the other!
            for &(_, s) in sq_scores.iter().take(top_sq) {
                if let Some(c) = bin_split_for(s) {
                    cands.push(c);
                }
            }
            for &(_, s) in sq_scores.iter().take(top_sq.min(3)) {
                if depth <= 6 || state.live[s].count_ones() <= 24 {
                    if let Some(c) = spatial_split_for(s) {
                        cands.push(c);
                    }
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
                    if let Some(c) = spatial_split_for(s) {
                        cands.push(c);
                    }
                }
            }
        }
        BranchStrategy::RowY => {
            // Focus y-splits on squares in the most crowded horizontal row (e.g. a full 7-square row).
            let mut row_counts: Vec<(i64, usize)> = Vec::new();
            for s in 0..nc {
                let y = ctx.coords[s][1];
                if let Some(entry) = row_counts.iter_mut().find(|e| e.0 == y) {
                    entry.1 += 1;
                } else {
                    row_counts.push((y, 1));
                }
            }
            row_counts.sort_by(|a, b| b.1.cmp(&a.1));
            let mut row_sqs: Vec<(i64, usize)> = Vec::new();
            for &(ry, _) in row_counts.iter().take(2) {
                for s in 0..nc {
                    if ctx.coords[s][1] == ry {
                        if let Some((_, _, y0, y1)) = state.overall_rel_bbox(s) {
                            let dy = (y1 as i64) - (y0 as i64);
                            if dy >= 2000 {
                                row_sqs.push((dy, s));
                            }
                        }
                    }
                }
            }
            row_sqs.sort_by(|a, b| b.0.cmp(&a.0));
            for &(_, s) in row_sqs.iter().take(if depth <= 4 { 7 } else { 4 }) {
                if let Some((_, _, y0, y1)) = state.overall_rel_bbox(s) {
                    cands.push((s, 2, (y0 as i64 + y1 as i64) / 2));
                }
            }
            for &(_, s) in sq_scores.iter().take(top_sq) {
                if let Some(c) = spatial_split_for(s) {
                    cands.push(c);
                }
            }
        }
        BranchStrategy::SpatialFirst => {
            for &(_, s) in sq_scores.iter().take(top_sq) {
                if let Some((x0, x1, y0, y1)) = state.overall_rel_bbox(s) {
                    let dx = (x1 as i64) - (x0 as i64);
                    let dy = (y1 as i64) - (y0 as i64);
                    if dy >= 2000 {
                        cands.push((s, 2, (y0 as i64 + y1 as i64) / 2));
                    }
                    if dx >= 2000 {
                        cands.push((s, 1, (x0 as i64 + x1 as i64) / 2));
                    }
                }
            }
            for &(_, s) in sq_scores.iter().take(top_sq) {
                if let Some(c) = bin_split_for(s) {
                    cands.push(c);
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

    let max_trials = match strategy {
        BranchStrategy::Mixed => {
            if depth <= 3 { 6 } else if depth <= 8 { 3 } else { 1 }
        }
        BranchStrategy::BinFirst => {
            if depth <= 3 { 4 } else if depth <= 8 { 2 } else { 1 }
        }
        BranchStrategy::SpatialFirst | BranchStrategy::RowY => {
            if depth <= 3 { 8 } else if depth <= 8 { 4 } else { 2 }
        }
    };
    let parent_meas = state_measure(ctx, state);
    let mut best_choice: Option<(
        f64,
        usize,
        u8,
        i64,
        DomainState,
        Option<LeafReason>,
        DomainState,
        Option<LeafReason>,
    )> = None;

    for &(sq, kind, thresh) in cands.iter().take(max_trials) {
        let mut left_st = state.clone();
        left_st.apply_branch(sq, kind, thresh, true);
        let left_res = propagate_from(ctx, &mut left_st, Some(sq));

        let mut right_st = state.clone();
        right_st.apply_branch(sq, kind, thresh, false);
        let right_res = propagate_from(ctx, &mut right_st, Some(sq));

        if left_res.is_some() && right_res.is_some() {
            return Some((sq, kind, thresh, left_st, left_res, right_st, right_res));
        }

        let score = match (&left_res, &right_res) {
            (Some(_), None) => 1e9 + (parent_meas - state_measure(ctx, &right_st)),
            (None, Some(_)) => 1e9 + (parent_meas - state_measure(ctx, &left_st)),
            (None, None) => {
                let dl = (parent_meas - state_measure(ctx, &left_st)).max(1e-6);
                let dr = (parent_meas - state_measure(ctx, &right_st)).max(1e-6);
                dl.min(dr) * 10.0 + (dl * dr).sqrt()
            }
            (Some(_), Some(_)) => unreachable!(),
        };

        if best_choice.as_ref().map_or(true, |b| score > b.0) {
            best_choice = Some((score, sq, kind, thresh, left_st, left_res, right_st, right_res));
        }
    }

    best_choice.map(|(_, sq, kind, thresh, ls, lr, rs, rr)| (sq, kind, thresh, ls, lr, rs, rr))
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
    ) -> Option<ProofNode> {
        if depth >= max_depth || *nodes_used >= max_nodes {
            return None;
        }
        let (sq, kind, thresh, left_st, left_res, right_st, right_res) =
            choose_branch(ctx, state, depth, last_sq, prev_live, strategy)?;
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
        &ctx,
        &root,
        0,
        max_depth,
        &mut nodes_used,
        max_nodes,
        None,
        &init_live,
        strategy,
    )
}

/// Solve a candidate core using the default Mixed strategy.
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
        BranchStrategy::Mixed,
    )
}

/// Portfolio solver: tries escalating budgets across Mixed, BinFirst, and SpatialFirst strategies.
pub fn solve_core_portfolio(
    core_marks: &[usize],
    pre: &PrecomputedMarks,
    geom: &GeomTable,
) -> Option<ProofNode> {
    // Fast root check first!
    if let Some(t) = solve_core_strategy(core_marks, pre, geom, 1, 0, BranchStrategy::Mixed) {
        return Some(t);
    }
    let schedule = [
        (30usize, 8usize, BranchStrategy::Mixed),
        (60, 12, BranchStrategy::BinFirst),
        (60, 12, BranchStrategy::SpatialFirst),
        (250, 18, BranchStrategy::Mixed),
        (400, 22, BranchStrategy::BinFirst),
        (400, 22, BranchStrategy::SpatialFirst),
        (2000, 28, BranchStrategy::Mixed),
        (3000, 30, BranchStrategy::BinFirst),
        (3000, 30, BranchStrategy::SpatialFirst),
        (12000, 36, BranchStrategy::Mixed),
    ];
    for (budget, depth, strat) in schedule {
        if let Some(t) = solve_core_strategy(core_marks, pre, geom, budget, depth, strat) {
            return Some(t);
        }
    }
    None
}

/// Solve an already-propagated substate using escalating branching budgets.
fn solve_substate_portfolio(ctx: &CoreContext, state: &DomainState) -> Option<ProofNode> {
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
    ) -> Option<ProofNode> {
        if depth >= max_depth || *nodes_used >= max_nodes {
            return None;
        }
        let (sq, kind, thresh, left_st, left_res, right_st, right_res) =
            choose_branch(ctx, state, depth, last_sq, prev_live, strategy)?;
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

    let schedule = [
        (16usize, 6usize, BranchStrategy::RowY),
        (12, 5, BranchStrategy::Mixed),
        (24, 6, BranchStrategy::SpatialFirst),
        (48, 8, BranchStrategy::RowY),
        (48, 8, BranchStrategy::Mixed),
        (64, 10, BranchStrategy::SpatialFirst),
        (64, 10, BranchStrategy::BinFirst),
        (200, 14, BranchStrategy::RowY),
        (240, 14, BranchStrategy::Mixed),
        (400, 18, BranchStrategy::SpatialFirst),
        (400, 18, BranchStrategy::BinFirst),
        (1200, 22, BranchStrategy::RowY),
        (1800, 26, BranchStrategy::Mixed),
    ];
    for (budget, max_depth, strat) in schedule {
        let mut nodes_used = 1usize;
        if let Some(tree) = rec(
            ctx,
            state,
            0,
            max_depth,
            &mut nodes_used,
            budget,
            None,
            &state.live,
            strat,
        ) {
            return Some(tree);
        }
    }
    None
}

/// Replay an existing core proof tree under exact `mark-cover` propagation and
/// re-solve any individual leaf that is not yet refuted.
pub fn repair_core_tree(
    core: &CoreCert,
    pre: &PrecomputedMarks,
    geom: &GeomTable,
) -> Result<(ProofNode, usize), String> {
    let ctx = CoreContext::new(&core.marks, &pre.marks, geom);
    let mut root = DomainState::from_precomputed(&ctx, pre);

    fn walk(
        ctx: &CoreContext,
        node: &ProofNode,
        state: &mut DomainState,
        dirty_sq: Option<usize>,
        patched: &mut usize,
    ) -> Result<ProofNode, String> {
        if let Some(reason) = propagate_from(ctx, state, dirty_sq) {
            return Ok(ProofNode::Leaf { reason });
        }
        match node {
            ProofNode::Leaf { .. } => {
                if let Some(reason) = propagate_from(ctx, state, None) {
                    return Ok(ProofNode::Leaf { reason });
                }
                *patched += 1;
                solve_substate_portfolio(ctx, state).ok_or_else(|| {
                    format!(
                        "failed to close leaf substate (live bins sum = {})",
                        state.live.iter().map(|m| m.count_ones()).sum::<u32>()
                    )
                })
            }
            ProofNode::Branch {
                sq,
                kind,
                thresh,
                left,
                right,
            } => {
                let mut ls = state.clone();
                ls.apply_branch(*sq, *kind, *thresh, true);
                let new_left = walk(ctx, left, &mut ls, Some(*sq), patched)?;

                let mut rs = state.clone();
                rs.apply_branch(*sq, *kind, *thresh, false);
                let new_right = walk(ctx, right, &mut rs, Some(*sq), patched)?;

                Ok(ProofNode::Branch {
                    sq: *sq,
                    kind: *kind,
                    thresh: *thresh,
                    left: Box::new(new_left),
                    right: Box::new(new_right),
                })
            }
        }
    }

    let mut patched = 0usize;
    match walk(&ctx, &core.tree, &mut root, None, &mut patched) {
        Ok(tree) => Ok((tree, patched)),
        Err(e) => {
            // Fallback: re-solve this core directly from the root using the full portfolio.
            if let Some(tree) = solve_core_portfolio(&core.marks, pre, geom) {
                Ok((tree, 1))
            } else {
                Err(format!("core {}: {e}", core.id))
            }
        }
    }
}

/// Fast greedy hole-growing / core shrinking along a specified candidate drop order.
/// Keeps proof trees compact by using a tight node budget `budget` and stops after `max_fails`
/// consecutive failed drops so each shrink completes in seconds.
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
) -> (Vec<usize>, ProofNode) {
    let mut tries = 0usize;
    let mut idx = 0usize;
    while idx < drop_order.len() && core_marks.len() > min_size && tries < max_tries {
        let mi = drop_order[idx];
        if !core_marks.contains(&mi) {
            idx += 1;
            continue;
        }
        // Try dropping a pair if we still have plenty of marks
        let mut dropped = false;
        if idx + 1 < drop_order.len() && core_marks.len() >= min_size + 4 {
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
                }
            }
        }
        if !dropped {
            let cand: Vec<usize> = core_marks.iter().copied().filter(|&x| x != mi).collect();
            tries += 1;
            if let Some(t) = solve_core(&cand, pre, geom, budget, max_depth) {
                core_marks = cand;
                tree = t;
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
        24,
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

    // --- Phase 1: Parallel diverse hole-growing from the full mark set ---
    let all_marks: Vec<usize> = (0..num_marks).collect();
    if let Some(root_tree) = solve_core(&all_marks, &pre, geom, 20, 8) {
        let n_runs = if num_marks <= 12 { 6 } else { 48 };
        let drop_orders = build_diverse_drop_orders(marks, n_runs);
        let min_sz = if num_marks <= 12 { 2 } else { 20 };
        eprintln!(
            "[solver] Phase 1: Running {n_runs} parallel diverse hole-growing passes from {num_marks} marks..."
        );
        let done_p1 = AtomicUsize::new(0);
        let p1_results: Vec<(Vec<usize>, ProofNode)> = drop_orders
            .par_iter()
            .enumerate()
            .map(|(ri, order)| {
                // First fast root-only shrink (budget = 1), then shallow shrink (budget = 12)!
                let (c1, t1) = shrink_core_with_order(
                    all_marks.clone(),
                    root_tree.clone(),
                    order,
                    &pre,
                    geom,
                    1,
                    0,
                    min_sz,
                    32,
                );
                let (c2, t2) = if ri % 2 == 0 {
                    shrink_core_with_order(c1, t1, order, &pre, geom, 14, 6, min_sz, 24)
                } else {
                    (c1, t1)
                };
                let d = done_p1.fetch_add(1, Ordering::Relaxed) + 1;
                if d % 12 == 0 || d == n_runs {
                    eprintln!("  [phase 1] finished {d}/{n_runs} hole-growing runs...");
                }
                (c2, t2)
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
        eprintln!(
            "[solver] Phase 1 finished in {:.2}s: {}/{} orbits covered ({} remaining).",
            t0.elapsed().as_secs_f64(),
            orbits.len() - remaining,
            orbits.len(),
            remaining
        );
    }

    // --- Phase 2: Iterative parallel orbit-driven mining + fast shrinking ---
    let mut round = 0usize;
    while remaining > 0 {
        round += 1;
        let uncov_indices: Vec<usize> = (0..orbits.len()).filter(|&i| !covered[i]).collect();

        // Pick a diverse batch of up to 48 uncovered orbits spread across the remaining list.
        let batch_target = 48usize.min(uncov_indices.len());
        let step = (uncov_indices.len() / batch_target).max(1);
        let batch: Vec<u64> = uncov_indices
            .iter()
            .step_by(step)
            .take(batch_target)
            .map(|&i| orbits[i])
            .collect();

        let done_cnt = AtomicUsize::new(0);
        let batch_len = batch.len();
        let do_shrink = remaining > 24;
        let batch_results: Vec<Result<(Vec<usize>, ProofNode), u64>> = batch
            .par_iter()
            .map(|&u_mask| {
                let occ_mask = full_mask & !u_mask;
                let full_core = mask_to_indices(occ_mask);

                let solved = solve_core_portfolio(&full_core, &pre, geom).map(|tree| {
                    if do_shrink && tree.count_leaves() <= 30 {
                        let sb = (tree.count_leaves() * 3).clamp(10, 40);
                        let sd = (tree.max_depth() + 3).clamp(6, 12);
                        shrink_core(full_core.clone(), tree, &pre, geom, sb, sd)
                    } else {
                        (full_core, tree)
                    }
                });
                let c = done_cnt.fetch_add(1, Ordering::Relaxed) + 1;
                if c % 12 == 0 || c == batch_len {
                    eprintln!("  [round {round}] solved {c}/{batch_len} in batch...");
                }
                solved.ok_or(u_mask)
            })
            .collect();

        let mut any_progress = false;
        let mut failed_masks = Vec::new();
        for res in batch_results {
            match res {
                Ok((cm, tree)) => {
                    let newly =
                        register_core(cm, tree, &mut covered, &mut remaining, &mut discovered);
                    if newly > 0 {
                        any_progress = true;
                    }
                }
                Err(u_mask) => failed_masks.push(u_mask),
            }
        }

        eprintln!(
            "[solver] Round {round} done at {:.2}s: {}/{} orbits covered ({} remaining, {} unique cores in pool).",
            t0.elapsed().as_secs_f64(),
            orbits.len() - remaining,
            orbits.len(),
            remaining,
            discovered.len()
        );

        if !failed_masks.is_empty() && !any_progress {
            return Err(format!(
                "Failed to refute {} orbit(s) even at max budget; first failed hole mask: {:?}",
                failed_masks.len(),
                mask_to_indices(failed_masks[0])
            ));
        }
    }

    // --- Phase 3: Greedy set-cover deduplication to minimize certificate size ---
    let mut pool: Vec<(Vec<usize>, ProofNode, Vec<u64>)> = discovered
        .into_values()
        .map(|(cm, tree)| {
            let imgs = core_sym_images(indices_to_mask(&cm), syms);
            (cm, tree, imgs)
        })
        .collect();
    pool.sort_by(|a, b| a.0.len().cmp(&b.0.len()).then_with(|| a.0.cmp(&b.0)));

    let mut unc = vec![true; orbits.len()];
    let mut unc_left = orbits.len();
    let mut selected: Vec<CoreCert> = Vec::new();
    let mut used_pool = vec![false; pool.len()];

    while unc_left > 0 {
        let mut best_idx: Option<usize> = None;
        let mut best_score = -1.0f64;

        for (pi, (_, tree, imgs)) in pool.iter().enumerate() {
            if used_pool[pi] {
                continue;
            }
            let mut gain = 0usize;
            for (oi, &u_mask) in orbits.iter().enumerate() {
                if unc[oi] && core_covers_orbit(imgs, u_mask) {
                    gain += 1;
                }
            }
            if gain == 0 {
                continue;
            }
            let score = (gain as f64) / ((tree.count_leaves() as f64).powf(0.25));
            if score > best_score {
                best_score = score;
                best_idx = Some(pi);
            }
        }

        let pi = best_idx.expect("set cover unexpectedly exhausted");
        used_pool[pi] = true;
        for (oi, &u_mask) in orbits.iter().enumerate() {
            if unc[oi] && core_covers_orbit(&pool[pi].2, u_mask) {
                unc[oi] = false;
                unc_left -= 1;
            }
        }
        selected.push(CoreCert {
            id: selected.len(),
            marks: pool[pi].0.clone(),
            tree: pool[pi].1.clone(),
        });
    }

    eprintln!(
        "[solver] Phase 3 set-cover reduced {} pool cores -> {} final unique cores (total {:.2}s).",
        pool.len(),
        selected.len(),
        t0.elapsed().as_secs_f64()
    );

    Ok(selected)
}
