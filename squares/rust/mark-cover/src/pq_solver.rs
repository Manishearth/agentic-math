use std::sync::Arc;
use std::time::Instant;

use crate::cert::{LeafReason, ProofNode};
use crate::geom::{AngleMask, GeomTable, MAX_CHUNKS, MAX_RAYS};
use crate::poly::Poly;
use crate::solver::{CoreContext, DomainState};

#[inline]
fn pq_prof_on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("MARK_COVER_PROFILE").is_ok())
}

/// Per-square domain stored behind `Arc` for copy-on-write branching and lookahead.
#[derive(Clone)]
struct SqDomain {
    live: AngleMask,
    polys: Vec<Poly>,     // len = k
    bin_bbox: Vec<[i32; 4]>, // cached per-bin [x0, x1, y0, y1]
    bbox: [i32; 4],       // [x0, x1, y0, y1]
    area2: i128,          // sum of twice_area across live bins
    perim_sum: i64,       // sum of bbox_perim across live bins (tie-breaker when area2 == 0)
    n_live: u32,
}

impl SqDomain {
    fn from_slice(live: AngleMask, polys_slice: &[Poly], n_words: usize) -> Self {
        let mut sq = Self {
            live,
            polys: polys_slice.to_vec(),
            bin_bbox: vec![[0; 4]; polys_slice.len()],
            bbox: [0, -1, 0, -1],
            area2: 0,
            perim_sum: 0,
            n_live: 0,
        };
        sq.refresh_stats(n_words);
        sq
    }

    #[inline]
    fn refresh_stats(&mut self, n_words: usize) -> bool {
        let m = self.live;
        let nl = m.count_ones();
        self.n_live = nl;
        if nl == 0 {
            self.bbox = [0, -1, 0, -1];
            self.area2 = 0;
            self.perim_sum = 0;
            return false;
        }
        let b0 = m.first_bit().unwrap();
        let (mut x0, mut x1, mut y0, mut y1) = self.polys[b0].bbox();
        let mut area2 = 0i128;
        let mut perim_sum = 0i64;
        let ws = m.words64();
        for wi in 0..n_words {
            let mut bits = ws[wi];
            let base_b = wi << 6;
            while bits != 0 {
                let b = base_b + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let p = self.polys[b];
                let (bx0, bx1, by0, by1) = p.bbox();
                self.bin_bbox[b] = [bx0, bx1, by0, by1];
                if bx0 < x0 {
                    x0 = bx0;
                }
                if bx1 > x1 {
                    x1 = bx1;
                }
                if by0 < y0 {
                    y0 = by0;
                }
                if by1 > y1 {
                    y1 = by1;
                }
                area2 += p.twice_area();
                perim_sum += (bx1 as i64 - bx0 as i64) + (by1 as i64 - by0 as i64);
            }
        }
        self.bbox = [x0, x1, y0, y1];
        self.area2 = area2;
        self.perim_sum = perim_sum;
        true
    }
}

/// Copy-on-write board state with per-square priority-queue `news` scores.
#[derive(Clone)]
struct PqBoard {
    sq: Vec<Arc<SqDomain>>,
    news: [f64; 64],
    lines_dirty: u64,
}

impl PqBoard {
    fn from_domain_state(ds: &DomainState) -> Self {
        let nc = ds.live.len();
        let k = ds.k;
        let n_words = ds.n_words;
        let mut sq = Vec::with_capacity(nc);
        let mut news = [0.0f64; 64];
        for s in 0..nc {
            let slice = &ds.polys[s * k..(s + 1) * k];
            sq.push(Arc::new(SqDomain::from_slice(ds.live[s], slice, n_words)));
            news[s] = 1.0;
        }
        let all_mask = if nc >= 64 { u64::MAX } else { (1u64 << nc) - 1 };
        Self {
            sq,
            news,
            lines_dirty: all_mask,
        }
    }

    #[inline]
    fn log_potential(&self) -> f64 {
        let mut p = 0.0f64;
        for s in &self.sq {
            let v = if s.area2 > 0 {
                s.area2 as f64
            } else {
                (s.perim_sum.max(1)) as f64
            };
            p += v.ln();
        }
        p
    }

    /// Apply branch half-space or bin split to square `sq_i`. Returns `false` if domain empties.
    fn apply_branch(
        &mut self,
        sq_i: usize,
        kind: u8,
        thresh: i64,
        is_left: bool,
        k: usize,
        n_words: usize,
    ) -> bool {
        let s = Arc::make_mut(&mut self.sq[sq_i]);
        if kind == 0 {
            let t = thresh.clamp(0, k as i64) as usize;
            let mask = AngleMask::mask_below(t);
            let keep = if is_left { mask } else { !mask };
            let dead = s.live.and_not(keep);
            s.live &= keep;
            let ws = dead.words64();
            for wi in 0..n_words {
                let mut bits = ws[wi];
                let base_b = wi << 6;
                while bits != 0 {
                    let b = base_b + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    s.polys[b] = Poly::EMPTY;
                }
            }
        } else {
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
            let ws = s.live.words64();
            for wi in 0..n_words {
                let mut bits = ws[wi];
                let base_b = wi << 6;
                while bits != 0 {
                    let bin = base_b + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let next = s.polys[bin].clip_halfplane(ha, hb, hc, true);
                    if next.is_empty() {
                        s.live.clear(bin);
                        s.polys[bin] = Poly::EMPTY;
                    } else {
                        s.polys[bin] = next;
                    }
                }
            }
        }
        let ok = s.refresh_stats(n_words);
        self.news[sq_i] = 1.0;
        self.lines_dirty |= 1u64 << sq_i;
        ok
    }
}

/// Exact-integer stride-B cone-interpolated `f_eff` + Lemma-2 octant convex-cone envelope
/// for one sender square `s1` (zero lazy chunk scans in the hot pair loop!).
struct SourceEnv {
    s1: usize,
    bbox: [i32; 4],
    s_inc: Vec<i64>,             // len 4K (relative to mark s1)
    f_eff: Vec<i64>,             // len 4K (exact min(f_abs_cone, lemma2_chord_lb), relative to s1)
    env_rays: Vec<(usize, i64)>, // (r, e_rel_s1), typically ~40-80 rays for K=256!
    // Reusable scratch for stride-B exact cone-interpolated f_abs (zero per-call allocs!).
    coarse_left: Vec<i64>,
    coarse_right: Vec<i64>,
    ac: Vec<i64>,
    own_block: Vec<i64>,
    have_block: Vec<bool>,
    // Fallback chunk buffers when `!use_envelope` (Stage 4 exact raw-ray mode).
    s_all_cache: Vec<i64>,
    chunk_bbox: [[i32; 4]; MAX_CHUNKS],
    chunk_active: [bool; MAX_CHUNKS],
    has_precomputed_feff: bool,
}

impl SourceEnv {
    fn new(geom: &GeomTable) -> Self {
        let nr = 4 * geom.k;
        let nc = geom.n_anchors;
        let qc = geom.anchors_per_quad;
        let own_stride = 4 * (geom.anchor_stride + 1);
        Self {
            s1: 0,
            bbox: [0; 4],
            s_inc: vec![i64::MAX; nr],
            f_eff: vec![i64::MAX; nr],
            env_rays: Vec::with_capacity(nr),
            coarse_left: vec![i64::MAX; nc],
            coarse_right: vec![i64::MAX; nc],
            ac: vec![i64::MAX; nc],
            own_block: vec![i64::MAX; qc * own_stride],
            have_block: vec![false; qc],
            s_all_cache: vec![i64::MAX; nr],
            chunk_bbox: [[0i32; 4]; MAX_CHUNKS],
            chunk_active: [false; MAX_CHUNKS],
            has_precomputed_feff: false,
        }
    }

    /// Build `SourceEnv` for sender `s1`. Uses 100% exact `i128` arithmetic (zero floats).
    fn build(&mut self, s1: usize, sq1: &SqDomain, geom: &GeomTable, use_envelope: bool) {
        let k = geom.k;
        let nr = 4 * k;
        let half_nr = 2 * k;
        let n_words = geom.n_words;
        let l1 = sq1.live;
        let hw_quad = &geom.half_width_quad_flat;

        self.s1 = s1;
        self.bbox = sq1.bbox;
        self.env_rays.clear();

        // Fast path: stride-B exact cone-interpolated f_abs + exact s_inc + Lemma-2 octant envelope!
        let block_b = geom.anchor_stride;
        if use_envelope
            && k >= 8
            && k % 2 == 0
            && block_b >= 2
            && block_b <= 8
            && geom.anchors_per_quad >= 2
        {
            let qc = geom.anchors_per_quad;
            let nc = geom.n_anchors;
            let half_nc = nc / 2;
            let own_stride = 4 * (block_b + 1);

            self.s_inc.fill(i64::MAX);
            self.f_eff.fill(i64::MAX);
            self.coarse_left.fill(i64::MAX);
            self.coarse_right.fill(i64::MAX);
            self.have_block.fill(false);

            for q in 0..qc {
                let b0 = q * block_b;
                let mut blk_bits = 0u8;
                for s in 0..block_b {
                    if l1.contains(b0 + s) {
                        blk_bits |= 1u8 << s;
                    }
                }
                if blk_bits == 0 {
                    continue;
                }
                self.have_block[q] = true;
                self.ac.fill(i64::MAX);
                let own_base = q * own_stride;
                self.own_block[own_base..own_base + own_stride].fill(i64::MAX);

                for s in 0..block_b {
                    if (blk_bits >> s) & 1 == 0 {
                        continue;
                    }
                    let b = b0 + s;
                    let p = &sq1.polys[b];
                    let hw_b = &hw_quad[b * k..(b + 1) * k];

                    // 1. Coarse anchor rays (HALF_NC antipodal pairs), hoisting vertex casts once per bin!
                    let nv = p.len as usize;
                    let mut vx = [p.verts[0][0] as i64; 8];
                    let mut vy = [p.verts[0][1] as i64; 8];
                    for i in 1..nv {
                        vx[i] = p.verts[i][0] as i64;
                        vy[i] = p.verts[i][1] as i64;
                    }
                    if nv <= 4 {
                        let (vx0, vx1, vx2, vx3) = (vx[0], vx[1], vx[2], vx[3]);
                        let (vy0, vy1, vy2, vy3) = (vy[0], vy[1], vy[2], vy[3]);
                        for c in 0..half_nc {
                            let rx = geom.anchor_rx[c];
                            let ry = geom.anchor_ry[c];
                            let d0 = vx0 * rx + vy0 * ry;
                            let d1 = vx1 * rx + vy1 * ry;
                            let d2 = vx2 * rx + vy2 * ry;
                            let d3 = vx3 * rx + vy3 * ry;
                            let mn = d0.min(d1).min(d2.min(d3));
                            let mx = d0.max(d1).max(d2.max(d3));
                            let wbr = hw_b[(c * block_b) % k];
                            let v1 = mn + wbr;
                            if v1 < self.ac[c] {
                                self.ac[c] = v1;
                            }
                            let c2 = c + half_nc;
                            let v2 = -mx + wbr;
                            if v2 < self.ac[c2] {
                                self.ac[c2] = v2;
                            }
                        }
                    } else {
                        for c in 0..half_nc {
                            let rx = geom.anchor_rx[c];
                            let ry = geom.anchor_ry[c];
                            let mut mn = vx[0] * rx + vy[0] * ry;
                            let mut mx = mn;
                            for vi in 1..nv {
                                let d = vx[vi] * rx + vy[vi] * ry;
                                if d < mn {
                                    mn = d;
                                }
                                if d > mx {
                                    mx = d;
                                }
                            }
                            let wbr = hw_b[(c * block_b) % k];
                            let v1 = mn + wbr;
                            if v1 < self.ac[c] {
                                self.ac[c] = v1;
                            }
                            let c2 = c + half_nc;
                            let v2 = -mx + wbr;
                            if v2 < self.ac[c2] {
                                self.ac[c2] = v2;
                            }
                        }
                    }

                    // 2. Exact own-block rays + exact incident s_inc!
                    for quad in 0..2usize {
                        for sub in 0..=block_b {
                            let mut r = quad * k + b0 + sub;
                            if r >= nr {
                                r -= nr;
                            }
                            let mut r2 = r + half_nr;
                            if r2 >= nr {
                                r2 -= nr;
                            }
                            let (mn, mx) = p.min_max_proj_i64(geom.ray_x[r], geom.ray_y[r]);
                            let wbr = hw_b[r % k];
                            let v1 = mn + wbr;
                            let v2 = -mx + wbr;

                            let idx1 = own_base + quad * (block_b + 1) + sub;
                            if v1 < self.own_block[idx1] {
                                self.own_block[idx1] = v1;
                            }
                            let idx2 = own_base + (quad + 2) * (block_b + 1) + sub;
                            if v2 < self.own_block[idx2] {
                                self.own_block[idx2] = v2;
                            }
                            if sub == s || sub == s + 1 {
                                if v1 < self.s_inc[r] {
                                    self.s_inc[r] = v1;
                                }
                                if v2 < self.s_inc[r2] {
                                    self.s_inc[r2] = v2;
                                }
                            }
                        }
                    }
                }

                // Fold non-own-block coarse bounds into coarse_left/coarse_right.
                let skip_l_mod = q;
                let skip_r_mod = (q + 1) % qc;
                for c in 0..nc {
                    let cm = c % qc;
                    let v = self.ac[c];
                    if cm != skip_l_mod && v < self.coarse_left[c] {
                        self.coarse_left[c] = v;
                    }
                    if cm != skip_r_mod && v < self.coarse_right[c] {
                        self.coarse_right[c] = v;
                    }
                }
            }

            // Reconstruct exact lower bound `f_eff[0..4K]` via precomputed positive-cone coefficients!
            for quad in 0..4usize {
                for q in 0..qc {
                    let c0 = quad * qc + q;
                    let c1 = (c0 + 1) % nc;
                    let u = self.coarse_left[c0];
                    let v = self.coarse_right[c1];
                    let r_base = quad * k + q * block_b;
                    self.f_eff[r_base] = u;
                    if u < i64::MAX && v < i64::MAX {
                        let u128 = u as i128;
                        let v128 = v as i128;
                        for s in 1..block_b {
                            let j = r_base + s;
                            self.f_eff[j] = ((geom.cone_a[j] * u128 + geom.cone_b[j] * v128
                                - geom.sector_out_slack[j])
                                .div_euclid(geom.cone_d[j]))
                                as i64;
                        }
                    }
                    if self.have_block[q] {
                        let off = q * own_stride + quad * (block_b + 1);
                        for s in 0..block_b {
                            let ov = self.own_block[off + s];
                            if ov < self.f_eff[r_base + s] {
                                self.f_eff[r_base + s] = ov;
                            }
                        }
                    }
                }
            }

            // Exact integer Lemma-2 greedy TOLK-relaxed octant convex-cone thinning!
            let oct_bins = k / 2;
            let max_span = (oct_bins * 3 / 8).max(1);
            let mut added = [false; MAX_RAYS];
            let mut pts_r = [0usize; 129];
            let mut pts_step = [0usize; 129];

            for o in 0..8usize {
                let start = o * oct_bins;
                let mut npts = 0usize;
                for step in 0..=oct_bins {
                    let mut r = start + step;
                    if r >= nr {
                        r -= nr;
                    }
                    if self.s_inc[r] < i64::MAX {
                        pts_r[npts] = r;
                        pts_step[npts] = step;
                        npts += 1;
                    }
                }
                if npts == 0 {
                    continue;
                }
                let r0 = pts_r[0];
                let v0 = self.s_inc[r0] - geom.tolk_ticks[r0];
                if v0 < self.f_eff[r0] {
                    self.f_eff[r0] = v0;
                }
                if !added[r0] {
                    added[r0] = true;
                    self.env_rays.push((r0, v0));
                }
                let mut h = 0usize;
                while h + 1 < npts {
                    let r1 = pts_r[h];
                    let rx1 = geom.ray_x[r1] as i128;
                    let ry1 = geom.ray_y[r1] as i128;
                    let e1_rel = (self.s_inc[r1] - geom.tolk_ticks[r1]) as i128;
                    let max_g = (h + max_span).min(npts - 1);
                    let mut best_g = h + 1;
                    for g in ((h + 2)..=max_g).rev() {
                        let r2 = pts_r[g];
                        let rx2 = geom.ray_x[r2] as i128;
                        let ry2 = geom.ray_y[r2] as i128;
                        let e2_rel = (self.s_inc[r2] - geom.tolk_ticks[r2]) as i128;
                        let d = rx1 * ry2 - ry1 * rx2;
                        debug_assert!(d > 0);
                        let mut ok = true;
                        for m in (h + 1)..g {
                            let rm = pts_r[m];
                            let rxm = geom.ray_x[rm] as i128;
                            let rym = geom.ray_y[rm] as i128;
                            let a = rxm * ry2 - rym * rx2;
                            let b = rx1 * rym - ry1 * rxm;
                            debug_assert!(a > 0 && b > 0);
                            if d * (self.s_inc[rm] as i128) < a * e1_rel + b * e2_rel {
                                ok = false;
                                break;
                            }
                        }
                        if ok {
                            best_g = g;
                            break;
                        }
                    }
                    let r2 = pts_r[best_g];
                    let v2 = self.s_inc[r2] - geom.tolk_ticks[r2];
                    if v2 < self.f_eff[r2] {
                        self.f_eff[r2] = v2;
                    }
                    if !added[r2] {
                        added[r2] = true;
                        self.env_rays.push((r2, v2));
                    }

                    let s1_step = pts_step[h];
                    let s2_step = pts_step[best_g];
                    if s2_step > s1_step + 1 {
                        let rx2 = geom.ray_x[r2] as i128;
                        let ry2 = geom.ray_y[r2] as i128;
                        let d = rx1 * ry2 - ry1 * rx2;
                        let e2_rel = v2 as i128;
                        for step in (s1_step + 1)..s2_step {
                            let mut re = start + step;
                            if re >= nr {
                                re -= nr;
                            }
                            let rxe = geom.ray_x[re] as i128;
                            let rye = geom.ray_y[re] as i128;
                            let a = rxe * ry2 - rye * rx2;
                            let b = rx1 * rye - ry1 * rxe;
                            let chord_val = (a * e1_rel + b * e2_rel).div_euclid(d) as i64;
                            if chord_val < self.f_eff[re] {
                                self.f_eff[re] = chord_val;
                            }
                        }
                    }
                    h = best_g;
                }
            }
            self.has_precomputed_feff = true;
            return;
        }

        // Exact fallback (small K < 8, anchor_stride == 1, or Stage 4 `!use_envelope`).
        self.has_precomputed_feff = false;
        for j in 0..half_nr {
            let j_mod = j % k;
            let j_opp = j + half_nr;
            let b_a = j_mod;
            let b_b = if b_a == 0 { k - 1 } else { b_a - 1 };
            let rx = geom.ray_x[j];
            let ry = geom.ray_y[j];
            let mut best1 = i64::MAX;
            let mut best2 = i64::MAX;
            if l1.contains(b_a) {
                let (mn, mx) = sq1.polys[b_a].min_max_proj_i64(rx, ry);
                let w = hw_quad[b_a * k + j_mod];
                if mn + w < best1 {
                    best1 = mn + w;
                }
                if -mx + w < best2 {
                    best2 = -mx + w;
                }
            }
            if l1.contains(b_b) {
                let (mn, mx) = sq1.polys[b_b].min_max_proj_i64(rx, ry);
                let w = hw_quad[b_b * k + j_mod];
                if mn + w < best1 {
                    best1 = mn + w;
                }
                if -mx + w < best2 {
                    best2 = -mx + w;
                }
            }
            self.s_inc[j] = best1;
            self.s_inc[j_opp] = best2;
            self.s_all_cache[j] = i64::MAX;
            self.s_all_cache[j_opp] = i64::MAX;
        }
        let n_chunks = geom.n_chunks;
        for c in 0..n_chunks {
            let cm = l1 & geom.chunk_masks[c];
            if cm.is_empty() {
                self.chunk_active[c] = false;
                continue;
            }
            self.chunk_active[c] = true;
            let b0 = cm.first_bit().unwrap();
            let (mut x0, mut x1, mut y0, mut y1) = sq1.polys[b0].bbox();
            let ws = cm.words64();
            for wi in 0..n_words {
                let mut bits = ws[wi];
                let base_b = wi << 6;
                while bits != 0 {
                    let b = base_b + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let (bx0, bx1, by0, by1) = sq1.polys[b].bbox();
                    if bx0 < x0 { x0 = bx0; }
                    if bx1 > x1 { x1 = bx1; }
                    if by0 < y0 { y0 = by0; }
                    if by1 > y1 { y1 = by1; }
                }
            }
            self.chunk_bbox[c] = [x0, x1, y0, y1];
        }
        for r in 0..nr {
            if self.s_inc[r] < i64::MAX {
                self.env_rays.push((r, self.s_inc[r]));
            }
        }
    }

    /// Exact lazy `s_all[j]` used ONLY in the rare `!has_precomputed_feff` fallback.
    #[inline]
    fn f_eff_lazy(&mut self, sq1: &SqDomain, geom: &GeomTable, j: usize) -> i64 {
        let mut sa = self.s_all_cache[j];
        if sa == i64::MAX {
            let k = geom.k;
            let j_mod = j % k;
            let rx = geom.ray_x[j];
            let ry = geom.ray_y[j];
            let l1 = sq1.live;
            let n_words = geom.n_words;
            let hw_quad = &geom.half_width_quad_flat;
            let mut best = self.s_inc[j];
            for c in 0..geom.n_chunks {
                if !self.chunk_active[c] {
                    continue;
                }
                let [cx0, cx1, cy0, cy1] = self.chunk_bbox[c];
                let mp = (if rx >= 0 { cx0 } else { cx1 } as i64) * rx
                    + (if ry >= 0 { cy0 } else { cy1 } as i64) * ry;
                if mp + geom.chunk_min_w_quad[c][j_mod] >= best {
                    continue;
                }
                let cm = l1 & geom.chunk_masks[c];
                let cws = cm.words64();
                for wi in 0..n_words {
                    let mut cbits = cws[wi];
                    let cb = wi << 6;
                    while cbits != 0 {
                        let b1 = cb + cbits.trailing_zeros() as usize;
                        cbits &= cbits - 1;
                        let v = sq1.polys[b1].min_proj_i64(rx, ry) + hw_quad[b1 * k + j_mod];
                        if v < best {
                            best = v;
                        }
                    }
                }
            }
            sa = best;
            self.s_all_cache[j] = sa;
        }
        sa
    }
}

#[derive(Clone, Copy)]
struct ActEnv {
    r_mod: u32,
    tol: u32,
    rx: i64,
    ry: i64,
    base_tol: i64,
}

/// Reusable scratch buffers for `receive_pair_pq` and `propagate_lines_pq` (zero allocs in hot loop!).
struct PqScratch {
    active_env: Vec<ActEnv>,
    hit_env: Vec<(u16, u8)>, // (ei, cm)
    pair_gen: u32,
    pair_feff_gen: Vec<u32>,
    pair_feff_base: Vec<i64>,
    pending_edits: Vec<(usize, Poly)>,
    contribs: [i64; 64],
}

impl PqScratch {
    fn new(geom: &GeomTable) -> Self {
        let nr = 4 * geom.k;
        Self {
            active_env: Vec::with_capacity(nr),
            hit_env: Vec::with_capacity(nr),
            pair_gen: 0,
            pair_feff_gen: vec![0u32; nr],
            pair_feff_base: vec![i64::MAX; nr],
            pending_edits: Vec::with_capacity(geom.k),
            contribs: [0i64; 64],
        }
    }

    #[inline]
    fn bump_pair_gen(&mut self) -> u32 {
        self.pair_gen = self.pair_gen.wrapping_add(1);
        if self.pair_gen == 0 {
            self.pair_feff_gen.fill(0);
            self.pair_gen = 1;
        }
        self.pair_gen
    }
}

#[inline]
fn apart_aabb(ctx: &CoreContext, s1: usize, b1: [i32; 4], s2: usize, b2: [i32; 4]) -> bool {
    let touch = 2 * ctx.max_xout;
    let [mx1, my1] = ctx.coords[s1];
    let [mx2, my2] = ctx.coords[s2];
    (mx1 + b1[0] as i64) - (mx2 + b2[1] as i64) >= touch
        || (mx2 + b2[0] as i64) - (mx1 + b1[1] as i64) >= touch
        || (my1 + b1[2] as i64) - (my2 + b2[3] as i64) >= touch
        || (my2 + b2[2] as i64) - (my1 + b1[3] as i64) >= touch
}

/// Clip square `s2` against sender `env` (`s1`). Returns `Err(EmptyDomain)` if `s2` becomes empty.
fn receive_pair_pq(
    ctx: &CoreContext,
    board: &mut PqBoard,
    s2: usize,
    env: &mut SourceEnv,
    sc: &mut PqScratch,
    use_tol: bool,
) -> Result<bool, LeafReason> {
    let s1 = env.s1;
    let b2_box = board.sq[s2].bbox;
    if apart_aabb(ctx, s1, env.bbox, s2, b2_box) {
        return Ok(false);
    }
    let geom = ctx.geom;
    let k = geom.k;
    let n_words = geom.n_words;
    let hw_quad = &geom.half_width_quad_flat;
    let [mx1, my1] = ctx.coords[s1];
    let [mx2, my2] = ctx.coords[s2];
    let dmx = mx2 - mx1;
    let dmy = my2 - my1;
    let [s2_x0, s2_x1, s2_y0, s2_y1] = b2_box;

    sc.active_env.clear();
    let mut pair_sep = false;
    for &(r, e_rel_s1) in &env.env_rays {
        let rx = geom.ray_x[r];
        let ry = geom.ray_y[r];
        let r_mod = r % k;
        let base = e_rel_s1 - (dmx * rx + dmy * ry);
        let tol = if use_tol { (rx.abs() + ry.abs()) << 1 } else { 0 };
        let base_tol = base - tol;
        let min_p2 = (if rx >= 0 { s2_x0 } else { s2_x1 } as i64) * rx
            + (if ry >= 0 { s2_y0 } else { s2_y1 } as i64) * ry;
        if min_p2 >= geom.max_half_width_quad[r_mod] + base_tol {
            pair_sep = true;
            break;
        }
        let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
            + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
        if max_p2 >= geom.min_half_width_quad[r_mod] + base_tol {
            sc.active_env.push(ActEnv {
                r_mod: r_mod as u32,
                tol: tol as u32,
                rx,
                ry,
                base_tol,
            });
        }
    }
    if pair_sep {
        return Ok(false);
    }

    let pair_gen = sc.bump_pair_gen();
    sc.pending_edits.clear();

    let sq1_ro = &*board.sq[s1];
    let sq2_ro = &*board.sq[s2];
    let [s1_x0, s1_x1, s1_y0, s1_y1] = env.bbox;
    let has_pre_feff = env.has_precomputed_feff;
    let mut last_sep_ei: usize = usize::MAX;

    let ws2 = sq2_ro.live.words64();
    for wi2 in 0..n_words {
        let mut bits2 = ws2[wi2];
        let base_b2 = wi2 << 6;
        while bits2 != 0 {
            let b2 = base_b2 + bits2.trailing_zeros() as usize;
            bits2 &= bits2 - 1;
            let poly2 = sq2_ro.polys[b2];
            let nv = poly2.len as usize;
            let all_mask: u8 = ((1u16 << nv) - 1) as u8;
            let hw_b2 = &hw_quad[b2 * k..(b2 + 1) * k];

            let mut vx = [poly2.verts[0][0] as i64; 8];
            let mut vy = [poly2.verts[0][1] as i64; 8];
            for i in 1..nv {
                vx[i] = poly2.verts[i][0] as i64;
                vy[i] = poly2.verts[i][1] as i64;
            }

            // Ultra-fast single-ray cache from previous bin.
            if last_sep_ei < sc.active_env.len() {
                let ae = sc.active_env[last_sep_ei];
                let thresh_tol = hw_b2[ae.r_mod as usize] + ae.base_tol;
                let mut all_ok = true;
                for vi in 0..nv {
                    if vx[vi] * ae.rx + vy[vi] * ae.ry < thresh_tol {
                        all_ok = false;
                        break;
                    }
                }
                if all_ok {
                    continue;
                }
            }

            // Stage 1A: scan tiny Lemma-2 active envelope.
            let mut cov_all = 0u8;
            sc.hit_env.clear();
            if nv <= 4 {
                let (vx0, vx1, vx2, vx3) = (vx[0], vx[1], vx[2], vx[3]);
                let (vy0, vy1, vy2, vy3) = (vy[0], vy[1], vy[2], vy[3]);
                for (ei, ae) in sc.active_env.iter().enumerate() {
                    let thresh_tol = hw_b2[ae.r_mod as usize] + ae.base_tol;
                    let (rx, ry) = (ae.rx, ae.ry);
                    let cm = (((vx0 * rx + vy0 * ry >= thresh_tol) as u8)
                        | (((vx1 * rx + vy1 * ry >= thresh_tol) as u8) << 1)
                        | (((vx2 * rx + vy2 * ry >= thresh_tol) as u8) << 2)
                        | (((vx3 * rx + vy3 * ry >= thresh_tol) as u8) << 3))
                        & all_mask;
                    if cm != 0 {
                        sc.hit_env.push((ei as u16, cm));
                        cov_all |= cm;
                        if cov_all == all_mask {
                            if cm == all_mask {
                                last_sep_ei = ei;
                            }
                            break;
                        }
                    }
                }
            } else {
                let [bx0, bx1, by0, by1] = sq2_ro.bin_bbox[b2];
                let (bx0, bx1, by0, by1) = (bx0 as i64, bx1 as i64, by0 as i64, by1 as i64);
                let (vx0, vx1, vx2, vx3) = (vx[0], vx[1], vx[2], vx[3]);
                let (vx4, vx5, vx6, vx7) = (vx[4], vx[5], vx[6], vx[7]);
                let (vy0, vy1, vy2, vy3) = (vy[0], vy[1], vy[2], vy[3]);
                let (vy4, vy5, vy6, vy7) = (vy[4], vy[5], vy[6], vy[7]);
                for (ei, ae) in sc.active_env.iter().enumerate() {
                    let thresh_tol = hw_b2[ae.r_mod as usize] + ae.base_tol;
                    let (rx, ry) = (ae.rx, ae.ry);
                    let x0 = rx * bx0;
                    let x1 = rx * bx1;
                    let y0 = ry * by0;
                    let y1 = ry * by1;
                    if x0.max(x1) + y0.max(y1) < thresh_tol {
                        continue;
                    }
                    if x0.min(x1) + y0.min(y1) >= thresh_tol {
                        last_sep_ei = ei;
                        cov_all = all_mask;
                        break;
                    }
                    let cm = (((vx0 * rx + vy0 * ry >= thresh_tol) as u8)
                        | (((vx1 * rx + vy1 * ry >= thresh_tol) as u8) << 1)
                        | (((vx2 * rx + vy2 * ry >= thresh_tol) as u8) << 2)
                        | (((vx3 * rx + vy3 * ry >= thresh_tol) as u8) << 3)
                        | (((vx4 * rx + vy4 * ry >= thresh_tol) as u8) << 4)
                        | (((vx5 * rx + vy5 * ry >= thresh_tol) as u8) << 5)
                        | (((vx6 * rx + vy6 * ry >= thresh_tol) as u8) << 6)
                        | (((vx7 * rx + vy7 * ry >= thresh_tol) as u8) << 7))
                        & all_mask;
                    if cm != 0 {
                        sc.hit_env.push((ei as u16, cm));
                        cov_all |= cm;
                        if cov_all == all_mask {
                            if cm == all_mask {
                                last_sep_ei = ei;
                            }
                            break;
                        }
                    }
                }
            }
            if cov_all == all_mask {
                continue;
            }
            let mut uncovered = all_mask & !cov_all;

            // Stage 1B: 8 incident rays of b2 with cached O(1) precomputed stride-B f_eff[j]!
            let inc2 = geom.incident_rays(b2);
            let mut inc2_thresh = [i64::MAX; 8];
            for (idx, &j) in inc2.iter().enumerate() {
                let j_mod = j % k;
                let base = if sc.pair_feff_gen[j] == pair_gen {
                    sc.pair_feff_base[j]
                } else {
                    sc.pair_feff_gen[j] = pair_gen;
                    let rx = geom.ray_x[j];
                    let ry = geom.ray_y[j];
                    let dm_dot = dmx * rx + dmy * ry;
                    let max_p2 = (if rx >= 0 { s2_x1 } else { s2_x0 } as i64) * rx
                        + (if ry >= 0 { s2_y1 } else { s2_y0 } as i64) * ry;
                    let tol_j = if use_tol { (rx.abs() + ry.abs()) << 1 } else { 0 };
                    let min_hw = geom.min_half_width_quad[j_mod];
                    let bval = if has_pre_feff {
                        let fe = env.f_eff[j];
                        if fe == i64::MAX {
                            i64::MAX
                        } else {
                            let b = fe - dm_dot;
                            if max_p2 >= min_hw + b - tol_j {
                                b
                            } else {
                                i64::MAX
                            }
                        }
                    } else {
                        let min_p1 = (if rx >= 0 { s1_x0 } else { s1_x1 } as i64) * rx
                            + (if ry >= 0 { s1_y0 } else { s1_y1 } as i64) * ry;
                        if dm_dot + max_p2 - min_p1 < 2 * min_hw - tol_j {
                            i64::MAX
                        } else {
                            let fe = env.f_eff_lazy(sq1_ro, geom, j);
                            let b = fe - dm_dot;
                            if max_p2 >= min_hw + b - tol_j {
                                b
                            } else {
                                i64::MAX
                            }
                        }
                    };
                    sc.pair_feff_base[j] = bval;
                    bval
                };
                if base == i64::MAX {
                    continue;
                }
                let rx = geom.ray_x[j];
                let ry = geom.ray_y[j];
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
            if uncovered == 0 {
                continue;
            }

            // Stage 2: Exact outward-rounded union clip on transition edges.
            let covered_mask = all_mask & !uncovered;
            if covered_mask == 0 {
                sc.pending_edits.push((b2, Poly::EMPTY));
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
                for &(ei_u16, cm) in &sc.hit_env {
                    if (cm & trans_in_mask) == 0 {
                        continue;
                    }
                    let ae = sc.active_env[ei_u16 as usize];
                    let thresh = hw_b2[ae.r_mod as usize] + ae.base_tol + (ae.tol as i64);
                    let (rx, ry) = (ae.rx, ae.ry);
                    for ti in 0..n_trans {
                        let (vi, _vj) = trans_edges[ti];
                        if (cm & (1u8 << vi)) == 0 {
                            continue;
                        }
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
                for (idx, &j) in inc2.iter().enumerate() {
                    let thresh = inc2_thresh[idx];
                    if thresh == i64::MAX {
                        continue;
                    }
                    let rx = geom.ray_x[j];
                    let ry = geom.ray_y[j];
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
                    continue;
                }
            }

            let next = poly2.finish_from_transitions(
                covered_mask,
                &trans_edges[..n_trans],
                &best_num[..n_trans],
                &best_den[..n_trans],
            );
            if next != poly2 {
                sc.pending_edits.push((b2, next));
            }
        }
    }

    if sc.pending_edits.is_empty() {
        return Ok(false);
    }

    let old_area2 = board.sq[s2].area2;
    let old_perim = board.sq[s2].perim_sum;
    let old_live = board.sq[s2].n_live;
    let sq2_mut = Arc::make_mut(&mut board.sq[s2]);
    for &(b2, next_poly) in &sc.pending_edits {
        if next_poly.is_empty() {
            sq2_mut.live.clear(b2);
            sq2_mut.polys[b2] = Poly::EMPTY;
        } else {
            sq2_mut.polys[b2] = next_poly;
        }
    }
    if !sq2_mut.refresh_stats(n_words) {
        return Err(LeafReason::EmptyDomain { sq: s2 });
    }
    let new_area2 = sq2_mut.area2;
    let new_perim = sq2_mut.perim_sum;
    let new_live = sq2_mut.n_live;
    let frac_drop = if old_area2 > 0 {
        ((old_area2 - new_area2) as f64 / (old_area2 as f64)).max(0.0)
    } else if old_perim > 0 {
        ((old_perim - new_perim) as f64 / (old_perim as f64)).max(0.0)
    } else {
        0.0
    };
    let bin_bonus = if new_live < old_live { 0.25 } else { 0.0 };
    board.news[s2] += frac_drop + bin_bonus;
    board.lines_dirty |= 1u64 << s2;
    Ok(true)
}

#[inline]
fn sq_chord_lb(ctx: &CoreContext, sq: &SqDomain, s: usize, is_vertical: bool, c: i64) -> i64 {
    let m = sq.live;
    if m.is_empty() {
        return i64::MAX / 64;
    }
    let m_coord = if is_vertical {
        ctx.coords[s][0]
    } else {
        ctx.coords[s][1]
    };
    let [bx0, bx1, by0, by1] = sq.bbox;
    let (lo, hi) = if is_vertical {
        (m_coord + bx0 as i64, m_coord + bx1 as i64)
    } else {
        (m_coord + by0 as i64, m_coord + by1 as i64)
    };
    if lo >= c + ctx.max_xout || hi <= c - ctx.max_xout {
        return 0;
    }
    let eval_bin = |b: usize| -> i64 {
        let [x0, x1, y0, y1] = sq.bin_bbox[b];
        let (blo, bhi) = if is_vertical {
            (m_coord + x0 as i64, m_coord + x1 as i64)
        } else {
            (m_coord + y0 as i64, m_coord + y1 as i64)
        };
        let delta = (blo - c).abs().max((bhi - c).abs());
        ctx.geom.chord_lb(b, delta)
    };
    let b_first = m.first_bit().unwrap();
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
    for wi in 0..ctx.geom.n_words {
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

/// Exact canonical H/V chord line cuts & forbidden-slab clipping on `PqBoard`.
fn propagate_lines_pq(
    ctx: &CoreContext,
    board: &mut PqBoard,
    sc: &mut PqScratch,
    do_slab_clip: bool,
) -> Result<bool, LeafReason> {
    if board.lines_dirty == 0 && do_slab_clip {
        return Ok(false);
    }
    let geom = ctx.geom;
    let n_words = geom.n_words;
    let board_len = 2 * geom.half_board;
    let check_mask = if board.lines_dirty != 0 {
        board.lines_dirty
    } else {
        let nc = ctx.core_marks.len();
        if nc >= 64 { u64::MAX } else { (1u64 << nc) - 1 }
    };
    if do_slab_clip {
        board.lines_dirty = 0;
    }
    let mut changed = false;

    for &(is_vertical, lines, near_masks) in &[
        (false, &ctx.h_lines, &ctx.h_near),
        (true, &ctx.v_lines, &ctx.v_near),
    ] {
        for (li, &c) in lines.iter().enumerate() {
            let near = near_masks[li];
            if (near & check_mask) == 0 {
                continue;
            }
            let mut total = 0i64;
            let mut sm = near;
            while sm != 0 {
                let s = sm.trailing_zeros() as usize;
                sm &= sm - 1;
                let lb = sq_chord_lb(ctx, &board.sq[s], s, is_vertical, c);
                sc.contribs[s] = lb;
                total += lb;
            }
            if total > board_len {
                return Err(if is_vertical {
                    LeafReason::LineCutV { c }
                } else {
                    LeafReason::LineCutH { c }
                });
            }
            if do_slab_clip && total + 2 * geom.unit > board_len {
                let mut sm = near;
                while sm != 0 {
                    let s = sm.trailing_zeros() as usize;
                    sm &= sm - 1;
                    let slack = board_len - (total - sc.contribs[s]);
                    if slack >= 2 * geom.unit {
                        continue;
                    }
                    let m_coord = if is_vertical {
                        ctx.coords[s][0]
                    } else {
                        ctx.coords[s][1]
                    };
                    sc.pending_edits.clear();
                    {
                        let sq_ro = &*board.sq[s];
                        let ws = sq_ro.live.words64();
                        for wi in 0..n_words {
                            let mut bits = ws[wi];
                            let base_b = wi << 6;
                            while bits != 0 {
                                let b = base_b + bits.trailing_zeros() as usize;
                                bits &= bits - 1;
                                let Some(df) = geom.forbidden_slab_radius(b, slack) else {
                                    continue;
                                };
                                let poly = sq_ro.polys[b];
                                let (x0, x1, y0, y1) = poly.bbox();
                                let (lo, hi) = if is_vertical {
                                    (m_coord + x0 as i64, m_coord + x1 as i64)
                                } else {
                                    (m_coord + y0 as i64, m_coord + y1 as i64)
                                };
                                let left_dead = lo >= c - df;
                                let right_dead = hi <= c + df;
                                if left_dead && right_dead {
                                    sc.pending_edits.push((b, Poly::EMPTY));
                                } else if left_dead {
                                    let thr = (c + df - m_coord) as i128;
                                    let next = if is_vertical {
                                        poly.clip_halfplane(1, 0, thr, false)
                                    } else {
                                        poly.clip_halfplane(0, 1, thr, false)
                                    };
                                    if next != poly {
                                        sc.pending_edits.push((b, next));
                                    }
                                } else if right_dead {
                                    let thr = -((c - df - m_coord) as i128);
                                    let next = if is_vertical {
                                        poly.clip_halfplane(-1, 0, thr, false)
                                    } else {
                                        poly.clip_halfplane(0, -1, thr, false)
                                    };
                                    if next != poly {
                                        sc.pending_edits.push((b, next));
                                    }
                                }
                            }
                        }
                    }
                    if !sc.pending_edits.is_empty() {
                        let old_area2 = board.sq[s].area2;
                        let old_live = board.sq[s].n_live;
                        let sq_mut = Arc::make_mut(&mut board.sq[s]);
                        for &(b, next_poly) in &sc.pending_edits {
                            if next_poly.is_empty() {
                                sq_mut.live.clear(b);
                                sq_mut.polys[b] = Poly::EMPTY;
                            } else {
                                sq_mut.polys[b] = next_poly;
                            }
                        }
                        if !sq_mut.refresh_stats(n_words) {
                            return Err(LeafReason::EmptyDomain { sq: s });
                        }
                        let new_area2 = sq_mut.area2;
                        let new_live = sq_mut.n_live;
                        if old_area2 > 0 {
                            board.news[s] +=
                                ((old_area2 - new_area2) as f64 / old_area2 as f64).max(0.0);
                        }
                        if new_live < old_live {
                            board.news[s] += 0.25;
                        }
                        board.lines_dirty |= 1u64 << s;
                        changed = true;
                    }
                }
            }
        }
    }
    Ok(changed)
}

/// Priority-queue single-square propagation using Lemma-2 octant convex-cone envelopes.
fn propagate_pq(
    ctx: &CoreContext,
    board: &mut PqBoard,
    env: &mut SourceEnv,
    sc: &mut PqScratch,
    max_steps: usize,
    tol_news: f64,
    use_envelope: bool,
    use_line_cuts: bool,
    use_tol: bool,
) -> Result<(), LeafReason> {
    let nc = ctx.core_marks.len();
    let unit_f = ctx.geom.unit as f64;
    let mut steps = 0usize;

    while steps < max_steps {
        let mut best_s1: Option<usize> = None;
        let mut best_key = 0.0f64;
        for s in 0..nc {
            let nw = board.news[s];
            if nw <= tol_news {
                continue;
            }
            let [x0, x1, y0, y1] = board.sq[s].bbox;
            let span = ((x1 as i64 - x0 as i64) + (y1 as i64 - y0 as i64)) as f64 / unit_f;
            let key = nw / (span + 0.02);
            if key > best_key {
                best_key = key;
                best_s1 = Some(s);
            }
        }
        let Some(s1) = best_s1 else {
            if use_line_cuts && propagate_lines_pq(ctx, board, sc, true)? {
                continue;
            }
            break;
        };

        env.build(s1, &board.sq[s1], ctx.geom, use_envelope);
        board.news[s1] = 0.0;
        steps += 1;

        for &(s2, _, _) in &ctx.neighbors[s1] {
            receive_pair_pq(ctx, board, s2, env, sc, use_tol)?;
        }

        if use_line_cuts && steps % 24 == 0 {
            propagate_lines_pq(ctx, board, sc, false)?;
        }
    }

    if use_line_cuts {
        propagate_lines_pq(ctx, board, sc, false)?;
    }
    Ok(())
}

/// Immediately pull all non-apart neighbors into freshly-split square `sq_i`,
/// caching parent `SourceEnv`s across all lookahead candidates at the same node.
fn pull_neighbors_cached(
    ctx: &CoreContext,
    board: &mut PqBoard,
    sq_i: usize,
    use_envelope: bool,
    use_tol: bool,
    sc: &mut PqScratch,
    parent_envs: &mut Vec<SourceEnv>,
    env_slot: &mut [u8; 64],
) -> Result<(), LeafReason> {
    let bi_box = board.sq[sq_i].bbox;
    for &(nbr, _, _) in &ctx.neighbors[sq_i] {
        if apart_aabb(ctx, nbr, board.sq[nbr].bbox, sq_i, bi_box) {
            continue;
        }
        let slot = if env_slot[nbr] == u8::MAX {
            let s = parent_envs.len();
            let mut e = SourceEnv::new(ctx.geom);
            e.build(nbr, &board.sq[nbr], ctx.geom, use_envelope);
            parent_envs.push(e);
            env_slot[nbr] = s as u8;
            s
        } else {
            env_slot[nbr] as usize
        };
        receive_pair_pq(ctx, board, sq_i, &mut parent_envs[slot], sc, use_tol)?;
    }
    board.news[sq_i] = 1.0;
    Ok(())
}

#[derive(Clone, Copy)]
struct SplitCand {
    sq: usize,
    kind: u8,
    thresh: i64,
}

#[derive(Clone, Copy)]
pub struct PqSolveConfig {
    pub max_nodes: usize,
    pub max_depth: usize,
    pub root_prop_steps: usize,
    pub node_prop_steps: usize,
    pub lookahead_candidates: usize,
    pub lookahead_steps: usize,
    pub use_envelope: bool,
    pub use_tol: bool,
    pub strong_branching: bool,
    pub wide_branching: bool,
}

/// Generate candidate splits across ALL 5 kinds (`kind=0..=4`) and ALL squares,
/// weighted by intact over-packed rows/columns, hole-free neighborhoods, and span!
fn generate_pq_candidates(
    ctx: &CoreContext,
    board: &PqBoard,
    all_marks: &[[i64; 2]],
) -> Vec<(f64, SplitCand)> {
    const DIRS: [(u8, i64, i64); 4] = [(1, 1, 0), (2, 0, 1), (3, 1, 1), (4, 1, -1)];
    let nc = ctx.core_marks.len();
    let m = all_marks.len();
    let geom = ctx.geom;
    let k = geom.k;
    let n_words = geom.n_words;
    let unit = geom.unit;
    let board_len = 2 * geom.half_board;
    let occ_mask = ctx.occ_mask;
    let full_mask = if m >= 64 { u64::MAX } else { (1u64 << m) - 1 };
    let hole_mask = full_mask & !occ_mask;

    // Precompute per-local-square intact row & intact column status + close holes!
    let mut row_occ = [0usize; 64];
    let mut row_hole = [false; 64];
    let mut col_occ = [0usize; 64];
    let mut col_hole = [false; 64];
    let mut close_holes = [0u32; 64];
    let close_dist = 2 * unit;

    for s in 0..nc {
        let [sx, sy] = ctx.coords[s];
        let mut r_c = 0usize;
        let mut r_h = false;
        let mut c_c = 0usize;
        let mut c_h = false;
        let mut ch = 0u32;
        for (mi, &[mx, my]) in all_marks.iter().enumerate() {
            let is_occ = ((occ_mask >> mi) & 1) != 0;
            if my == sy {
                if is_occ {
                    r_c += 1;
                } else {
                    r_h = true;
                }
            }
            if mx == sx {
                if is_occ {
                    c_c += 1;
                } else {
                    c_h = true;
                }
            }
            if !is_occ && (mx - sx).abs() <= close_dist && (my - sy).abs() <= close_dist {
                ch += 1;
            }
        }
        row_occ[s] = r_c;
        row_hole[s] = r_h;
        col_occ[s] = c_c;
        col_hole[s] = c_h;
        close_holes[s] = ch;
    }
    let _ = hole_mask;

    let mut cands = Vec::with_capacity(nc * 5);
    for s in 0..nc {
        let sq = &*board.sq[s];
        let intact_over_row = !row_hole[s] && (row_occ[s] as i64) * unit > board_len;
        let intact_over_col = !col_hole[s] && (col_occ[s] as i64) * unit > board_len;

        let mut weight = if intact_over_row || intact_over_col {
            2.5
        } else if (!row_hole[s] || !col_hole[s]) && close_holes[s] == 0 {
            1.6
        } else if close_holes[s] == 0 {
            1.25
        } else {
            0.85
        };

        let [bx0, bx1, by0, by1] = sq.bbox;
        let span_xy = ((bx1 as i64 - bx0 as i64) + (by1 as i64 - by0 as i64)) as f64 / (unit as f64);
        if span_xy < 0.35 && span_xy > 0.01 {
            weight *= 1.3;
        }

        let ws = sq.live.words64();
        for &(kind, bx, by) in &DIRS {
            let mut lo = i64::MAX;
            let mut hi = i64::MIN;
            let mut sum_w = 0.0f64;
            let mut cnt = 0usize;
            for wi in 0..n_words {
                let mut bits = ws[wi];
                let base_b = wi << 6;
                while bits != 0 {
                    let b = base_b + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let (mn, mx) = sq.polys[b].min_max_proj_i64(bx, by);
                    if mn < lo {
                        lo = mn;
                    }
                    if mx > hi {
                        hi = mx;
                    }
                    sum_w += (mx - mn) as f64;
                    cnt += 1;
                }
            }
            if cnt == 0 || hi - lo < 4 {
                continue;
            }
            let total_span = (hi - lo) as f64;
            let avg_bin_w = sum_w / (cnt as f64);
            let mut score = ((total_span - 0.75 * avg_bin_w) + 0.15 * total_span) * weight;
            if kind >= 3 {
                score *= 0.7071;
            }
            if (kind == 2 && intact_over_row) || (kind == 1 && intact_over_col) {
                score *= 1.35;
            }
            let mid = ((lo as i128) + (hi as i128)).div_euclid(2) as i64;
            cands.push((score, SplitCand { sq: s, kind, thresh: mid }));
        }

        let nlive = sq.n_live;
        if nlive >= 2 {
            if let Some(cut_bin) = sq.live.nth_set_bit(nlive / 2) {
                let angle_span = (nlive as f64) / (k as f64);
                let score = angle_span * (unit as f64) * 0.45 * weight;
                cands.push((
                    score,
                    SplitCand {
                        sq: s,
                        kind: 0,
                        thresh: cut_bin as i64,
                    },
                ));
            }
        }
    }

    cands.sort_by(|a, b| b.0.total_cmp(&a.0));
    cands
}

/// Solve from a `DomainState` using priority-queue Lemma-2 strong branching.
/// Returns `Ok(ProofNode)` on success, or `Err(root_pq_board)` if exhausted (allowing caller to
/// reuse the already-propagated root board for Stage 2/3/4 without redoing root propagation!).
fn solve_pq_from_board(
    ctx: &CoreContext,
    all_marks: &[[i64; 2]],
    root: &PqBoard,
    cfg: PqSolveConfig,
) -> Option<ProofNode> {
    let mut b = root.clone();
    let mut env = SourceEnv::new(ctx.geom);
    let mut sc = PqScratch::new(ctx.geom);
    let mut nodes = 0usize;

    #[allow(clippy::too_many_arguments)]
    fn rec(
        ctx: &CoreContext,
        all_marks: &[[i64; 2]],
        b: &mut PqBoard,
        env: &mut SourceEnv,
        sc: &mut PqScratch,
        depth: usize,
        cfg: PqSolveConfig,
        parent_finalists: Option<&[(usize, u8)]>,
        nodes: &mut usize,
    ) -> Option<ProofNode> {
        *nodes += 1;
        let k = ctx.geom.k;
        let n_words = ctx.geom.n_words;
        let steps = if depth == 0 {
            cfg.root_prop_steps
        } else {
            cfg.node_prop_steps
        };
        if let Err(reason) = propagate_pq(
            ctx,
            b,
            env,
            sc,
            steps,
            0.02,
            cfg.use_envelope,
            true,
            cfg.use_tol,
        ) {
            return Some(ProofNode::Leaf { reason });
        }
        if depth == 0 || cfg.strong_branching {
            let polish_steps = if depth == 0 { steps } else { 320 };
            if let Err(reason) = propagate_pq(
                ctx,
                b,
                env,
                sc,
                polish_steps,
                0.001,
                cfg.use_envelope,
                true,
                cfg.use_tol,
            ) {
                return Some(ProofNode::Leaf { reason });
            }
        }
        if *nodes >= cfg.max_nodes || depth >= cfg.max_depth {
            return None;
        }

        let cands = generate_pq_candidates(ctx, b, all_marks);
        if cands.is_empty() {
            return None;
        }

        let probe_list: Vec<SplitCand> = if cfg.wide_branching {
            let mut list = Vec::with_capacity(64);
            let mut seen = [[false; 5]; 64];
            let mut sq_seen = [false; 64];
            for &(_, sp) in &cands {
                if !sq_seen[sp.sq] {
                    sq_seen[sp.sq] = true;
                    seen[sp.sq][sp.kind as usize] = true;
                    list.push(sp);
                }
            }
            for &(_, sp) in cands.iter().take(60) {
                if !seen[sp.sq][sp.kind as usize] {
                    seen[sp.sq][sp.kind as usize] = true;
                    list.push(sp);
                }
            }
            list
        } else if cfg.strong_branching {
            let mut list = Vec::with_capacity(28);
            let mut seen = [[false; 5]; 64];
            if let Some(pf) = parent_finalists {
                for &(sq, kind) in pf.iter().take(8) {
                    if let Some(&(_, sp)) = cands.iter().find(|&&(_, s)| s.sq == sq && s.kind == kind)
                    {
                        if !seen[sq][kind as usize] {
                            seen[sq][kind as usize] = true;
                            list.push(sp);
                        }
                    }
                }
            }
            let spread_cap = if depth == 0 { 20 } else { 5 };
            let mut added = 0usize;
            for &(_, sp) in &cands {
                if added >= spread_cap {
                    break;
                }
                if !seen[sp.sq][sp.kind as usize] {
                    seen[sp.sq][sp.kind as usize] = true;
                    list.push(sp);
                    added += 1;
                }
            }
            list
        } else {
            let n_probe = cands.len().min(cfg.lookahead_candidates);
            cands[..n_probe].iter().map(|&(_, sp)| sp).collect()
        };

        let base_pot = b.log_potential();
        let mut best_split = probe_list[0];
        let mut best_score = -1.0f64;
        let mut best_children: [Option<Result<PqBoard, LeafReason>>; 2] = [None, None];
        let mut instant_tree: Option<ProofNode> = None;

        let mut parent_envs: Vec<SourceEnv> = Vec::with_capacity(12);
        let mut env_slot = [u8::MAX; 64];

        struct Stage1Cand {
            score: f64,
            sp: SplitCand,
            children: [Option<Result<PqBoard, LeafReason>>; 2],
        }
        let mut stage1_cands: Vec<Stage1Cand> = Vec::with_capacity(probe_list.len());

        for &sp in &probe_list {
            let mut gain = [0.0f64; 2];
            let mut leaf_res: [Option<LeafReason>; 2] = [None, None];
            let mut ch_res: [Option<Result<PqBoard, LeafReason>>; 2] = [None, None];
            for side in 0..2usize {
                let is_left = side == 0;
                let mut child = b.clone();
                let res = if !child.apply_branch(sp.sq, sp.kind, sp.thresh, is_left, k, n_words) {
                    Err(LeafReason::EmptyDomain { sq: sp.sq })
                } else {
                    pull_neighbors_cached(
                        ctx,
                        &mut child,
                        sp.sq,
                        cfg.use_envelope,
                        cfg.use_tol,
                        sc,
                        &mut parent_envs,
                        &mut env_slot,
                    )
                    .and_then(|()| {
                        propagate_pq(
                            ctx,
                            &mut child,
                            env,
                            sc,
                            cfg.lookahead_steps,
                            0.015,
                            cfg.use_envelope,
                            false,
                            cfg.use_tol,
                        )
                    })
                };
                match res {
                    Err(reason) => {
                        leaf_res[side] = Some(reason.clone());
                        ch_res[side] = Some(Err(reason));
                        gain[side] = 30.0;
                    }
                    Ok(()) => {
                        let drop = (base_pot - child.log_potential()).max(0.01).min(20.0);
                        gain[side] = drop;
                        ch_res[side] = Some(Ok(child));
                        if !cfg.strong_branching && side == 0 && drop * 30.0 <= best_score {
                            gain[1] = 0.0;
                            break;
                        }
                    }
                }
            }
            if let [Some(r0), Some(r1)] = leaf_res {
                instant_tree = Some(ProofNode::Branch {
                    sq: sp.sq,
                    kind: sp.kind,
                    thresh: sp.thresh,
                    left: Box::new(ProofNode::Leaf { reason: r0 }),
                    right: Box::new(ProofNode::Leaf { reason: r1 }),
                });
                break;
            }
            let sc_val = gain[0] * gain[1];
            if cfg.strong_branching {
                stage1_cands.push(Stage1Cand {
                    score: sc_val,
                    sp,
                    children: ch_res,
                });
                if sc_val > best_score {
                    best_score = sc_val;
                    best_split = sp;
                }
            } else if sc_val > best_score {
                best_score = sc_val;
                best_split = sp;
                best_children = ch_res;
            }
        }

        // Stage-2 deeper lookahead on finalists when strong_branching is enabled,
        // continuing directly on Stage-1 child boards!
        let mut next_finalists: Vec<(usize, u8)> = Vec::new();
        if instant_tree.is_none() && cfg.strong_branching && !stage1_cands.is_empty() {
            stage1_cands.sort_by(|a, b| b.score.total_cmp(&a.score));
            if stage1_cands.len() == 1 {
                best_split = stage1_cands[0].sp;
                best_children = std::mem::replace(&mut stage1_cands[0].children, [None, None]);
            } else {
                let n_fin = if cfg.wide_branching {
                    stage1_cands.len().min(if depth <= 2 { 16 } else { 10 })
                } else {
                    stage1_cands.len().min(if depth == 0 { 6 } else { 3 })
                };
                let extra_steps = if cfg.wide_branching {
                    40
                } else {
                    20usize.saturating_sub(cfg.lookahead_steps).max(12)
                };
                let mut stage2_scores: Vec<(f64, SplitCand)> = Vec::with_capacity(n_fin);
                let mut s2_best = -1.0f64;
                for cand in stage1_cands[..n_fin].iter_mut() {
                    let sp = cand.sp;
                    let mut gain = [0.0f64; 2];
                    let mut leaf_res: [Option<LeafReason>; 2] = [None, None];
                    let mut ch_res = std::mem::replace(&mut cand.children, [None, None]);
                    for side in 0..2usize {
                        match ch_res[side].take() {
                            Some(Err(reason)) => {
                                leaf_res[side] = Some(reason.clone());
                                ch_res[side] = Some(Err(reason));
                                gain[side] = 30.0;
                            }
                            Some(Ok(mut child)) => {
                                match propagate_pq(
                                    ctx,
                                    &mut child,
                                    env,
                                    sc,
                                    extra_steps,
                                    0.01,
                                    cfg.use_envelope,
                                    true,
                                    cfg.use_tol,
                                ) {
                                    Err(reason) => {
                                        leaf_res[side] = Some(reason.clone());
                                        ch_res[side] = Some(Err(reason));
                                        gain[side] = 30.0;
                                    }
                                    Ok(()) => {
                                        let drop = (base_pot - child.log_potential())
                                            .max(0.01)
                                            .min(20.0);
                                        gain[side] = drop;
                                        ch_res[side] = Some(Ok(child));
                                        if side == 0 && drop * 30.0 <= s2_best {
                                            gain[1] = 0.0;
                                            break;
                                        }
                                    }
                                }
                            }
                            None => {}
                        }
                    }
                    if let [Some(r0), Some(r1)] = leaf_res {
                        instant_tree = Some(ProofNode::Branch {
                            sq: sp.sq,
                            kind: sp.kind,
                            thresh: sp.thresh,
                            left: Box::new(ProofNode::Leaf { reason: r0 }),
                            right: Box::new(ProofNode::Leaf { reason: r1 }),
                        });
                        break;
                    }
                    let sc_val = gain[0] * gain[1];
                    stage2_scores.push((sc_val, sp));
                    if sc_val > s2_best {
                        s2_best = sc_val;
                        best_split = sp;
                        best_children = ch_res;
                    }
                }
                stage2_scores.sort_by(|a, b| b.0.total_cmp(&a.0));
                for &(_, sp) in &stage2_scores {
                    next_finalists.push((sp.sq, sp.kind));
                }
                for cand in stage1_cands.iter().skip(n_fin).take(8) {
                    next_finalists.push((cand.sp.sq, cand.sp.kind));
                }
            }
        }

        if let Some(tree) = instant_tree {
            return Some(tree);
        }

        let pf_ref = if cfg.strong_branching {
            Some(next_finalists.as_slice())
        } else {
            None
        };

        let left_tree = match best_children[0].take() {
            Some(Err(reason)) => ProofNode::Leaf { reason },
            Some(Ok(mut lb)) => {
                rec(ctx, all_marks, &mut lb, env, sc, depth + 1, cfg, pf_ref, nodes)?
            }
            None => {
                let mut lb = b.clone();
                if !lb.apply_branch(best_split.sq, best_split.kind, best_split.thresh, true, k, n_words) {
                    ProofNode::Leaf {
                        reason: LeafReason::EmptyDomain { sq: best_split.sq },
                    }
                } else {
                    match pull_neighbors_cached(
                        ctx,
                        &mut lb,
                        best_split.sq,
                        cfg.use_envelope,
                        cfg.use_tol,
                        sc,
                        &mut parent_envs,
                        &mut env_slot,
                    ) {
                        Err(reason) => ProofNode::Leaf { reason },
                        Ok(()) => rec(ctx, all_marks, &mut lb, env, sc, depth + 1, cfg, pf_ref, nodes)?,
                    }
                }
            }
        };

        let right_tree = match best_children[1].take() {
            Some(Err(reason)) => ProofNode::Leaf { reason },
            Some(Ok(mut rb)) => {
                rec(ctx, all_marks, &mut rb, env, sc, depth + 1, cfg, pf_ref, nodes)?
            }
            None => {
                let mut rb = b.clone();
                if !rb.apply_branch(best_split.sq, best_split.kind, best_split.thresh, false, k, n_words) {
                    ProofNode::Leaf {
                        reason: LeafReason::EmptyDomain { sq: best_split.sq },
                    }
                } else {
                    match pull_neighbors_cached(
                        ctx,
                        &mut rb,
                        best_split.sq,
                        cfg.use_envelope,
                        cfg.use_tol,
                        sc,
                        &mut parent_envs,
                        &mut env_slot,
                    ) {
                        Err(reason) => ProofNode::Leaf { reason },
                        Ok(()) => rec(ctx, all_marks, &mut rb, env, sc, depth + 1, cfg, pf_ref, nodes)?,
                    }
                }
            }
        };

        Some(ProofNode::Branch {
            sq: best_split.sq,
            kind: best_split.kind,
            thresh: best_split.thresh,
            left: Box::new(left_tree),
            right: Box::new(right_tree),
        })
    }

    rec(ctx, all_marks, &mut b, &mut env, &mut sc, 0, cfg, None, &mut nodes)
}

/// Fast single-config PQ solver entry point (used by `solve_core` / tests / core shrinking).
pub fn solve_core_pq_budget(
    ctx: &CoreContext,
    all_marks: &[[i64; 2]],
    init_state: &DomainState,
    max_nodes: usize,
    max_depth: usize,
) -> Option<ProofNode> {
    let root = PqBoard::from_domain_state(init_state);
    let cfg = PqSolveConfig {
        max_nodes,
        max_depth,
        root_prop_steps: 450,
        node_prop_steps: 180,
        lookahead_candidates: 5,
        lookahead_steps: 6,
        use_envelope: true,
        use_tol: true,
        strong_branching: false,
        wide_branching: false,
    };
    solve_pq_from_board(ctx, all_marks, &root, cfg)
}

/// 4-stage zero-waste portfolio solver using Lemma-2 PQ strong branching:
/// - Stage 0: root propagation alone closes the core.
/// - Stage 1: fast PQ strong branching (5 cands x 6 steps, max_nodes=240, max_depth=22).
/// - Stage 2: two-stage strong branching (parent finalists + top 20 -> top 6 x 14 steps, max_nodes=800, max_depth=28).
/// - Stage 3: wide unbiased strong branching (every square + top 60 -> top 16 x 40 steps, max_nodes=1600, max_depth=32).
/// - Stage 4: exact zero-envelope raw-ray fallback (tol=0, no Lemma-2 slack).
pub fn solve_core_pq_portfolio(
    ctx: &CoreContext,
    all_marks: &[[i64; 2]],
    init_state: &DomainState,
    max_stage: usize,
) -> Option<(usize, ProofNode)> {
    let prof = pq_prof_on();
    let t_root = Instant::now();
    let mut root = PqBoard::from_domain_state(init_state);
    for (s, sq) in root.sq.iter().enumerate() {
        if sq.n_live == 0 {
            return Some((0, ProofNode::Leaf { reason: LeafReason::EmptyDomain { sq: s } }));
        }
    }

    let mut env = SourceEnv::new(ctx.geom);
    let mut sc = PqScratch::new(ctx.geom);
    if let Err(reason) = propagate_pq(ctx, &mut root, &mut env, &mut sc, 450, 0.02, true, true, true)
    {
        if prof {
            eprintln!("[pqprof] root-fast solved in {:.3}s", t_root.elapsed().as_secs_f64());
        }
        return Some((0, ProofNode::Leaf { reason }));
    }
    if let Err(reason) =
        propagate_pq(ctx, &mut root, &mut env, &mut sc, 450, 0.001, true, true, true)
    {
        if prof {
            eprintln!("[pqprof] root-polish solved in {:.3}s", t_root.elapsed().as_secs_f64());
        }
        return Some((0, ProofNode::Leaf { reason }));
    }
    if prof {
        let live_sum: u32 = root.sq.iter().map(|s| s.n_live).sum();
        eprintln!(
            "[pqprof] root done in {:.3}s (live_sum={live_sum}/{})",
            t_root.elapsed().as_secs_f64(),
            ctx.core_marks.len() * ctx.geom.k
        );
    }

    // Stage 1: fast PQ lookahead (5 cands x 6 steps).
    let ts1 = Instant::now();
    let cfg1 = PqSolveConfig {
        max_nodes: 240,
        max_depth: 22,
        root_prop_steps: 0, // root already propagated & polished!
        node_prop_steps: 180,
        lookahead_candidates: 5,
        lookahead_steps: 6,
        use_envelope: true,
        use_tol: true,
        strong_branching: false,
        wide_branching: false,
    };
    if let Some(tree) = solve_pq_from_board(ctx, all_marks, &root, cfg1) {
        if prof {
            eprintln!(
                "[pqprof] S1 fast-PQ SOLVED in {:.3}s (lv={}, d={})",
                ts1.elapsed().as_secs_f64(),
                tree.count_leaves(),
                tree.max_depth()
            );
        }
        return Some((1, tree));
    }
    if prof {
        eprintln!("[pqprof] S1 fast-PQ exhausted in {:.3}s", ts1.elapsed().as_secs_f64());
    }
    if max_stage <= 1 {
        return None;
    }

    // Stage 2: two-stage strong branching (parent finalists + top 20 -> top 6).
    let ts2 = Instant::now();
    let cfg2 = PqSolveConfig {
        max_nodes: 800,
        max_depth: 28,
        root_prop_steps: 0,
        node_prop_steps: 220,
        lookahead_candidates: 20,
        lookahead_steps: 6,
        use_envelope: true,
        use_tol: true,
        strong_branching: true,
        wide_branching: false,
    };
    if let Some(tree) = solve_pq_from_board(ctx, all_marks, &root, cfg2) {
        if prof {
            eprintln!(
                "[pqprof] S2 strong-PQ SOLVED in {:.3}s (lv={}, d={})",
                ts2.elapsed().as_secs_f64(),
                tree.count_leaves(),
                tree.max_depth()
            );
        }
        return Some((2, tree));
    }
    if prof {
        eprintln!("[pqprof] S2 strong-PQ exhausted in {:.3}s", ts2.elapsed().as_secs_f64());
    }
    if max_stage <= 2 {
        return None;
    }

    // Stage 3: wide unbiased strong branching across all squares.
    let ts3 = Instant::now();
    let cfg3 = PqSolveConfig {
        max_nodes: 1600,
        max_depth: 32,
        root_prop_steps: 0,
        node_prop_steps: 260,
        lookahead_candidates: 60,
        lookahead_steps: 8,
        use_envelope: true,
        use_tol: true,
        strong_branching: true,
        wide_branching: true,
    };
    if let Some(tree) = solve_pq_from_board(ctx, all_marks, &root, cfg3) {
        if prof {
            eprintln!(
                "[pqprof] S3 wide-PQ SOLVED in {:.3}s (lv={}, d={})",
                ts3.elapsed().as_secs_f64(),
                tree.count_leaves(),
                tree.max_depth()
            );
        }
        return Some((3, tree));
    }
    if prof {
        eprintln!("[pqprof] S3 wide-PQ exhausted in {:.3}s", ts3.elapsed().as_secs_f64());
    }
    if max_stage <= 3 {
        return None;
    }

    // Stage 4: exact zero-envelope, zero-tol fallback!
    let ts4 = Instant::now();
    let mut exact_root = root;
    for s in 0..ctx.core_marks.len() {
        exact_root.news[s] = 1.0;
    }
    let cfg4 = PqSolveConfig {
        max_nodes: 600,
        max_depth: 26,
        root_prop_steps: 450,
        node_prop_steps: 180,
        lookahead_candidates: 20,
        lookahead_steps: 6,
        use_envelope: false,
        use_tol: false,
        strong_branching: true,
        wide_branching: false,
    };
    if let Some(tree) = solve_pq_from_board(ctx, all_marks, &exact_root, cfg4) {
        if prof {
            eprintln!(
                "[pqprof] S4 exact-PQ SOLVED in {:.3}s (lv={}, d={})",
                ts4.elapsed().as_secs_f64(),
                tree.count_leaves(),
                tree.max_depth()
            );
        }
        return Some((4, tree));
    }
    if prof {
        eprintln!("[pqprof] S4 exact-PQ exhausted in {:.3}s", ts4.elapsed().as_secs_f64());
    }
    None
}
