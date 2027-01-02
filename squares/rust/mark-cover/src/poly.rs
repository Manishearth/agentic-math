/// Maximum number of vertices in a `Poly`.
pub const MAX_VERTS: usize = 8;

/// Exact integer convex lattice polygon with at most 8 vertices in CCW order.
/// Coordinates are stored relative to a mark center (well within ±50_000_000, safe in i32).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Poly {
    pub len: u8,
    pub verts: [[i32; 2]; MAX_VERTS],
}

impl Poly {
    pub const EMPTY: Self = Self {
        len: 0,
        verts: [[0, 0]; 8],
    };

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn vertices(&self) -> &[[i32; 2]] {
        &self.verts[..self.len as usize]
    }

    /// Construct an axis-aligned rectangle [x0, x1] x [y0, y1] (empty if x0 > x1 or y0 > y1).
    #[inline]
    pub fn from_box(x0: i32, x1: i32, y0: i32, y1: i32) -> Self {
        if x0 > x1 || y0 > y1 {
            return Self::EMPTY;
        }
        let mut out = Self::EMPTY;
        if x0 == x1 && y0 == y1 {
            out.len = 1;
            out.verts[0] = [x0, y0];
        } else if x0 == x1 {
            out.len = 2;
            out.verts[0] = [x0, y0];
            out.verts[1] = [x0, y1];
        } else if y0 == y1 {
            out.len = 2;
            out.verts[0] = [x0, y0];
            out.verts[1] = [x1, y0];
        } else {
            out.len = 4;
            out.verts[0] = [x0, y0];
            out.verts[1] = [x1, y0];
            out.verts[2] = [x1, y1];
            out.verts[3] = [x0, y1];
        }
        out
    }

    /// Exact bounding box (xmin, xmax, ymin, ymax). Caller ensures non-empty.
    #[inline]
    pub fn bbox(&self) -> (i32, i32, i32, i32) {
        debug_assert!(self.len > 0);
        let mut xmin = self.verts[0][0];
        let mut xmax = xmin;
        let mut ymin = self.verts[0][1];
        let mut ymax = ymin;
        for i in 1..self.len as usize {
            let [x, y] = self.verts[i];
            if x < xmin {
                xmin = x;
            }
            if x > xmax {
                xmax = x;
            }
            if y < ymin {
                ymin = y;
            }
            if y > ymax {
                ymax = y;
            }
        }
        (xmin, xmax, ymin, ymax)
    }

    /// Exact twice-area via shoelace formula (>= 0 for CCW convex polygon).
    #[inline]
    pub fn twice_area(&self) -> i128 {
        let n = self.len as usize;
        if n < 3 {
            return 0;
        }
        // Shift by verts[0] so all intermediate products fit safely in i64 (< 2e16 << i64::MAX).
        let x0 = self.verts[0][0] as i64;
        let y0 = self.verts[0][1] as i64;
        let mut acc = 0i64;
        for i in 1..(n - 1) {
            let ax = self.verts[i][0] as i64 - x0;
            let ay = self.verts[i][1] as i64 - y0;
            let bx = self.verts[i + 1][0] as i64 - x0;
            let by = self.verts[i + 1][1] as i64 - y0;
            acc += ax * by - ay * bx;
        }
        (acc as i128).abs()
    }

    #[inline]
    pub fn bbox_perim(&self) -> i64 {
        if self.len == 0 {
            return 0;
        }
        let (x0, x1, y0, y1) = self.bbox();
        (x1 as i64 - x0 as i64) + (y1 as i64 - y0 as i64)
    }

    /// Minimum and maximum of `v_x * rx + v_y * ry` over all vertices of `self`.
    #[inline]
    pub fn proj_range(&self, rx: i64, ry: i64) -> (i128, i128) {
        debug_assert!(self.len > 0);
        let rx = rx as i128;
        let ry = ry as i128;
        let v0 = (self.verts[0][0] as i128) * rx + (self.verts[0][1] as i128) * ry;
        let mut lo = v0;
        let mut hi = v0;
        for i in 1..self.len as usize {
            let v = (self.verts[i][0] as i128) * rx + (self.verts[i][1] as i128) * ry;
            if v < lo {
                lo = v;
            }
            if v > hi {
                hi = v;
            }
        }
        (lo, hi)
    }

    #[inline]
    pub fn min_proj(&self, rx: i64, ry: i64) -> i128 {
        self.proj_range(rx, ry).0
    }

    /// Fast exact i64 minimum of `v_x * rx + v_y * ry` over vertices (safe for |rx|,|ry| <= 1e9).
    #[inline]
    pub fn min_proj_i64(&self, rx: i64, ry: i64) -> i64 {
        debug_assert!(self.len > 0);
        let mut lo = (self.verts[0][0] as i64) * rx + (self.verts[0][1] as i64) * ry;
        for i in 1..self.len as usize {
            let v = (self.verts[i][0] as i64) * rx + (self.verts[i][1] as i64) * ry;
            if v < lo {
                lo = v;
            }
        }
        lo
    }

    /// Fast exact i64 (min, max) of `v_x * rx + v_y * ry` over vertices (safe for |rx|,|ry| <= 1e9).
    #[inline]
    pub fn min_max_proj_i64(&self, rx: i64, ry: i64) -> (i64, i64) {
        debug_assert!(self.len > 0);
        let v0 = (self.verts[0][0] as i64) * rx + (self.verts[0][1] as i64) * ry;
        let mut lo = v0;
        let mut hi = v0;
        for i in 1..self.len as usize {
            let v = (self.verts[i][0] as i64) * rx + (self.verts[i][1] as i64) * ry;
            if v < lo {
                lo = v;
            }
            if v > hi {
                hi = v;
            }
        }
        (lo, hi)
    }

    /// Build exact clipped polygon from a known proper non-empty `covered_mask` and
    /// precomputed maximum rational crossing fractions on each transition edge.
    pub fn finish_from_transitions(
        &self,
        covered_mask: u8,
        trans_edges: &[(usize, usize)],
        best_num: &[i64],
        best_den: &[i64],
    ) -> Self {
        let n = self.len as usize;
        let mut pts = [[0i32; 2]; 40];
        let mut plen = 0usize;
        for i in 0..n {
            if (covered_mask & (1u8 << i)) != 0 {
                pts[plen] = self.verts[i];
                plen += 1;
            }
        }
        for (ti, &(vi, vj)) in trans_edges.iter().enumerate() {
            if best_den[ti] > 0 {
                emit_frac_cell_arr(
                    self.verts[vi],
                    self.verts[vj],
                    best_num[ti] as i128,
                    best_den[ti] as i128,
                    &mut pts,
                    &mut plen,
                );
            }
        }
        let cand = Self::from_points_small(&pts[..plen]);
        if cand.is_empty() || is_strictly_tighter(&cand, self) {
            cand
        } else {
            *self
        }
    }

    #[inline]
    pub fn max_proj(&self, rx: i64, ry: i64) -> i128 {
        self.proj_range(rx, ry).1
    }

    /// Build exact CCW convex hull of `pts` and soundly reduce to <= 8 vertices.
    pub fn from_points(pts: &[[i32; 2]]) -> Self {
        if pts.len() <= 40 {
            return Self::from_points_small(pts);
        }
        let hull = convex_hull(pts);
        if hull.is_empty() {
            return Self::EMPTY;
        }
        let reduced = if hull.len() <= 8 {
            hull
        } else {
            reduce_hull_to_8(hull)
        };
        let mut out = Self::EMPTY;
        out.len = reduced.len() as u8;
        for (i, &p) in reduced.iter().enumerate() {
            out.verts[i] = p;
        }
        out
    }

    /// Zero-allocation stack-based convex hull for <= 40 points.
    pub fn from_points_small(pts: &[[i32; 2]]) -> Self {
        let mut n = pts.len();
        if n == 0 {
            return Self::EMPTY;
        }
        let mut buf = [[0i32; 2]; 40];
        buf[..n].copy_from_slice(pts);
        if n <= 20 {
            // Fast insertion sort for tiny point clouds
            for i in 1..n {
                let key = buf[i];
                let mut j = i;
                while j > 0 && buf[j - 1] > key {
                    buf[j] = buf[j - 1];
                    j -= 1;
                }
                buf[j] = key;
            }
        } else {
            buf[..n].sort_unstable();
        }
        // Deduplicate in-place
        let mut u = 1usize;
        for i in 1..n {
            if buf[i] != buf[u - 1] {
                buf[u] = buf[i];
                u += 1;
            }
        }
        n = u;
        if n <= 2 {
            let mut out = Self::EMPTY;
            out.len = n as u8;
            for i in 0..n {
                out.verts[i] = buf[i];
            }
            return out;
        }

        let mut hull = [[0i32; 2]; 44];
        let mut hlen = 0usize;
        // Lower hull
        for i in 0..n {
            let pt = buf[i];
            while hlen >= 2 && cross(hull[hlen - 2], hull[hlen - 1], pt) <= 0 {
                hlen -= 1;
            }
            hull[hlen] = pt;
            hlen += 1;
        }
        // Upper hull
        let lower_len = hlen;
        for i in (0..n - 1).rev() {
            let pt = buf[i];
            while hlen > lower_len && cross(hull[hlen - 2], hull[hlen - 1], pt) <= 0 {
                hlen -= 1;
            }
            hull[hlen] = pt;
            hlen += 1;
        }
        hlen -= 1; // drop duplicate start point

        if hlen <= 8 {
            let mut out = Self::EMPTY;
            out.len = hlen as u8;
            out.verts[..hlen].copy_from_slice(&hull[..hlen]);
            return out;
        }
        reduce_hull_small(&mut hull, hlen)
    }

    /// Soundly clip `self` against the half-plane `x * a + y * b >= c`.
    /// Returns a convex integer polygon containing `self ∩ {x*a + y*b >= c}`.
    /// If `force_update` is false, keeps `self` if the clipped polygon did not strictly shrink.
    pub fn clip_halfplane(&self, a: i64, b: i64, c: i128, force_update: bool) -> Self {
        let n = self.len as usize;
        if n == 0 {
            return Self::EMPTY;
        }
        let a128 = a as i128;
        let b128 = b as i128;
        let mut vals = [0i128; 8];
        let mut all_in = true;
        let mut any_in = false;
        for i in 0..n {
            let v = (self.verts[i][0] as i128) * a128 + (self.verts[i][1] as i128) * b128 - c;
            vals[i] = v;
            if v >= 0 {
                any_in = true;
            } else {
                all_in = false;
            }
        }
        if all_in {
            return *self;
        }
        if !any_in {
            return Self::EMPTY;
        }

        let mut pts = [[0i32; 2]; 40];
        let mut plen = 0usize;
        for i in 0..n {
            if vals[i] >= 0 {
                pts[plen] = self.verts[i];
                plen += 1;
            }
            if n >= 2 {
                let j = (i + 1) % n;
                if (vals[i] >= 0) != (vals[j] >= 0) {
                    emit_crossing_cell_arr(
                        self.verts[i],
                        vals[i],
                        self.verts[j],
                        vals[j],
                        &mut pts,
                        &mut plen,
                    );
                }
            }
        }

        let cand = Self::from_points_small(&pts[..plen]);
        if cand.is_empty() || force_update {
            return cand;
        }
        if is_strictly_tighter(&cand, self) {
            cand
        } else {
            *self
        }
    }

    /// Soundly clip `self` against the UNION of half-planes `{(a_k, b_k, c_k)}`:
    /// returns a convex integer polygon containing `⋃_k (self ∩ {x*a_k + y*b_k >= c_k})`.
    pub fn clip_union(&self, halfplanes: &[(i64, i64, i128)]) -> Self {
        let mut uc = UnionClipper::new(*self);
        for &(a, b, c) in halfplanes {
            if uc.add_halfplane(a, b, c) {
                return *self;
            }
        }
        uc.finish()
    }

    /// Soundly take the convex hull of a non-empty slice of polygons (reduced to <= 8 vertices).
    pub fn convex_union(polys: &[Self]) -> Self {
        let total: usize = polys.iter().map(|p| p.len as usize).sum();
        if total == 0 {
            return Self::EMPTY;
        }
        if total <= 40 {
            let mut pts = [[0i32; 2]; 40];
            let mut plen = 0usize;
            for p in polys {
                let l = p.len as usize;
                pts[plen..plen + l].copy_from_slice(&p.verts[..l]);
                plen += l;
            }
            return Self::from_points_small(&pts[..plen]);
        }
        let mut pts = Vec::with_capacity(total);
        for p in polys {
            for &v in p.vertices() {
                pts.push(v);
            }
        }
        Self::from_points(&pts)
    }

    /// Exact point-in-convex-polygon test for real rational point (px/den, py/den) with den > 0.
    /// Used in soundness tests.
    pub fn contains_rational(&self, px: i128, py: i128, den: i128) -> bool {
        debug_assert!(den > 0);
        let n = self.len as usize;
        if n == 0 {
            return false;
        }
        if n == 1 {
            return (self.verts[0][0] as i128) * den == px
                && (self.verts[0][1] as i128) * den == py;
        }
        if n == 2 {
            let a = self.verts[0];
            let b = self.verts[1];
            let abx = (b[0] - a[0]) as i128;
            let aby = (b[1] - a[1]) as i128;
            let apx = px - (a[0] as i128) * den;
            let apy = py - (a[1] as i128) * den;
            if abx * apy - aby * apx != 0 {
                return false;
            }
            let minx = (a[0].min(b[0]) as i128) * den;
            let maxx = (a[0].max(b[0]) as i128) * den;
            let miny = (a[1].min(b[1]) as i128) * den;
            let maxy = (a[1].max(b[1]) as i128) * den;
            return px >= minx && px <= maxx && py >= miny && py <= maxy;
        }
        for i in 0..n {
            let a = self.verts[i];
            let b = self.verts[(i + 1) % n];
            let ex = (b[0] - a[0]) as i128;
            let ey = (b[1] - a[1]) as i128;
            let apx = px - (a[0] as i128) * den;
            let apy = py - (a[1] as i128) * den;
            if ex * apy - ey * apx < 0 {
                return false;
            }
        }
        true
    }
}

/// Zero-allocation exact edge-extremum tracker for clipping a convex polygon `poly`
/// against an arbitrarily large union of half-planes `⋃_k (poly ∩ {x*a_k + y*b_k >= c_k})`.
///
/// On each edge (V_i, V_j), only the single farthest crossing fraction from a covered endpoint
/// toward an uncovered endpoint can contribute to the convex hull of the union.
pub struct UnionClipper {
    poly: Poly,
    xmin: i64,
    xmax: i64,
    ymin: i64,
    ymax: i64,
    all_mask: u8,
    covered_mask: u8,
    fwd_num: [i64; 8],
    fwd_den: [i64; 8],
    bwd_num: [i64; 8],
    bwd_den: [i64; 8],
}

impl UnionClipper {
    #[inline]
    pub fn new(poly: Poly) -> Self {
        let (xmin, xmax, ymin, ymax) = if poly.len == 0 {
            (0, 0, 0, 0)
        } else {
            let (x0, x1, y0, y1) = poly.bbox();
            (x0 as i64, x1 as i64, y0 as i64, y1 as i64)
        };
        let all_mask = ((1u16 << poly.len) - 1) as u8;
        Self {
            poly,
            xmin,
            xmax,
            ymin,
            ymax,
            all_mask,
            covered_mask: 0,
            fwd_num: [0; 8],
            fwd_den: [0; 8],
            bwd_num: [0; 8],
            bwd_den: [0; 8],
        }
    }

    /// Feed one half-plane `x*a + y*b >= c`. Returns `true` if ALL vertices of `poly` are now
    /// covered (so the caller can early-exit immediately — the result is `poly` unchanged).
    #[inline]
    pub fn add_halfplane(&mut self, a: i64, b: i64, c: i128) -> bool {
        let n = self.poly.len as usize;
        if n == 0 {
            return true;
        }
        let mut vals = [0i64; 8];
        let mut hp_mask: u8 = 0;
        // Fast i64 path (valid whenever |a|, |b| <= 1e9 and |c| <= 2e18 — covers 100% of rays).
        if a.abs() <= 1_000_000_000 && b.abs() <= 1_000_000_000 && c.abs() <= 2_000_000_000_000_000_000 {
            let c64 = c as i64;
            let max_v = (if a >= 0 { self.xmax } else { self.xmin }) * a
                + (if b >= 0 { self.ymax } else { self.ymin }) * b;
            if max_v < c64 {
                return false;
            }
            let min_v = (if a >= 0 { self.xmin } else { self.xmax }) * a
                + (if b >= 0 { self.ymin } else { self.ymax }) * b;
            if min_v >= c64 {
                self.covered_mask = self.all_mask;
                return true;
            }
            for i in 0..n {
                let v = (self.poly.verts[i][0] as i64) * a
                    + (self.poly.verts[i][1] as i64) * b
                    - c64;
                vals[i] = v;
                if v >= 0 {
                    hp_mask |= 1u8 << i;
                }
            }
        } else {
            let a128 = a as i128;
            let b128 = b as i128;
            let mut vals128 = [0i128; 8];
            for i in 0..n {
                let v = (self.poly.verts[i][0] as i128) * a128
                    + (self.poly.verts[i][1] as i128) * b128
                    - c;
                vals128[i] = v;
                if v >= 0 {
                    hp_mask |= 1u8 << i;
                }
            }
            if hp_mask == 0 {
                return false;
            }
            self.covered_mask |= hp_mask;
            if self.covered_mask == self.all_mask {
                return true;
            }
            // Scale down to fit i64 if extreme c occurred (never happens in normal ticks)
            let max_abs = vals128[..n].iter().map(|v| v.abs()).max().unwrap_or(1);
            let shift = if max_abs > (1i128 << 60) {
                (128 - max_abs.leading_zeros()).saturating_sub(60)
            } else {
                0
            };
            for i in 0..n {
                vals[i] = (vals128[i] >> shift) as i64;
            }
        }
        if hp_mask == 0 {
            return false;
        }
        self.covered_mask |= hp_mask;
        if self.covered_mask == self.all_mask {
            return true;
        }
        if n >= 2 {
            let cov = self.covered_mask;
            for i in 0..n {
                let j = (i + 1) % n;
                if ((cov & (1u8 << i)) != 0) && ((cov & (1u8 << j)) != 0) {
                    continue;
                }
                let vi = vals[i];
                let vj = vals[j];
                if vi > 0 && vj < 0 {
                    let num = vi;
                    let den = vi - vj;
                    if self.fwd_den[i] == 0
                        || (num as i128) * (self.fwd_den[i] as i128)
                            > (self.fwd_num[i] as i128) * (den as i128)
                    {
                        self.fwd_num[i] = num;
                        self.fwd_den[i] = den;
                    }
                } else if vj > 0 && vi < 0 {
                    let num = vj;
                    let den = vj - vi;
                    if self.bwd_den[i] == 0
                        || (num as i128) * (self.bwd_den[i] as i128)
                            > (self.bwd_num[i] as i128) * (den as i128)
                    {
                        self.bwd_num[i] = num;
                        self.bwd_den[i] = den;
                    }
                }
            }
        }
        false
    }

    #[inline]
    pub fn is_fully_covered(&self) -> bool {
        self.covered_mask == self.all_mask
    }

    /// Finalize the union-clipped convex polygon (soundly containing every `poly ∩ H_k`).
    pub fn finish(&self) -> Poly {
        let n = self.poly.len as usize;
        if n == 0 || self.covered_mask == 0 {
            return Poly::EMPTY;
        }
        if self.covered_mask == self.all_mask {
            return self.poly;
        }
        let mut pts = [[0i32; 2]; 40];
        let mut plen = 0usize;
        for i in 0..n {
            if (self.covered_mask & (1u8 << i)) != 0 {
                pts[plen] = self.poly.verts[i];
                plen += 1;
            }
        }
        if n >= 2 {
            for i in 0..n {
                let j = (i + 1) % n;
                let ci = (self.covered_mask & (1u8 << i)) != 0;
                let cj = (self.covered_mask & (1u8 << j)) != 0;
                if ci && !cj && self.fwd_den[i] > 0 {
                    emit_frac_cell_arr(
                        self.poly.verts[i],
                        self.poly.verts[j],
                        self.fwd_num[i] as i128,
                        self.fwd_den[i] as i128,
                        &mut pts,
                        &mut plen,
                    );
                } else if cj && !ci && self.bwd_den[i] > 0 {
                    emit_frac_cell_arr(
                        self.poly.verts[j],
                        self.poly.verts[i],
                        self.bwd_num[i] as i128,
                        self.bwd_den[i] as i128,
                        &mut pts,
                        &mut plen,
                    );
                }
            }
        }
        let cand = Poly::from_points_small(&pts[..plen]);
        if cand.is_empty() || is_strictly_tighter(&cand, &self.poly) {
            cand
        } else {
            self.poly
        }
    }
}

#[inline]
fn emit_frac_cell_arr(
    a: [i32; 2],
    b: [i32; 2],
    num: i128,
    den: i128,
    out: &mut [[i32; 2]; 40],
    len: &mut usize,
) {
    debug_assert!(num > 0 && den > 0);
    let dx = (b[0] as i64) - (a[0] as i64);
    let dy = (b[1] as i64) - (a[1] as i64);
    let u_num = num as u128;
    let u_den = den as u128;

    let (fx, rx_zero) = if dx == 0 {
        (a[0], true)
    } else {
        let prod = u_num.wrapping_mul(dx.unsigned_abs() as u128);
        let q = (prod / u_den) as i32;
        let r = prod % u_den;
        if dx > 0 {
            (a[0] + q, r == 0)
        } else if r == 0 {
            (a[0] - q, true)
        } else {
            (a[0] - q - 1, false)
        }
    };
    let (fy, ry_zero) = if dy == 0 {
        (a[1], true)
    } else {
        let prod = u_num.wrapping_mul(dy.unsigned_abs() as u128);
        let q = (prod / u_den) as i32;
        let r = prod % u_den;
        if dy > 0 {
            (a[1] + q, r == 0)
        } else if r == 0 {
            (a[1] - q, true)
        } else {
            (a[1] - q - 1, false)
        }
    };

    match (rx_zero, ry_zero) {
        (true, true) => {
            out[*len] = [fx, fy];
            *len += 1;
        }
        (true, false) => {
            if dx == 0 {
                out[*len] = [fx, if dy > 0 { fy + 1 } else { fy }];
                *len += 1;
            } else {
                out[*len] = [fx, fy];
                out[*len + 1] = [fx, fy + 1];
                *len += 2;
            }
        }
        (false, true) => {
            if dy == 0 {
                out[*len] = [if dx > 0 { fx + 1 } else { fx }, fy];
                *len += 1;
            } else {
                out[*len] = [fx, fy];
                out[*len + 1] = [fx + 1, fy];
                *len += 2;
            }
        }
        (false, false) => {
            // Since `a` is already in `out`, X = a + (num/den)*(b-a) lies strictly inside
            // either triangle (a, c1, far) or (a, c2, far) of the 1x1 cell [fx,fx+1]x[fy,fy+1].
            let far_x = fx + if dx > 0 { 1 } else { 0 };
            let far_y = fy + if dy > 0 { 1 } else { 0 };
            let near_x = fx + if dx > 0 { 0 } else { 1 };
            let near_y = fy + if dy > 0 { 0 } else { 1 };
            let c1 = [near_x, far_y];
            let c2 = [far_x, near_y];
            let vfx = (far_x as i64) - (a[0] as i64);
            let vfy = (far_y as i64) - (a[1] as i64);
            let s_x = vfx * dy - vfy * dx;
            let s_c1 = vfx * ((c1[1] as i64) - (a[1] as i64)) - vfy * ((c1[0] as i64) - (a[0] as i64));
            out[*len] = [far_x, far_y];
            out[*len + 1] = if (s_x >= 0 && s_c1 >= 0) || (s_x <= 0 && s_c1 <= 0) {
                c1
            } else {
                c2
            };
            *len += 2;
        }
    }
}

#[inline]
pub fn is_strictly_tighter(cand: &Poly, old: &Poly) -> bool {
    let a_new = cand.twice_area();
    let a_old = old.twice_area();
    if a_new != a_old {
        return a_new < a_old;
    }
    cand.bbox_perim() < old.bbox_perim()
}

#[inline]
fn emit_crossing_cell_arr(
    p1: [i32; 2],
    v1: i128,
    p2: [i32; 2],
    v2: i128,
    out: &mut [[i32; 2]; 40],
    len: &mut usize,
) {
    let (a, va, b, vb) = if v1 >= 0 {
        (p1, v1, p2, v2)
    } else {
        (p2, v2, p1, v1)
    };
    if va == 0 {
        return;
    }
    emit_frac_cell_arr(a, b, va, va - vb, out, len);
}

/// Stack-based Andrew's monotone chain convex hull for <= 44 points.
fn convex_hull_stack(pts: &mut [[i32; 2]; 44], mut n: usize, out: &mut [[i32; 2]; 44]) -> usize {
    if n == 0 {
        return 0;
    }
    for i in 1..n {
        let key = pts[i];
        let mut j = i;
        while j > 0 && pts[j - 1] > key {
            pts[j] = pts[j - 1];
            j -= 1;
        }
        pts[j] = key;
    }
    let mut u = 1usize;
    for i in 1..n {
        if pts[i] != pts[u - 1] {
            pts[u] = pts[i];
            u += 1;
        }
    }
    n = u;
    if n <= 2 {
        out[..n].copy_from_slice(&pts[..n]);
        return n;
    }
    let mut hlen = 0usize;
    for i in 0..n {
        let pt = pts[i];
        while hlen >= 2 && cross(out[hlen - 2], out[hlen - 1], pt) <= 0 {
            hlen -= 1;
        }
        out[hlen] = pt;
        hlen += 1;
    }
    let lower_len = hlen;
    for i in (0..n - 1).rev() {
        let pt = pts[i];
        while hlen > lower_len && cross(out[hlen - 2], out[hlen - 1], pt) <= 0 {
            hlen -= 1;
        }
        out[hlen] = pt;
        hlen += 1;
    }
    hlen - 1
}

/// Zero-allocation stack-based hull reduction from `hlen` (<= 44) vertices down to <= 8 vertices,
/// soundly containing the input CCW convex hull.
fn reduce_hull_small(hull: &mut [[i32; 2]; 44], mut m: usize) -> Poly {
    const COORD_LIMIT: i64 = 500_000_000;
    let mut tmp = [[0i32; 2]; 44];
    let mut next_hull = [[0i32; 2]; 44];

    while m > 8 {
        let mut best_idx: Option<usize> = None;
        let mut best_apex: [i32; 2] = [0, 0];
        let mut best_area: i64 = i64::MAX;

        for i in 0..m {
            let v0 = hull[(i + m - 1) % m];
            let v1 = hull[i];
            let v2 = hull[(i + 1) % m];
            let v3 = hull[(i + 2) % m];

            let d1x = (v1[0] as i64) - (v0[0] as i64);
            let d1y = (v1[1] as i64) - (v0[1] as i64);
            let d2x = (v3[0] as i64) - (v2[0] as i64);
            let d2y = (v3[1] as i64) - (v2[1] as i64);

            let det = d1x * d2y - d1y * d2x;
            if det <= 0 {
                continue;
            }
            let e12x = (v2[0] as i64) - (v1[0] as i64);
            let e12y = (v2[1] as i64) - (v1[1] as i64);
            let nt = e12x * d2y - e12y * d2x;
            if nt <= 0 {
                continue;
            }

            let det128 = det as i128;
            let nt128 = nt as i128;
            let wx_num = (v1[0] as i128).wrapping_mul(det128) + nt128.wrapping_mul(d1x as i128);
            let wy_num = (v1[1] as i128).wrapping_mul(det128) + nt128.wrapping_mul(d1y as i128);
            let mut chosen: Option<[i32; 2]> = None;

            let fx128 = wx_num.div_euclid(det128);
            let fy128 = wy_num.div_euclid(det128);
            if fx128.abs() <= COORD_LIMIT as i128 && fy128.abs() <= COORD_LIMIT as i128 {
                let fx = fx128 as i64;
                let fy = fy128 as i64;
                let mut best_corner_area = i64::MAX;
                for ox in 0..=1i64 {
                    for oy in 0..=1i64 {
                        let cx = fx + ox;
                        let cy = fy + oy;
                        let c1 = d1x * (cy - v0[1] as i64) - d1y * (cx - v0[0] as i64);
                        let c2 = d2x * (cy - v2[1] as i64) - d2y * (cx - v2[0] as i64);
                        if c1 <= 0 && c2 <= 0 {
                            let area = ((v1[0] as i64 - cx) * (v2[1] as i64 - cy)
                                - (v1[1] as i64 - cy) * (v2[0] as i64 - cx))
                                .abs();
                            if area < best_corner_area {
                                best_corner_area = area;
                                chosen = Some([cx as i32, cy as i32]);
                            }
                        }
                    }
                }
            }

            if chosen.is_none() {
                let l1 = (d1x.abs() + d1y.abs()) as i128;
                let l2 = (d2x.abs() + d2y.abs()) as i128;
                let sx_num = wx_num + l2.wrapping_mul(d1x as i128) - l1.wrapping_mul(d2x as i128);
                let sy_num = wy_num + l2.wrapping_mul(d1y as i128) - l1.wrapping_mul(d2y as i128);
                let cx128 = sx_num.div_euclid(det128);
                let cy128 = sy_num.div_euclid(det128);
                if cx128.abs() <= COORD_LIMIT as i128 && cy128.abs() <= COORD_LIMIT as i128 {
                    let cx = cx128 as i64;
                    let cy = cy128 as i64;
                    let c1 = d1x * (cy - v0[1] as i64) - d1y * (cx - v0[0] as i64);
                    let c2 = d2x * (cy - v2[1] as i64) - d2y * (cx - v2[0] as i64);
                    if c1 <= 0 && c2 <= 0 {
                        chosen = Some([cx as i32, cy as i32]);
                    }
                }
            }

            if let Some(apex) = chosen {
                let area = ((v1[0] as i64 - apex[0] as i64) * (v2[1] as i64 - apex[1] as i64)
                    - (v1[1] as i64 - apex[1] as i64) * (v2[0] as i64 - apex[0] as i64))
                    .abs();
                if area < best_area {
                    best_area = area;
                    best_idx = Some(i);
                    best_apex = apex;
                }
            }
        }

        if let Some(i) = best_idx {
            let j = (i + 1) % m;
            // Fast in-place O(m) splice without re-sorting when replacing [i, j] by best_apex
            // preserves strict CCW convexity (true in >99% of cases)!
            let prev = (i + m - 1) % m;
            let next = (j + 1) % m;
            let prev2 = (prev + m - 1) % m;
            let next2 = (next + 1) % m;
            if m >= 5
                && cross(hull[prev2], hull[prev], best_apex) > 0
                && cross(hull[prev], best_apex, hull[next]) > 0
                && cross(best_apex, hull[next], hull[next2]) > 0
            {
                if j == 0 {
                    // Wrap-around: i == m-1, j == 0. Put best_apex at slot 0 and drop slot m-1.
                    hull[0] = best_apex;
                } else {
                    hull[i] = best_apex;
                    // Shift hull[j+1..m] left by 1
                    for k in j..(m - 1) {
                        hull[k] = hull[k + 1];
                    }
                }
                m -= 1;
                continue;
            }
            let mut nlen = 0usize;
            for k in 0..m {
                if k != i && k != j {
                    tmp[nlen] = hull[k];
                    nlen += 1;
                }
            }
            tmp[nlen] = best_apex;
            nlen += 1;
            let nh = convex_hull_stack(&mut tmp, nlen, &mut next_hull);
            if nh < m {
                hull[..nh].copy_from_slice(&next_hull[..nh]);
                m = nh;
                continue;
            }
        }

        // Ultimate 100% sound fallback: axis-aligned bounding box (<= 4 vertices).
        let mut xmin = hull[0][0];
        let mut xmax = xmin;
        let mut ymin = hull[0][1];
        let mut ymax = ymin;
        for &[x, y] in &hull[1..m] {
            xmin = xmin.min(x);
            xmax = xmax.max(x);
            ymin = ymin.min(y);
            ymax = ymax.max(y);
        }
        return Poly::from_box(xmin, xmax, ymin, ymax);
    }

    let mut out = Poly::EMPTY;
    out.len = m as u8;
    out.verts[..m].copy_from_slice(&hull[..m]);
    out
}

#[inline]
fn cross(o: [i32; 2], a: [i32; 2], b: [i32; 2]) -> i64 {
    let ax = (a[0] as i64) - (o[0] as i64);
    let ay = (a[1] as i64) - (o[1] as i64);
    let bx = (b[0] as i64) - (o[0] as i64);
    let by = (b[1] as i64) - (o[1] as i64);
    ax * by - ay * bx
}

/// Andrew's monotone chain exact integer CCW convex hull (strictly convex, no collinear vertices).
pub fn convex_hull(pts: &[[i32; 2]]) -> Vec<[i32; 2]> {
    if pts.is_empty() {
        return Vec::new();
    }
    let mut p = pts.to_vec();
    p.sort_unstable();
    p.dedup();
    if p.len() <= 2 {
        return p;
    }

    let mut lower: Vec<[i32; 2]> = Vec::with_capacity(p.len());
    for &pt in &p {
        while lower.len() >= 2 && cross(lower[lower.len() - 2], lower[lower.len() - 1], pt) <= 0 {
            lower.pop();
        }
        lower.push(pt);
    }

    let mut upper: Vec<[i32; 2]> = Vec::with_capacity(p.len());
    for &pt in p.iter().rev() {
        while upper.len() >= 2 && cross(upper[upper.len() - 2], upper[upper.len() - 1], pt) <= 0 {
            upper.pop();
        }
        upper.push(pt);
    }

    lower.pop();
    upper.pop();
    lower.extend(upper);
    lower
}

/// Soundly reduce a strictly convex CCW integer hull with > 8 vertices to <= 8 vertices,
/// guaranteeing the output polygon CONTAINS the input hull.
fn reduce_hull_to_8(mut hull: Vec<[i32; 2]>) -> Vec<[i32; 2]> {
    const COORD_LIMIT: i128 = 500_000_000;

    while hull.len() > 8 {
        let m = hull.len();
        let mut best_idx: Option<usize> = None;
        let mut best_apex: [i32; 2] = [0, 0];
        let mut best_area: i128 = i128::MAX;

        for i in 0..m {
            let v0 = hull[(i + m - 1) % m];
            let v1 = hull[i];
            let v2 = hull[(i + 1) % m];
            let v3 = hull[(i + 2) % m];

            let d1x = (v1[0] - v0[0]) as i128;
            let d1y = (v1[1] - v0[1]) as i128;
            let d2x = (v3[0] - v2[0]) as i128;
            let d2y = (v3[1] - v2[1]) as i128;

            // Converging outward iff d1 x d2 > 0
            let det = d1x * d2y - d1y * d2x;
            if det <= 0 {
                continue;
            }
            let e12x = (v2[0] - v1[0]) as i128;
            let e12y = (v2[1] - v1[1]) as i128;
            let nt = e12x * d2y - e12y * d2x;
            if nt <= 0 {
                continue;
            }

            // Exact rational apex W = v1 + (nt / det) * d1
            let wx_num = (v1[0] as i128) * det + nt * d1x;
            let wy_num = (v1[1] as i128) * det + nt * d1y;

            let mut chosen: Option<[i32; 2]> = None;

            // First try the 4 integer corners of the 1x1 cell around W.
            let fx = wx_num.div_euclid(det);
            let fy = wy_num.div_euclid(det);
            if fx.abs() <= COORD_LIMIT && fy.abs() <= COORD_LIMIT {
                let mut best_corner_area = i128::MAX;
                for ox in 0..=1i128 {
                    for oy in 0..=1i128 {
                        let cx = fx + ox;
                        let cy = fy + oy;
                        // Check outward cone: d1 x (W' - v0) <= 0 and d2 x (W' - v2) <= 0
                        let c1 = d1x * (cy - v0[1] as i128) - d1y * (cx - v0[0] as i128);
                        let c2 = d2x * (cy - v2[1] as i128) - d2y * (cx - v2[0] as i128);
                        if c1 <= 0 && c2 <= 0 {
                            let area = ((v1[0] as i128 - cx) * (v2[1] as i128 - cy)
                                - (v1[1] as i128 - cy) * (v2[0] as i128 - cx))
                                .abs();
                            if area < best_corner_area {
                                best_corner_area = area;
                                chosen = Some([cx as i32, cy as i32]);
                            }
                        }
                    }
                }
            }

            // Exact closed-form outward fallback guaranteed to satisfy both cone inequalities.
            if chosen.is_none() {
                let l1 = d1x.abs() + d1y.abs();
                let l2 = d2x.abs() + d2y.abs();
                // W* = W + (l2/det)*d1 + (l1/det)*(-d2)
                let sx_num = wx_num + l2 * d1x - l1 * d2x;
                let sy_num = wy_num + l2 * d1y - l1 * d2y;
                let cx = sx_num.div_euclid(det);
                let cy = sy_num.div_euclid(det);
                if cx.abs() <= COORD_LIMIT && cy.abs() <= COORD_LIMIT {
                    let c1 = d1x * (cy - v0[1] as i128) - d1y * (cx - v0[0] as i128);
                    let c2 = d2x * (cy - v2[1] as i128) - d2y * (cx - v2[0] as i128);
                    if c1 <= 0 && c2 <= 0 {
                        chosen = Some([cx as i32, cy as i32]);
                    }
                }
            }

            if let Some(apex) = chosen {
                let area = ((v1[0] as i128 - apex[0] as i128) * (v2[1] as i128 - apex[1] as i128)
                    - (v1[1] as i128 - apex[1] as i128) * (v2[0] as i128 - apex[0] as i128))
                    .abs();
                if area < best_area {
                    best_area = area;
                    best_idx = Some(i);
                    best_apex = apex;
                }
            }
        }

        if let Some(i) = best_idx {
            let j = (i + 1) % m;
            let mut next_pts = Vec::with_capacity(m - 1);
            for (k, &v) in hull.iter().enumerate() {
                if k != i && k != j {
                    next_pts.push(v);
                }
            }
            next_pts.push(best_apex);
            let next_hull = convex_hull(&next_pts);
            if next_hull.len() < m {
                hull = next_hull;
                continue;
            }
        }

        // Ultimate 100% sound fallback: axis-aligned bounding box (<= 4 vertices).
        let mut xmin = hull[0][0];
        let mut xmax = xmin;
        let mut ymin = hull[0][1];
        let mut ymax = ymin;
        for &[x, y] in &hull[1..] {
            xmin = xmin.min(x);
            xmax = xmax.max(x);
            ymin = ymin.min(y);
            ymax = ymax.max(y);
        }
        return convex_hull(&[[xmin, ymin], [xmax, ymin], [xmax, ymax], [xmin, ymax]]);
    }
    hull
}
