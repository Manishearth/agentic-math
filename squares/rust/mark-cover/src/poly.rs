/// Maximum vertices stored inline in a convex lattice polygon.
pub const MAX_VERTS: usize = 16;

/// Exact integer convex lattice polygon with at most 16 vertices in CCW order.
/// Coordinates are stored relative to a mark center (well within ±50_000_000, safe in i32).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Poly {
    pub len: u8,
    pub verts: [[i32; 2]; MAX_VERTS],
}

impl Poly {
    pub const EMPTY: Self = Self {
        len: 0,
        verts: [[0, 0]; MAX_VERTS],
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
    pub fn from_box(x0: i32, x1: i32, y0: i32, y1: i32) -> Self {
        if x0 > x1 || y0 > y1 {
            return Self::EMPTY;
        }
        let mut pts = Vec::with_capacity(4);
        pts.push([x0, y0]);
        if x1 > x0 {
            pts.push([x1, y0]);
        }
        if x1 > x0 && y1 > y0 {
            pts.push([x1, y1]);
        }
        if y1 > y0 {
            pts.push([x0, y1]);
        }
        Self::from_points(&pts)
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
        let mut acc = 0i128;
        for i in 0..n {
            let a = self.verts[i];
            let b = self.verts[(i + 1) % n];
            acc += (a[0] as i128) * (b[1] as i128) - (a[1] as i128) * (b[0] as i128);
        }
        acc.abs()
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

    /// Build exact clipped polygon from a known proper non-empty `covered_mask` and
    /// precomputed maximum rational crossing fractions on each transition edge.
    pub fn finish_from_transitions(
        &self,
        covered_mask: u16,
        trans_edges: &[(usize, usize)],
        best_num: &[i64],
        best_den: &[i64],
    ) -> Self {
        let n = self.len as usize;
        let mut pts = [[0i32; 2]; 80];
        let mut plen = 0usize;
        for i in 0..n {
            if (covered_mask & (1u16 << i)) != 0 {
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

    /// Build exact CCW convex hull of `pts` and soundly reduce to <= MAX_VERTS vertices.
    pub fn from_points(pts: &[[i32; 2]]) -> Self {
        if pts.len() <= 80 {
            return Self::from_points_small(pts);
        }
        let hull = convex_hull(pts);
        if hull.is_empty() {
            return Self::EMPTY;
        }
        let reduced = if hull.len() <= MAX_VERTS {
            hull
        } else {
            reduce_hull_to_cap(hull)
        };
        let mut out = Self::EMPTY;
        out.len = reduced.len() as u8;
        for (i, &p) in reduced.iter().enumerate() {
            out.verts[i] = p;
        }
        out
    }

    /// Zero-allocation stack-based convex hull for <= 80 points.
    pub fn from_points_small(pts: &[[i32; 2]]) -> Self {
        let mut n = pts.len();
        if n == 0 {
            return Self::EMPTY;
        }
        let mut buf = [[0i32; 2]; 80];
        buf[..n].copy_from_slice(pts);
        buf[..n].sort_unstable();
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

        let mut hull = [[0i32; 2]; 84];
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

        if hlen <= MAX_VERTS {
            let mut out = Self::EMPTY;
            out.len = hlen as u8;
            out.verts[..hlen].copy_from_slice(&hull[..hlen]);
            return out;
        }
        let reduced = reduce_hull_to_cap(hull[..hlen].to_vec());
        let mut out = Self::EMPTY;
        out.len = reduced.len() as u8;
        for (i, &p) in reduced.iter().enumerate() {
            out.verts[i] = p;
        }
        out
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
        let mut vals = [0i128; MAX_VERTS];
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

        let mut pts = Vec::with_capacity(n + 8);
        for i in 0..n {
            if vals[i] >= 0 {
                pts.push(self.verts[i]);
            }
            if n >= 2 {
                let j = (i + 1) % n;
                if (vals[i] >= 0) != (vals[j] >= 0) {
                    emit_crossing_cell(self.verts[i], vals[i], self.verts[j], vals[j], &mut pts);
                }
            }
        }

        let cand = Self::from_points(&pts);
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
        let mut pts = Vec::with_capacity(polys.len() * 8);
        for p in polys {
            for &v in p.vertices() {
                pts.push(v);
            }
        }
        if pts.is_empty() {
            return Self::EMPTY;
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
    all_mask: u16,
    covered_mask: u16,
    fwd_num: [i64; MAX_VERTS],
    fwd_den: [i64; MAX_VERTS],
    bwd_num: [i64; MAX_VERTS],
    bwd_den: [i64; MAX_VERTS],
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
        let all_mask = ((1u32 << poly.len) - 1) as u16;
        Self {
            poly,
            xmin,
            xmax,
            ymin,
            ymax,
            all_mask,
            covered_mask: 0,
            fwd_num: [0; MAX_VERTS],
            fwd_den: [0; MAX_VERTS],
            bwd_num: [0; MAX_VERTS],
            bwd_den: [0; MAX_VERTS],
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
        let mut vals = [0i64; MAX_VERTS];
        let mut hp_mask: u16 = 0;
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
                    hp_mask |= 1u16 << i;
                }
            }
        } else {
            let a128 = a as i128;
            let b128 = b as i128;
            let mut vals128 = [0i128; MAX_VERTS];
            for i in 0..n {
                let v = (self.poly.verts[i][0] as i128) * a128
                    + (self.poly.verts[i][1] as i128) * b128
                    - c;
                vals128[i] = v;
                if v >= 0 {
                    hp_mask |= 1u16 << i;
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
                if ((cov & (1u16 << i)) != 0) && ((cov & (1u16 << j)) != 0) {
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
        let mut pts = [[0i32; 2]; 80];
        let mut plen = 0usize;
        for i in 0..n {
            if (self.covered_mask & (1u16 << i)) != 0 {
                pts[plen] = self.poly.verts[i];
                plen += 1;
            }
        }
        if n >= 2 {
            for i in 0..n {
                let j = (i + 1) % n;
                let ci = (self.covered_mask & (1u16 << i)) != 0;
                let cj = (self.covered_mask & (1u16 << j)) != 0;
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
    out: &mut [[i32; 2]; 80],
    len: &mut usize,
) {
    let dx_num = num * ((b[0] - a[0]) as i128);
    let dy_num = num * ((b[1] - a[1]) as i128);

    let fx = a[0] + dx_num.div_euclid(den) as i32;
    let rx = dx_num.rem_euclid(den);
    let fy = a[1] + dy_num.div_euclid(den) as i32;
    let ry = dy_num.rem_euclid(den);

    let mut push = |p: [i32; 2]| {
        out[*len] = p;
        *len += 1;
    };
    match (rx == 0, ry == 0) {
        (true, true) => push([fx, fy]),
        (true, false) => {
            push([fx, fy]);
            push([fx, fy + 1]);
        }
        (false, true) => {
            push([fx, fy]);
            push([fx + 1, fy]);
        }
        (false, false) => {
            push([fx, fy]);
            push([fx + 1, fy]);
            push([fx, fy + 1]);
            push([fx + 1, fy + 1]);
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

/// Emit the integer corners of the 1x1 grid cell containing the exact intersection point X
/// of segment (p1, p2) with the zero-level set of a linear function having values v1, v2
/// (opposite signs, one >= 0 and one < 0).
#[inline]
fn emit_crossing_cell(p1: [i32; 2], v1: i128, p2: [i32; 2], v2: i128, out: &mut Vec<[i32; 2]>) {
    let (a, va, b, vb) = if v1 >= 0 {
        (p1, v1, p2, v2)
    } else {
        (p2, v2, p1, v1)
    };
    if va == 0 {
        // Exact intersection is vertex `a` itself (already included).
        return;
    }
    let num = va; // > 0
    let den = va - vb; // > num > 0
    let dx_num = num * ((b[0] - a[0]) as i128);
    let dy_num = num * ((b[1] - a[1]) as i128);

    let fx = a[0] + dx_num.div_euclid(den) as i32;
    let rx = dx_num.rem_euclid(den);
    let fy = a[1] + dy_num.div_euclid(den) as i32;
    let ry = dy_num.rem_euclid(den);

    match (rx == 0, ry == 0) {
        (true, true) => out.push([fx, fy]),
        (true, false) => {
            out.push([fx, fy]);
            out.push([fx, fy + 1]);
        }
        (false, true) => {
            out.push([fx, fy]);
            out.push([fx + 1, fy]);
        }
        (false, false) => {
            out.push([fx, fy]);
            out.push([fx + 1, fy]);
            out.push([fx, fy + 1]);
            out.push([fx + 1, fy + 1]);
        }
    }
}

#[inline]
fn cross(o: [i32; 2], a: [i32; 2], b: [i32; 2]) -> i128 {
    let ax = (a[0] - o[0]) as i128;
    let ay = (a[1] - o[1]) as i128;
    let bx = (b[0] - o[0]) as i128;
    let by = (b[1] - o[1]) as i128;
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

/// Soundly reduce a strictly convex CCW integer hull with > MAX_VERTS vertices to <= MAX_VERTS vertices,
/// guaranteeing the output polygon CONTAINS the input hull.
fn reduce_hull_to_cap(mut hull: Vec<[i32; 2]>) -> Vec<[i32; 2]> {
    const COORD_LIMIT: i128 = 500_000_000;

    while hull.len() > MAX_VERTS {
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
