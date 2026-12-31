# Proof Architecture & Math-to-Code Audit Map (`s(57) >= 2027/256`)

This document maps every mathematical component and numerical constant of our $s(57) \ge \frac{2027}{256} = 7.91796875$ proof to exact source locations, and explicitly defines the Lean 4 ↔ Rust trust boundary.

## Trust Boundary (Lean 4 vs. Rust)

| Component | Formalized / Checked By | Exact Artifact |
|---|---|---|
| Abstract Hahn–Banach disjointness of directional selectors, Step 1 dilation/tilt reduction ("a little room"), $D_4$ fundamental-domain reduction, and global counting theorem $M < n\theta \implies \forall L' < L,\ \neg\mathrm{ValidPacking}(n, L')$ | **Lean 4 kernel** (`v4.37.0`, zero `sorry`, zero `native_decide`, standard axioms only) | [`Squares/Lower/Selector.lean`](../../lean/Squares/Lower/Selector.lean) (`selectorMeasure_no_packing_lt`) |
| Exact rational total-mass check ($8 \sum_{i=1}^{991} w_i (b_i - a_i) = \frac{244{,}791{,}572{,}345}{2^{32}} < 57$) | **Rust exact `BigRational`** (`num-rational`, release `overflow-checks = true`) | [`selector-verify/src/witness.rs`](../../rust/selector-verify/src/witness.rs#L91-L155) (`check_mass_exact`) |
| Concrete 14-ray piecewise-linear shift evaluation, curvature penalties, Step 6 near-critical affine charts, and exhaustive 3D adaptive 8-corner concave B&B coverage of $[R(t), L/2]^2 \times (0, 1]$ | **Rust exact `i128` fixed-point** (`SCALE = 2^40`, zero floats in any bound, release `overflow-checks = true`) | [`selector-verify/src/fixed.rs`](../../rust/selector-verify/src/fixed.rs), [`geometry.rs`](../../rust/selector-verify/src/geometry.rs), [`verify.rs`](../../rust/selector-verify/src/verify.rs) |

What is **not** formalized inside Lean's kernel yet: the concrete 14-ray evaluation formulas, curvature inequalities, Step 6 chart partition, and the `726,223`-box 3D coverage check run in the standalone Rust crate [`selector-verify`](../../rust/selector-verify/) rather than inside Lean 4.

## Mathematical Proof (Steps 1–7)

This follows the 7-step directional-selector proof structure introduced in [`jlevy/squares#1485`](https://github.com/jlevy/squares/issues/1485). Steps 1–3 are formalized in Lean 4 ([`Squares/Lower/Selector.lean`](../../lean/Squares/Lower/Selector.lean)); Steps 4–7 are checked in exact integer/rational arithmetic by [`selector-verify`](../../rust/selector-verify/).

### Steps 1–3. Dilation/Tilt Reduction, Directional Selectors, and Counting (Lean 4)

1. **A little room (Step 1 — `exists_strictly_tilted_closed_disjoint`).** Let $L = 2027/256$ and suppose $n = 57$ interior-disjoint unit squares fit inside $[0, L']^2$ for some $0 < L' < L$. Rescaling the container slightly toward $L$ opens positive clearance between all pairs and walls, and rotating every square by a small angle $\varepsilon > 0$ yields $n$ pairwise **closed-disjoint**, strictly tilted unit squares inside $[0, L]^2$. Thus `selector-verify` never has to handle touching edges or the singular axis-aligned angle $\theta = 0$.
2. **Directional selectors and Hahn–Banach disjointness (Step 2 — `claims_disjoint_of_closed_disjoint`).** A directional selector is a 1-homogeneous functional $q : \mathbb{R}^2 \to \mathbb{R}$ ($q(cv) = cq(v)$). A closed unit square $Q$ with center $(c_x, c_y)$ and angle $\theta$ *claims* $q$ if for every direction $v = (v_1, v_2) \in \mathbb{R}^2$,
   $$|q(v) - (c_x v_1 + c_y v_2)| \le \operatorname{shadowHalfWidth}(Q, v) = \frac{|\cos\theta\, v_1 + \sin\theta\, v_2| + |-\sin\theta\, v_1 + \cos\theta\, v_2|}{2}.$$
   By the Hahn–Banach separation theorem, two closed-disjoint unit squares are separated by some line with normal $v^*$; their orthogonal projection intervals along $v^*$ are disjoint, so no single value $q(v^*)$ lies in both. Hence disjoint squares have disjoint claim sets.
3. **$D_4$-symmetrized weights and global count (Step 3 — `selectorMeasure_no_packing_lt`).** Each witness row defines a weighted 1D horizontal segment $X \in [a_i, b_i]$ at height $h_i$ with weight density $w_i > 0$ and shift $f_i$, generating the family of selectors $q_{i,X}(v) = X v_1 + h_i v_2 + f_i(v)$. Replicating the 991 segments under all 8 elements $g \in D_4$ preserves closed-disjointness and reduces coverage to the fundamental domain
   $$t = \tan\theta \in (0, 1], \qquad (x, y) \in [R(t), L/2]^2, \qquad R(t) := \frac{1 + t}{2\sqrt{1 + t^2}}.$$
   (Chiral shifts $f_i \ne 0$ break $x \leftrightarrow y$ symmetry, so the verifier covers the full square $[R(t), L/2]^2$ rather than a triangle.) Disjointness forces every row's claimed lengths across the $57$ squares to sum to at most $b_i - a_i$. With exact mass
   $$M = 8 \sum_{i=1}^{991} w_i (b_i - a_i) = \frac{244{,}791{,}572{,}345}{4{,}294{,}967{,}296} \approx 56.994979350129 < 57,$$
   proving that every $(x, y, t)$ in the fundamental domain claims total weight $W(x, y, t) \ge \theta = 1$ yields the contradiction $57 \le \sum_{j=1}^{57} W(Q_j) \le M < 57$, proving `NoPacking 57 L'`.

### Step 4. What a Tile Claims on One Segment (14-Ray Reduction)

Define the odd, 1-homogeneous shift $f : \mathbb{R}^2 \to \mathbb{R}$ vanishing on the coordinate axes $(1, 0)$ and $(0, 1)$, taking rational values $f_{\mathrm{pos}}[k]$ on $(A_k, B_k)$ and $f_{\mathrm{neg}}[k]$ on $(-A_k, B_k)$ for the 7 interior directions
$$(A_k, B_k)_{k=1}^{7} = \bigl((8,1),\, (4,1),\, (2,1),\, (1,1),\, (1,2),\, (1,4),\, (1,8)\bigr),$$
and extended linearly across each of the 16 angular cones. On cone $k$ bounded by $(A_k, B_k)$ and $(A_{k+1}, B_{k+1})$ with determinant $D_k = A_k B_{k+1} - B_k A_{k+1} > 0$,
$$f(v_1, v_2) = \frac{(B_{k+1} v_1 - A_{k+1} v_2)\, f_k + (A_k v_2 - B_k v_1)\, f_{k+1}}{D_k}.$$

Fix a square $Q$ with $D_4$-image center $(u, v)$ and slope $t = \tan\theta \in (0, 1]$, and write $r(t) = \sqrt{1 + t^2}$ and $d = h - v$. On the common refinement of the 16 ray cones and the 4 quadrants formed by $Q$'s two edge normals, both $q(v) - (u v_1 + v v_2)$ and $\operatorname{shadowHalfWidth}(Q, v)$ are linear in $v$. By convexity of the half-plane constraints, $|q(v) - (u v_1 + v v_2)| \le \operatorname{shadowHalfWidth}(Q, v)$ holds for all $v \in \mathbb{R}^2$ if and only if it holds on the 18 boundary rays (using oddness $q(-v) = -q(v)$):

1. **Horizontal axis $(1, 0)$** (checked for non-zero shift): $|X - u| \le R(t)$, giving $X \in [u - R(t),\, u + R(t)]$.
2. **Vertical axis $(0, 1)$** (checked for non-zero shift): $|d| \le R(t)$, written as $\operatorname{meets} := \min(R(t) - d,\, R(t) + d) \ge 0$.
3. **Flat edge normal** ($(1, t)$ for even $g$, $(-1, t)$ for odd $g$):
   $$X \in \begin{cases} \bigl[u - d t - f_{\mathrm{pos}}(1, t) - \tfrac{r(t)}{2},\; u - d t - f_{\mathrm{pos}}(1, t) + \tfrac{r(t)}{2}\bigr] & (g \text{ even}), \\ \bigl[u + d t + f_{\mathrm{neg}}(1, t) - \tfrac{r(t)}{2},\; u + d t + f_{\mathrm{neg}}(1, t) + \tfrac{r(t)}{2}\bigr] & (g \text{ odd}). \end{cases}$$
4. **Steep edge normal** ($(-t, 1)$ for even $g$, $(t, 1)$ for odd $g$):
   $$X \in \begin{cases} \bigl[u + \tfrac{d + f_{\mathrm{neg}}(t, 1)}{t} - \tfrac{r(t)}{2t},\; u + \tfrac{d + f_{\mathrm{neg}}(t, 1)}{t} + \tfrac{r(t)}{2t}\bigr] & (g \text{ even}), \\ \bigl[u - \tfrac{d + f_{\mathrm{pos}}(t, 1)}{t} - \tfrac{r(t)}{2t},\; u - \tfrac{d + f_{\mathrm{pos}}(t, 1)}{t} + \tfrac{r(t)}{2t}\bigr] & (g \text{ odd}). \end{cases}$$
5. **The 14 interior rays $(\pm A_k, B_k)$** (checked for non-zero shift):
   - $(A_k, B_k)$: $X \in \bigl[u - \frac{d B_k + f_{\mathrm{pos}}[k]}{A_k} - H_p(t),\; u - \frac{d B_k + f_{\mathrm{pos}}[k]}{A_k} + H_p(t)\bigr]$,
   - $(-A_k, B_k)$: $X \in \bigl[u + \frac{d B_k + f_{\mathrm{neg}}[k]}{A_k} - H_n(t),\; u + \frac{d B_k + f_{\mathrm{neg}}[k]}{A_k} + H_n(t)\bigr]$,

   where $(H_p, H_n) = (H_0, H_1)$ for even $g$, $(H_p, H_n) = (H_1, H_0)$ for odd $g$, and
   $$H_0(t) = \frac{A_k + B_k t + |B_k - A_k t|}{2 A_k r(t)}, \qquad H_1(t) = \frac{B_k + A_k t + |A_k - B_k t|}{2 A_k r(t)}.$$

Intersecting $[a, b]$ with all 17 $X$-bounds defines $[\operatorname{lo}, \operatorname{hi}]$. The true claimed length is $\ell = \mathbf{1}_{\operatorname{meets} \ge 0}\,\max(0, \operatorname{hi} - \operatorname{lo})$. For non-zero-shift segments, `selector-verify` enforces the full set of constraints above; for zero-shift segments ($f_i \equiv 0$), only the flat and steep edge normals are required because an ordinary point $(X, h)$ lies in $Q$ iff its projections along $Q$'s two edge normals lie in $[-1/2, 1/2]$.

**Soundness of the crossing-margin clamp.** For any constant $C > 0$,
$$\min(\operatorname{hi} - \operatorname{lo},\, C \cdot \operatorname{meets}) \le \mathbf{1}_{\operatorname{meets} \ge 0}\,\max(0, \operatorname{hi} - \operatorname{lo})$$
holds unconditionally: if $\operatorname{meets} \ge 0$ then $\min(\operatorname{hi} - \operatorname{lo}, C \cdot \operatorname{meets}) \le \operatorname{hi} - \operatorname{lo} \le \max(0, \operatorname{hi} - \operatorname{lo})$, and if $\operatorname{meets} < 0$ then $C \cdot \operatorname{meets} < 0 = \ell$. `selector-verify` applies this with `c_clamp = 16` on Step 6 and `max(64, ceil(16 / t_1))` on regular slabs.

### Step 5. Certifying a 3D Box from Its 8 Corners (Curvature Penalties)

Each branch-and-bound box parameterizes $(x, y, t)$ over $(\lambda_x, \lambda_y, t) \in [0, 1]^2 \times [t_0, t_1]$ with affine edges $x(\lambda_x, t) = (1 - \lambda_x)(a_{x0} + b_{x0} t) + \lambda_x(a_{x1} + b_{x1} t)$ and similarly for $y$. Every regular slab stays inside a single `SlopeCone` (`(0, 1/8]`, `(1/8, 1/4]`, `(1/4, 1/2]`, or `(1/2, 1]`), so no cone boundary is crossed inside a box.

**Midpoint-quadratic concavity lemma.** On $[t_0, t_1]$ with $\Delta t = t_1 - t_0$ and midpoint $m = (t_0 + t_1)/2$:
- If $U''(t) \le C$ with $C \ge 0$, then $\tilde{U}(t) := U(t) - \frac{C}{2}(t - m)^2$ is concave, satisfies $\tilde{U}(t) \le U(t)$ everywhere on $[t_0, t_1]$, and equals $U(t_i) - \frac{C(\Delta t)^2}{8}$ at the endpoints $t_0, t_1$.
- Symmetrically, if $L''(t) \ge -C$ with $C \ge 0$, then $\tilde{L}(t) := L(t) + \frac{C}{2}(t - m)^2$ is convex, satisfies $\tilde{L}(t) \ge L(t)$ everywhere on $[t_0, t_1]$, and equals $L(t_i) + \frac{C(\Delta t)^2}{8}$ at $t_0, t_1$.

Along any fixed $(\lambda_x, \lambda_y)$, the $D_4$-transformed coordinate $v(t) = v_0 + \beta t$ is affine in $t$, and the `u(t)` and constant-ray terms are affine (zero second derivative). The remaining second derivatives are bounded directly:

- **Circumradius $R(t)$ (axes $(1, 0)$ and $(0, 1)$ / `meets`):**
  $$R'(t) = \frac{1 - t}{2(1 + t^2)^{3/2}} \ge 0, \qquad R''(t) = \frac{2t^2 - 3t - 1}{2(1 + t^2)^{5/2}} < 0 \qquad (t \in [0, 1]),$$
  since $2t^2 - 3t - 1 = t(2t - 3) - 1 \le -1$. Thus $R(t)$ is strictly increasing and strictly concave on $[0, 1]$: no curvature penalty is needed on axis $(1, 0)$ or `meets`, every lower chord `circumradius_lower_chord` lies below $R(t)$, and domain pruning `is_outside_domain` is sound because $R(t) - x_{\mathrm{hi}}(t)$ is concave (so checking both endpoints $t_0, t_1$ suffices).
- **Flat normal:** $r''(t) = (1 + t^2)^{-3/2} \in (0, 1]$ gives $(\tfrac{1}{2} r(t))'' \in (0, \tfrac{1}{2}]$. With $d(t) = (h - v_0) - \beta t$, $(-d(t)t)'' = 2\beta$ (even $g$; flipped for odd $g$), and $f_{\mathrm{pos/neg}}(1, t)$ is affine on a single cone. Hence $U'' \le \frac{1}{2} + 2\max(0, \pm\beta)$ and $-L'' \le \frac{1}{2} + 2\max(0, \mp\beta)$, giving
  $$\mathrm{pen}_{\mathrm{flat}} = \left\lceil \frac{(\tfrac{1}{2} + 2\max(0, \pm\beta))\,(\Delta t)^2}{8} \right\rceil.$$
- **Regular steep normal ($t_0 > 0$, single `SlopeCone`):** Inside one cone, $f_{\mathrm{steep}}(t) = f_0 + f_1 t$ is affine, so $\frac{d(t) + f_{\mathrm{steep}}(t)}{t} = \frac{d_0 + f_0}{t} + (f_1 - \beta)$ has second derivative $\frac{2(d_0 + f_0)}{t^3}$. For the half-width,
  $$\left(\frac{r(t)}{2t}\right)'' = \frac{2 + 3t^2}{2 t^3 (1 + t^2)^{3/2}} \le \frac{1}{t^3} \le \frac{r(t_1)}{t_0^3}$$
  because $(2 + 3t^2)^2 = 4 + 12t^2 + 9t^4 < 4(1 + t^2)^3$. Taking $N = \max\bigl(0,\, \pm(d_0 + f_0) + \tfrac{1}{2} r(t_1)\bigr)$ yields $C = \frac{2N}{t_0^3}$, so $\frac{C(\Delta t)^2}{8} = \frac{N(\Delta t)^2}{4 t_0^3}$ (`steep_penalty_ceil`).
- **14-ray half-widths ($H_0, H_1$, single `SlopeCone`):** Inside one cone, the absolute values in $H_0, H_1$ have constant sign, so each half-width takes the form $H(t) = \frac{p + q t}{2 A_k \sqrt{1 + t^2}}$ with $p^2 + q^2 = 2(A_k^2 + B_k^2) = 4 L_k^2$ and $L_k \le \mathrm{RAY\_LEN100}[k]/100$. Writing $(p, q) = 2 L_k (\cos\phi, \sin\phi)$ gives $\phi \in (-\pi/4, \pi/2]$ (since $p = A_k + B_k$ and $|q| = |A_k - B_k| < p$ in the $+$-sign branch, while $p = |A_k - B_k| \ge 0$ and $q = A_k + B_k > 0$ in the $-$-sign branch). Differentiating twice,
  $$H''(t) = \frac{L_k}{A_k}\,\frac{(2t^2 - 1)\cos\phi - 3t\sin\phi}{(1 + t^2)^{5/2}}.$$
  Because $\frac{d^3}{du^3}(1+u)^{5/2} = \frac{15}{8}(1+u)^{-1/2} > 0$, Taylor's theorem gives $(1 + t^2)^{5/2} \ge 1 + \frac{5}{2}t^2 + \frac{15}{8}t^4$ for all $t \ge 0$. Splitting at $t = 1/\sqrt{2}$:
  - for $t \in [0, 1/\sqrt{2}]$ ($2t^2 - 1 \le 0$): the numerator is $\le 0$ for $\phi \in [0, \pi/2]$, and bounded above by $(2t^2 + 3t - 1)/\sqrt{2} \le \min(2t, 0.65)(1 + \frac{5}{2}t^2 + \frac{15}{8}t^4)$ for $\phi \in (-\pi/4, 0)$;
  - for $t \in [1/\sqrt{2}, 1]$ ($2t^2 - 1 \ge 0$): the numerator is bounded above by $(2t^2 - 1) + \frac{3}{\sqrt{2}} t \le 0.65(1 + \frac{5}{2}t^2 + \frac{15}{8}t^4)$, and $\min(2t, 0.65) = 0.65$.

  Hence $H''(t) \le \frac{\mathrm{RAY\_LEN100}[k]}{100 A_k} \min(2t_1, 0.65)$ throughout $[t_0, t_1]$. Both $+H(t)$ (upper bound) and $-H(t)$ (lower bound) require only an upper bound on $H''(t)$, so subtracting
  $$\mathrm{pen}_k = \left\lceil \frac{\mathrm{RAY\_LEN100}[k] \cdot \min(2 t_1,\, 65/100) \cdot (\Delta t)^2}{800 A_k} \right\rceil$$
  from both $H_0$ and $H_1$ is sound on both sides.

**8-corner concavity and subset accumulation.** Every penalized upper bound $\tilde{U}$ is concave and every penalized lower bound $\tilde{L}$ is convex on $[0, 1]^2 \times [t_0, t_1]$ (since the pointwise minimum of concave functions is concave, and the pointwise maximum of convex functions is convex). Therefore $\tilde{\ell}_p = \min(\tilde{U}_p - \tilde{L}_p, C \cdot \operatorname{meets}_p)$ is jointly concave on the box, and because every true piece contribution is non-negative, summing $w_p \tilde{\ell}_p$ over *any* subset of `(g, seg)` pairs (`acc_nonneg`, `acc_sumpos`, or a greedy subset of `mixed_pieces`) yields a jointly concave lower bound on $W(x, y, t)$ whose minimum over the entire 3D box is bounded below by its minimum over the 8 corners.

### Step 6. Tiles That Are Almost Parallel to the Board ($(0, t_{\mathrm{small}}]$)

On $(0, 1/8]$, the regular steep curvature penalty scales as $1/t_0^3$ and diverges as $t_0 \to 0^+$. On $(0, t_{\mathrm{small}}]$ (with $t_{\mathrm{small}} = 1/128$ for `n = 57`), `selector-verify` eliminates the $1/t$ singularity altogether:

1. **Exact 1D chart partition (`build_step6_1d_charts`).** Collect all sorted unique critical coordinates $c_j \in \{1/2\} \cup (\{h_i \pm 1/2,\, L - h_i \pm 1/2\} \cap [1/2, L/2])$. Choose the largest power-of-two $t_{\mathrm{small}} \le 1/128$ keeping strips disjoint ($c_{j+1} - c_j \ge 2 t_{\mathrm{small}}$ and $L/2 - c_{\mathrm{last}} \ge t_{\mathrm{small}}$). Partition $[R(t), L/2]$ into:
   - the right near-critical strip $[1/2 + s_{\min} t,\, 1/2 + t]$ where $s_{\min} = \frac{1}{2} - \lceil 65 t_{\mathrm{small}} / 256 \rceil \le (R(t) - 1/2)/t$,
   - gap strips $[c_j + t,\, c_{j+1} - t]$,
   - pinned left and right near-critical strips $[c_j - t,\, c_j]$ and $[c_j,\, c_j + t]$, and
   - the top gap $[c_{\mathrm{last}} + t,\, L/2]$.
   Runtime assertions verify exact edge-to-edge contiguity with zero gaps, bottom edge $\le R(t)$, and top edge $\ge L/2$.
2. **Two elementary minorants on $(0, 1/128]$.**
   - Since $t \le 2^{-7}$, $1 + t^2 \le 1 + 2^{-14} < (1 + 2^{-15})^2$, so $\sqrt{1 + t^2} + 1 < 2(1 + 2^{-16})$ and
     $$\frac{r(t) - 1}{2t} = \frac{t}{2(\sqrt{1 + t^2} + 1)} > \frac{t}{4(1 + 2^{-16})} > \frac{1 - 2^{-16}}{4}\,t = \frac{65535}{262144}\,t.$$
   - Since $\sqrt{1 + t^2} \le 1 + t^2/2$,
     $$\frac{R(t) - 1/2}{t} = \frac{1 + t - \sqrt{1 + t^2}}{2 t \sqrt{1 + t^2}} \ge \frac{1 - t/2}{2(1 + t^2/2)} = \frac{1}{2} - \frac{t(1 + t)}{4(1 + t^2/2)} \ge \frac{1}{2} - \frac{129}{512}\,t > \frac{1}{2} - \frac{65}{256}\,t.$$
3. **Singularity-free affine steep and `meets` bounds.** On Cone 7 ($t \in (0, 1/8]$), $f_{\mathrm{steep}}(t, 1) = f_9[7]\, t$ exactly, so $f_{\mathrm{steep}}(t, 1)/t = f_9[7]$ is constant. Setting $A_+ := h + \frac{1}{2} - v_0$ and $A_- := v_0 - (h - \frac{1}{2})$, whenever $A_+ \ge 0$ and $A_- \ge 0$ at both $v$-edges (otherwise at $t_0 = 0$ the piece is omitted, which is conservative), $0 < t \le t_1$ gives $\frac{A_\pm}{t} \ge \frac{A_\pm}{t_1}$. Combining this with the two minorants yields
   $$\frac{R(t) + d(t)}{t} \ge \frac{A_+}{t_1} - \beta + \frac{1}{2} - \frac{65}{256}\,t, \qquad \frac{R(t) - d(t)}{t} \ge \frac{A_-}{t_1} + \beta + \frac{1}{2} - \frac{65}{256}\,t,$$
   and similarly for the steep normal:
   $$\frac{r(t)}{2t} + \frac{d(t)}{t} = \frac{A_+}{t} - \beta + \frac{r(t) - 1}{2t} \ge \frac{A_+}{t_1} - \beta + \frac{65535}{262144}\,t, \qquad \frac{r(t)}{2t} - \frac{d(t)}{t} \ge \frac{A_-}{t_1} + \beta + \frac{65535}{262144}\,t.$$
   All four expressions are purely affine in $t$, requiring **zero curvature penalty** all the way down to $t \to 0^+$.

### Step 7. Exact Arithmetic, Overflow Margin, and Completeness

- **Zero floating-point decisions.** Total mass is verified in exact `num-rational::BigRational` (`check_mass_exact`). Every bound in the 3D branch-and-bound uses exact `i128` fixed-point arithmetic at `SCALE = 2^40` with integer Newton `isqrt_floor`/`isqrt_ceil` and `div_floor`/`div_ceil`; floating-point is used only for printing progress and timing.
- **Conservative rounding directions.** Every lower bound on a claim interval is rounded up (`div_ceil`), every upper bound is rounded down (`div_floor`), every penalty and `threshold_acc` is rounded up, and every segment's endpoints $[a, b]$ are rounded inward to $[a_{\mathrm{hi}}, b_{\mathrm{lo}}]$.
- **Integer overflow budget.** For `n = 57` (`L < 8`, `weight_denom = 2^26`, `SCALE = 2^40`), scaled coordinates are $< 2^{43}$, products of two `SCALE`-scaled quantities (such as `b * t_s` with $|b| \le 2^{40}, t_s \le 2^{40}$) are $\le 2^{80}$, and the accumulated weighted sum over $8 \times 991 = 7{,}928$ terms is bounded by $2^{83} \ll 2^{127} - 1 = \mathrm{i128::MAX}$. Both `rational_to_fixed_bounds` and `steep_penalty_ceil` use `checked_mul` with `BigInt` fallback, and `[profile.release]` enables `overflow-checks = true` so any overflow aborts immediately.
- **Complete domain partition.** $(0, 1]$ is partitioned into Step 6 `(0, 1/128]` plus 7 regular slabs `(1/128, 1/64]`, `(1/64, 1/32]`, `(1/32, 1/16]`, `(1/16, 1/8]`, `(1/8, 1/4]`, `(1/4, 1/2]`, and `(1/2, 1]`, matching all ray-cone boundaries (`1/8, 1/4, 1/2`). Every bisection (`a_mid`, `b_mid`, `t_mid`) creates exact edge-sharing sub-boxes with zero gaps, and the run finishes with `726,223` verified boxes, `0` pruned, `max_depth = 33`, and `0` uncovered boxes.

## Math-to-Code Constant & Formula Map

| Mathematical Quantity / Bound | Value / Formula | Source File & Lines |
|---|---|---|
| Fixed-point binary scale | $S = 2^{40} = 1{,}099{,}511{,}627{,}776$ | [`fixed.rs`](../../rust/selector-verify/src/fixed.rs#L11-L18) (`SHIFT`, `SCALE`, `SCALE_U128`) |
| Sound integer rounding & exact integer $\sqrt{\cdot}$ | `div_floor`, `div_ceil`, Newton `isqrt_floor`, `isqrt_ceil` | [`fixed.rs`](../../rust/selector-verify/src/fixed.rs#L22-L73) |
| Exact rational-to-fixed enclosure | `rational_to_fixed_bounds` (`lo/S <= num/den <= hi/S`) | [`fixed.rs`](../../rust/selector-verify/src/fixed.rs#L77-L98) |
| $r(t) = \sqrt{1 + t^2}$ and $R(t) = \frac{1+t}{2\sqrt{1+t^2}}$ bounds | `sqrt_one_plus_t2`, `circumradius_bounds`, lower chord `circumradius_lower_chord` | [`fixed.rs`](../../rust/selector-verify/src/fixed.rs#L102-L144) |
| 14-ray half-widths $H_0(t), H_1(t)$ | `ray_half_width_lo` | [`fixed.rs`](../../rust/selector-verify/src/fixed.rs#L123-L129) |
| Steep-normal 2nd-derivative curvature penalty | $\lceil N \cdot \Delta t^2 / (4 t_0^3) \rceil$ via chained ceilings (`steep_penalty_ceil`) | [`fixed.rs`](../../rust/selector-verify/src/fixed.rs#L149-L171) |
| 9 quadrant rays & 8 cone determinants | `A9`, `B9`, `DET8` for $(1,0), (8,1), (4,1), (2,1), (1,1), (1,2), (1,4), (1,8), (0,1)$ | [`geometry.rs`](../../rust/selector-verify/src/geometry.rs#L10-L14) |
| 14-ray length upper constants (`RAY_LEN100`) | $\lceil 100\sqrt{(A_k^2 + B_k^2)/2}\rceil = [0, 571, 292, 159, 100, 159, 292, 571, 0]$ | [`geometry.rs`](../../rust/selector-verify/src/geometry.rs#L17-L18) |
| $D_4$ group elements & chiral parity | `D4_ELEMENTS` (`id, fx, fy, r180, sw, r90, r270, fd2`) | [`geometry.rs`](../../rust/selector-verify/src/geometry.rs#L56-L66) |
| Exact cone interpolation & steep intercept | `eval_cone_bounds`, `steep_intercept_bounds` | [`geometry.rs`](../../rust/selector-verify/src/geometry.rs#L72-L101) |
| Step 6 $(r(t) - 1)/(2t)$ lower constant | $\frac{65535}{262144} t = \frac{1 - 2^{-16}}{4} t$ | [`verify.rs`](../../rust/selector-verify/src/verify.rs#L209-L210) |
| Step 6 $(R(t) - 1/2)/t$ lower constant | $\frac{1}{2} - \frac{65}{256} t$ | [`verify.rs`](../../rust/selector-verify/src/verify.rs#L211-L212), [`verify.rs`](../../rust/selector-verify/src/verify.rs#L1172-L1173) |
| 14-ray bend factor (`0.65`) & ray penalties | $\min(2 t_1, \frac{65}{100})$ and $\lceil \mathrm{RAY\_LEN100}_k \cdot \mathrm{bend} \cdot \Delta t^2 / (800 A_k) \rceil$ | [`verify.rs`](../../rust/selector-verify/src/verify.rs#L215-L228) |
| Crossing-margin clamp constant `c_clamp` | $16$ on Step 6 small slab; $\max(64, \lceil 16 / t_1 \rceil)$ on regular slabs | [`verify.rs`](../../rust/selector-verify/src/verify.rs#L230-L234) |
| Flat-normal 2nd-derivative curvature penalty | $\lceil (1/2 + 2\max(0, \pm\beta)) \cdot \Delta t^2 / 8 \rceil$ | [`verify.rs`](../../rust/selector-verify/src/verify.rs#L389-L404) |
| Step 6 `.top` / `.bot` / `.inside` steep & `meets` bounds | Unified affine Step 6 steep evaluation (`use_step6_steep`) | [`verify.rs`](../../rust/selector-verify/src/verify.rs#L582-L702), [`verify.rs`](../../rust/selector-verify/src/verify.rs#L840-L876) |
| Regular-slab steep-normal evaluation & penalty | `steep_intercept_bounds` + `steep_penalty_ceil` | [`verify.rs`](../../rust/selector-verify/src/verify.rs#L703-L777) |
| 14-ray constraint clipping | 7 positive & 7 negative rays per `(g, seg)` | [`verify.rs`](../../rust/selector-verify/src/verify.rs#L795-L829) |
| Step 6 1D chart partition & contiguity assertions | `build_step6_1d_charts` (`(0, 1/128]`, exact gap-free contiguity checks) | [`verify.rs`](../../rust/selector-verify/src/verify.rs#L1146-L1251) |
| Complete slope-slab partition of $(0, 1]$ | Step 6 `(0, 1/128]` + 7 regular slabs `(1/128, 1/64]` … `(1/2, 1]` | [`verify.rs`](../../rust/selector-verify/src/verify.rs#L1396-L1451) |
| Release-mode integer overflow protection | `overflow-checks = true` under `[profile.release]` | [`Cargo.toml`](../../rust/selector-verify/Cargo.toml#L16-L20) |

## Integrity Checksums

See [`SHA256SUMS`](SHA256SUMS) for SHA-256 digests of `witness.json` and all `selector-verify` crate source/manifest files (verified automatically in CI by [`.github/workflows/squares-verify.yml`](../../../.github/workflows/squares-verify.yml)).
