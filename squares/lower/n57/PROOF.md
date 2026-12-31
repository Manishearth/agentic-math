# Proof Architecture & Math-to-Code Audit Map (`s(57) >= 2027/256`)

This document maps every mathematical component and numerical constant of our $s(57) \ge \frac{2027}{256} = 7.91796875$ proof to exact source locations, and explicitly defines the Lean 4 ↔ Rust trust boundary.

## Trust Boundary (Lean 4 vs. Rust)

| Component | Formalized / Checked By | Exact Artifact |
|---|---|---|
| Abstract Hahn–Banach disjointness of directional selectors, Step 1 dilation/tilt reduction ("a little room"), $D_4$ fundamental-domain reduction, and global counting theorem $M < n\theta \implies \forall L' < L,\ \neg\mathrm{ValidPacking}(n, L')$ | **Lean 4 kernel** (`v4.37.0`, zero `sorry`, zero `native_decide`, standard axioms only) | [`Squares/Lower/Selector.lean`](../../lean/Squares/Lower/Selector.lean) (`selectorMeasure_no_packing_lt`) |
| Exact rational total-mass check ($8 \sum_{i=1}^{991} w_i (b_i - a_i) = \frac{244{,}791{,}572{,}345}{2^{32}} < 57$) | **Rust exact `BigRational`** (`num-rational`, release `overflow-checks = true`) | [`selector-verify/src/witness.rs`](../../rust/selector-verify/src/witness.rs#L91-L155) (`check_mass_exact`) |
| Concrete 14-ray piecewise-linear shift evaluation, curvature penalties, Step 6 near-critical affine charts, and exhaustive 3D adaptive 8-corner concave B&B coverage of $[R(t), L/2]^2 \times (0, 1]$ | **Rust exact `i128` fixed-point** (`SCALE = 2^40`, zero floats in any bound, release `overflow-checks = true`) | [`selector-verify/src/fixed.rs`](../../rust/selector-verify/src/fixed.rs), [`geometry.rs`](../../rust/selector-verify/src/geometry.rs), [`verify.rs`](../../rust/selector-verify/src/verify.rs) |

What is **not** formalized inside Lean's kernel yet: the concrete 14-ray evaluation formulas, curvature inequalities, Step 6 chart partition, and the `726,223`-box 3D coverage check run in the standalone Rust crate [`selector-verify`](../../rust/selector-verify/) rather than inside Lean 4. As an extra cross-check against implementation bugs in `selector-verify`, the same `witness.json` also passed a separate internal Rust verifier (separate codebase, outward-rounded IEEE-754 `f64` interval arithmetic over wall-aligned linear charts, `15,653,370` boxes, `max_depth = 46`, `0` uncovered, `181m37s` on 6 threads); `selector-verify` remains the sole public coverage checker in this repository.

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
