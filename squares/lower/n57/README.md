# Lower Bound for Packing 57 Unit Squares: $s(57) \ge \frac{2027}{256} = 7.91796875$

This directory contains an independently verifiable directional-selector witness certifying the lower bound

$$s(57) \ge \frac{2027}{256} = 7.91796875$$

for the minimum side length $s(n)$ of a square container that can pack $n = 57$ interior-disjoint unit squares (strictly improving the prior verified bound [`7.914`](https://squaremath.org/cases/57.html) by `+0.00396875`).

## Mathematical Method & Lean ↔ Rust Trust Boundary

A **directional selector** is an $\mathbb{R}$-homogeneous functional $q : \mathbb{R}^2 \to \mathbb{R}$. A closed unit square $Q$ *claims* $q$ if for every direction $v \in \mathbb{R}^2$, $q(v)$ lies in the orthogonal shadow $\{p \cdot v : p \in Q\}$. By the Hahn–Banach separation theorem, two disjoint closed unit squares can never claim the same directional selector (following the 14-ray directional-selector framework introduced by Joost de Winter in [`jlevy/squares#1485`](https://github.com/jlevy/squares/issues/1485)).

1. **Formal Lean 4 Abstract Reduction ([`Squares/Lower/Selector.lean`](../../lean/Squares/Lower/Selector.lean)):** The Lean 4 kernel theorem `Squares.Lower.selectorMeasure_no_packing_lt` (zero `sorry`, zero `native_decide`, standard axioms only) formally proves that if $n$ interior-disjoint unit squares fit in $[0, L']^2$ with $0 < L' < L$, then enlargement + small tilt produces $n$ pairwise closed-disjoint strictly tilted unit squares in $[0, L]^2$, Hahn–Banach ensures disjoint claim sets, $D_4$ symmetry reduces coverage to the fundamental domain $t = \tan\theta \in (0, 1]$, $(x, y) \in [R(t), L/2]^2$, and $M < n\theta$ combined with uniform coverage $W(x, y, t) \ge \theta$ yields `NoPacking n L'`.
2. **Exact-Arithmetic Rust Certificate Verification ([`../../rust/selector-verify/`](../../rust/selector-verify/)):** The concrete 14-ray piecewise-linear shift evaluation, exact `BigRational` total-mass check, curvature penalties, Step 6 near-critical affine charts on $(0, 1/128]$, and exhaustive 3D adaptive 8-corner concave B&B coverage (`726,223` boxes) are verified by the standalone Rust crate `selector-verify` with `overflow-checks = true` in release mode and zero floating-point decisions in any bound.
   - See **[`PROOF.md`](PROOF.md)** for the line-by-line math-to-code audit map of every constant and formula.
   - See **[`SHA256SUMS`](SHA256SUMS)** for SHA-256 digests of `witness.json` and all verifier source files.
3. **Second Independent Internal Rust Cross-Check:** The same `witness.json` was independently replayed by a separate internal Rust checker (sharing no code with `selector-verify`) using exact `BigRational` mass verification plus outward-rounded IEEE-754 `f64` interval arithmetic over wall-aligned linear charts with interval-enclosed 2nd-derivative curvature bounds. That replay passed with `15,653,370` verified boxes (`260,033` Step-6 + `15,393,337` Step-5, `max_depth = 46`, `0` uncovered, `0` errors, `181m37s` on 6 threads). Only `selector-verify` is published in this repository.

### Exact Mass Margin

$$M = 8 \sum_{i=1}^{991} w_i (b_i - a_i) = \frac{244{,}791{,}572{,}345}{4{,}294{,}967{,}296} \approx 56.994979350129 < 57,$$

with exact margin $57 - M = \frac{21{,}563{,}527}{4{,}294{,}967{,}296} \approx 0.005020649871$.

## Witness File (`witness.json`)

- **Schema**: `agentic-math.square-packing.selector-lower-bound.v1`
- **Parameters**: `n = 57`, `side_num = 2027`, `side_den = 256`, `threshold_num = 1`, `threshold_den = 1`, `coord_denom = 512`, `weight_denom = 67108864`, `shift_denom = 128`.
- **Segments**: 991 fundamental-family segments (676 zero-shift line-measure segments and 315 chiral segments with non-zero 14-ray shifts).

## Running the Verifier

From the repository root:

```bash
sha256sum -c squares/lower/n57/SHA256SUMS
cd squares/rust/selector-verify
cargo test --release
cargo run --release -- verify ../../lower/n57/witness.json
```

### Verified Run Output (Release with `overflow-checks = true`)

```text
=== Directional-Selector Square-Packing Lower-Bound Verifier ===
Witness file : ../../lower/n57/witness.json
Target claim : s(57) >= 2027/256 (7.917968750000)
Max B&B depth: 48
Fixed-point  : exact i128, SCALE = 2^40 = 1099511627776

[1/2] Exact BigRational Mass Check: PASS
  Segments        : 991 total (315 with non-zero 14-ray shifts)
  Threshold       : 1 (1.000000000000)
  Exact total mass: 244791572345/4294967296 (56.994979350129)
  Target n*theta  : 57 (57.000000000000)
  Exact margin    : 21563527/4294967296 (0.005020649871)

[2/2] Exact 3D Adaptive 8-Corner Concave B&B Verification:
  [PASS] Slab 0 (Step 6): (0, 1/128]          | roots:  110224 | verified:    131857 | pruned:      0 | max_depth: 17 | uncovered:  0
  [PASS] Slab 1a (Regular): (1/128, 1/64]     | roots:     100 | verified:    145954 | pruned:      0 | max_depth: 30 | uncovered:  0
  [PASS] Slab 1b (Regular): (1/64, 1/32]      | roots:     100 | verified:    108081 | pruned:      0 | max_depth: 31 | uncovered:  0
  [PASS] Slab 1c (Regular): (1/32, 1/16]      | roots:     100 | verified:     78051 | pruned:      0 | max_depth: 33 | uncovered:  0
  [PASS] Slab 1d (Regular): (1/16, 1/8]       | roots:     100 | verified:     61787 | pruned:      0 | max_depth: 31 | uncovered:  0
  [PASS] Slab 2  (Regular): (1/8, 1/4]        | roots:     100 | verified:     62996 | pruned:      0 | max_depth: 25 | uncovered:  0
  [PASS] Slab 3  (Regular): (1/4, 1/2]        | roots:     100 | verified:     65301 | pruned:      0 | max_depth: 28 | uncovered:  0
  [PASS] Slab 4  (Regular): (1/2, 1]          | roots:     100 | verified:     72196 | pruned:      0 | max_depth: 30 | uncovered:  0

Summary:
  Total verified boxes : 726223
  Total pruned boxes   : 0
  Global max B&B depth : 33
  Total uncovered boxes: 0

VERDICT: VERIFIED — s(57) >= 2027/256 (7.917968750000) holds with 0 uncovered boxes.
```
