# Lower Bound for Packing 55 Unit Squares: $s(55) \ge \frac{997}{128} = 7.7890625$

This directory contains an independently verifiable directional-selector witness certifying the lower bound

$$s(55) \ge \frac{997}{128} = 7.7890625$$

for the minimum side length $s(n)$ of a square container that can pack $n = 55$ interior-disjoint unit squares (strictly improving both `reported_lower_bound` and `verified_lower_bound` from [`48649389/6250000 = 7.78390224`](https://squaremath.org/cases/55.html), Joost de Winter `#1325` / `T-440`, by `+258013/50000000 = +0.00516026`).

## Mathematical Method & Lean ↔ Rust Trust Boundary

Uses the same 14-ray chiral directional-selector framework (introduced by Joost de Winter in [`jlevy/squares#1485`](https://github.com/jlevy/squares/issues/1485)) and proof architecture as [`../n57/`](../n57/):

1. **Formal Lean 4 Abstract Reduction ([`Squares/Lower/Selector.lean`](../../lean/Squares/Lower/Selector.lean)):** The Lean 4 kernel theorem `Squares.Lower.selectorMeasure_no_packing_lt` (zero `sorry`, zero `native_decide`, standard axioms only) proves that if a finite list of weighted directional-selector segments has $D_4$-symmetrized mass $M < n\theta$ and every strictly tilted unit square in $[R(t), L/2]^2 \times (0, 1]$ claims weight $\ge \theta$, then `NoPacking n L'` for every $0 < L' < L$.
2. **Exact-Arithmetic Rust Certificate Verification ([`../../rust/selector-verify/`](../../rust/selector-verify/)):** The exact `BigRational` total-mass check, concrete 14-ray evaluation, curvature penalties, Step 6 near-critical affine charts on $(0, 1/128]$, and exhaustive 3D adaptive 8-corner concave B&B coverage (`580,766` boxes) are verified by `selector-verify` with `overflow-checks = true` in release mode and zero floating-point decisions in any bound.
   - See **[`../n57/PROOF.md`](../n57/PROOF.md)** for the self-contained Steps 1–7 mathematical derivations and math-to-code audit map (identical verifier code and formulas).
   - See **[`SHA256SUMS`](SHA256SUMS)** for SHA-256 digests of `witness.json` and all verifier source files.

### Exact Mass Margin

$$M = 8 \sum_{i=1}^{828} w_i (b_i - a_i) = \frac{118{,}104{,}096{,}225}{2{,}147{,}483{,}648} \approx 54.996505484451 < 55,$$

with exact margin $55 - M = \frac{7{,}504{,}415}{2{,}147{,}483{,}648} \approx 0.003494515549$.

## Witness File (`witness.json`)

- **Schema**: `agentic-math.square-packing.selector-lower-bound.v1`
- **Parameters**: `n = 55`, `side_num = 997`, `side_den = 128`, `threshold_num = 1`, `threshold_den = 1`, `coord_denom = 256`, `weight_denom = 67108864`, `shift_denom = 128`.
- **Segments**: 828 fundamental-family segments (443 zero-shift line-measure segments and 385 chiral segments with non-zero 14-ray shifts).

## Running the Verifier

From the repository root:

```bash
sha256sum -c squares/lower/n55/SHA256SUMS
cd squares/rust/selector-verify
cargo test --release
cargo run --release -- verify ../../lower/n55/witness.json
```

### Verified Run Output (Release with `overflow-checks = true`, `RAYON_NUM_THREADS=4`)

```text
=== Directional-Selector Square-Packing Lower-Bound Verifier ===
Witness file : ../../lower/n55/witness.json
Target claim : s(55) >= 997/128 (7.789062500000)
Max B&B depth: 48
Fixed-point  : exact i128, SCALE = 2^40 = 1099511627776

[1/2] Exact BigRational Mass Check: PASS
  Segments        : 828 total (385 with non-zero 14-ray shifts)
  Threshold       : 1 (1.000000000000)
  Exact total mass: 118104096225/2147483648 (54.996505484451)
  Target n*theta  : 55 (55.000000000000)
  Exact margin    : 7504415/2147483648 (0.003494515549)

[2/2] Exact 3D Adaptive 8-Corner Concave B&B Verification:
  [PASS] Slab 0 (Step 6): (0, 1/128]          | roots:   94864 | verified:    108309 | pruned:      0 | max_depth: 19 | uncovered:  0 | 38.817s
  [PASS] Slab 1a (Regular): (1/128, 1/64]     | roots:     100 | verified:     91298 | pruned:      0 | max_depth: 33 | uncovered:  0 | 109.855s
  [PASS] Slab 1b (Regular): (1/64, 1/32]      | roots:     100 | verified:     73918 | pruned:      0 | max_depth: 40 | uncovered:  0 | 113.133s
  [PASS] Slab 1c (Regular): (1/32, 1/16]      | roots:     100 | verified:     70602 | pruned:      0 | max_depth: 36 | uncovered:  0 | 87.386s
  [PASS] Slab 1d (Regular): (1/16, 1/8]       | roots:     100 | verified:     52346 | pruned:      0 | max_depth: 32 | uncovered:  0 | 88.038s
  [PASS] Slab 2  (Regular): (1/8, 1/4]        | roots:     100 | verified:     37196 | pruned:      0 | max_depth: 28 | uncovered:  0 | 57.327s
  [PASS] Slab 3  (Regular): (1/4, 1/2]        | roots:     100 | verified:     58396 | pruned:      0 | max_depth: 28 | uncovered:  0 | 84.302s
  [PASS] Slab 4  (Regular): (1/2, 1]          | roots:     100 | verified:     88701 | pruned:      0 | max_depth: 31 | uncovered:  0 | 116.210s

Summary:
  Total verified boxes : 580766
  Total pruned boxes   : 0
  Global max B&B depth : 40
  Total uncovered boxes: 0
  Wall-clock runtime   : 695.084s

VERDICT: VERIFIED — s(55) >= 997/128 (7.789062500000) holds with 0 uncovered boxes.
```
