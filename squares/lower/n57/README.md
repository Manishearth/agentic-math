# Lower Bound for Packing 57 Unit Squares: $s(57) \ge \frac{2027}{256} = 7.91796875$

This directory contains an independently verifiable directional-selector witness certifying the lower bound

$$s(57) \ge \frac{2027}{256} = 7.91796875$$

for the minimum side length $s(n)$ of a square container that can pack $n = 57$ interior-disjoint unit squares.

## Mathematical Method

A **directional selector** is an $\mathbb{R}$-homogeneous functional $q : \mathbb{R}^2 \to \mathbb{R}$. A closed unit square $Q$ *claims* $q$ if for every direction $v \in \mathbb{R}^2$, $q(v)$ lies in the orthogonal shadow $\{p \cdot v : p \in Q\}$. By the Hahn–Banach separation theorem, two disjoint closed unit squares can never claim the same directional selector.

1. **Enlargement & Tilt Reduction**: Suppose $57$ interior-disjoint unit squares fit inside $[0, L']^2$ with $L' < L = \frac{2027}{256}$. Scaling by $L / L' > 1$ and applying a tiny common rotation yields $57$ pairwise disjoint closed unit squares inside $[0, L]^2$, none of which is axis-aligned. By $D_4$ symmetry of $[0, L]^2$, every tile has a $D_4$-equivalent representative with slope $t = \tan\theta \in (0, 1]$ and center $(x, y) \in [R(t), L/2]^2$, where $R(t) = \frac{1+t}{2\sqrt{1+t^2}}$.
2. **14-Ray Parametric Selector Family**: Each segment $i \in \{1, \dots, 991\}$ in `witness.json` defines a 1-parameter family of directional selectors along a horizontal segment $X \in [a_i, b_i]$ at height $h_i$, with piecewise-linear directional shift $f_i(v)$ vanishing on both coordinate axes and linearly interpolated across the 14 rays $(\pm A_k, B_k)$ for $(A_k, B_k) \in \{(8,1), (4,1), (2,1), (1,1), (1,2), (1,4), (1,8)\}$, endowed with non-negative density $w_i$ and replicated over all 8 symmetries of $D_4$.
3. **Exact Counting Inequality**:
   - **Total Mass**: The total measure of the $D_4$-replicated selector family is verified with exact arbitrary-precision rationals (`num-rational::BigRational`):
     $$M = 8 \sum_{i=1}^{991} w_i (b_i - a_i) = \frac{244{,}791{,}572{,}345}{4{,}294{,}967{,}296} \approx 56.994979350129 < 57.$$
     The exact mass margin below $57$ is $\frac{21{,}563{,}527}{4{,}294{,}967{,}296} \approx 0.005020649871$.
   - **Uniform Coverage**: Every unit square $(x, y, t)$ in the $D_4$ fundamental domain $t \in (0, 1]$, $x, y \in [R(t), L/2]$ claims total selector weight $W(x, y, t) \ge 1$.
   - Since disjoint closed tiles claim disjoint sets of selectors, $57$ tiles would require total mass $\ge 57 > M$, a contradiction. Therefore no packing of $57$ unit squares fits in $[0, L']^2$ for any $L' < \frac{2027}{256}$, proving $s(57) \ge \frac{2027}{256}$.

## Witness File (`witness.json`)

- **Schema**: `agentic-math.square-packing.selector-lower-bound.v1`
- **Parameters**: `n = 57`, `side_num = 2027`, `side_den = 256`, `threshold_num = 1`, `threshold_den = 1`, `coord_denom = 512`, `weight_denom = 67108864`, `shift_denom = 128`.
- **Segments**: 991 fundamental-family segments (676 pure point-measure segments with zero shifts, and 315 segments with non-zero 14-ray shifts).

## Independent Zero-Trust Verification

The standalone Rust verifier crate at [`../../rust/selector-verify/`](../../rust/selector-verify/) verifies both the exact `BigRational` mass inequality and the complete 3D coverage condition using pure `i128` fixed-point arithmetic (`SCALE = 2^40 = 1_099_511_627_776`) with exact integer square roots (`isqrt_floor`, `isqrt_ceil`), sound `div_floor`/`div_ceil` rounding, exact 2nd-derivative concavity penalties, and Step 6 near-critical affine charts on $(0, 1/128]$ (zero floating-point decisions in any bound).

### Running the Verifier

From `squares/rust/selector-verify/`:

```bash
# Run unit and soundness tests (including positive and negative synthetic proofs)
cargo test --release

# Independently verify the n = 57 lower-bound witness
cargo run --release -- verify ../../lower/n57/witness.json
```

### Verified Run Output

```text
=== Directional-Selector Square-Packing Lower-Bound Verifier ===
Witness file : f:\dev\agentic-math\squares\lower\n57\witness.json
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
  [PASS] Slab 0 (Step 6): (0, 1/128]          | roots:  110224 | verified:    131857 | pruned:      0 | max_depth: 17 | uncovered:  0 | 1.759s
  [PASS] Slab 1a (Regular): (1/128, 1/64]     | roots:     100 | verified:    145954 | pruned:      0 | max_depth: 30 | uncovered:  0 | 9.147s
  [PASS] Slab 1b (Regular): (1/64, 1/32]      | roots:     100 | verified:    108081 | pruned:      0 | max_depth: 31 | uncovered:  0 | 8.132s
  [PASS] Slab 1c (Regular): (1/32, 1/16]      | roots:     100 | verified:     78051 | pruned:      0 | max_depth: 33 | uncovered:  0 | 4.653s
  [PASS] Slab 1d (Regular): (1/16, 1/8]       | roots:     100 | verified:     61787 | pruned:      0 | max_depth: 31 | uncovered:  0 | 4.010s
  [PASS] Slab 2  (Regular): (1/8, 1/4]        | roots:     100 | verified:     62996 | pruned:      0 | max_depth: 25 | uncovered:  0 | 4.634s
  [PASS] Slab 3  (Regular): (1/4, 1/2]        | roots:     100 | verified:     65301 | pruned:      0 | max_depth: 28 | uncovered:  0 | 5.120s
  [PASS] Slab 4  (Regular): (1/2, 1]          | roots:     100 | verified:     72196 | pruned:      0 | max_depth: 30 | uncovered:  0 | 5.449s

Summary:
  Total verified boxes : 726223
  Total pruned boxes   : 0
  Global max B&B depth : 33
  Total uncovered boxes: 0
  Wall-clock runtime   : 42.909s

VERDICT: VERIFIED — s(57) >= 2027/256 (7.917968750000) holds with 0 uncovered boxes.
```
