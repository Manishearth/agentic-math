# Square-Packing Lower Bounds (`squares/lower`)

Independently verified lower-bound certificates ($s(n) \ge L$) proving that $n$ interior-disjoint unit squares cannot fit inside a square smaller than $[0, L]^2$.

## Verified Results

| $n$ | Our Certified Bound | Prior Art | Method | Verification | Directory |
|---:|---|---|---|---|---|
| **57** | $s(57) \ge \dfrac{2027}{256} = 7.91796875$ | [`7.914`](https://squaremath.org/cases/57.html) | 14-ray chiral directional-selector measure (`991` segments; method via [`jlevy/squares#1485`](https://github.com/jlevy/squares/issues/1485)) | Independent exact `BigRational` + `i128` (`2^-40`) 3D B&B (`726,223` boxes, `0` uncovered, `42.9s`) + Lean 4 abstract soundness ([`Selector.lean`](../lean/Squares/Lower/Selector.lean)) | [`n57/`](n57/) |
| **55** | $s(55) \ge \dfrac{997}{128} = 7.7890625$ | [`7.78390224`](https://squaremath.org/cases/55.html) | 14-ray chiral directional-selector measure (`828` segments; method via [`jlevy/squares#1485`](https://github.com/jlevy/squares/issues/1485)) | Independent exact `BigRational` + `i128` (`2^-40`) 3D B&B (`580,766` boxes, `0` uncovered) + Lean 4 abstract soundness ([`Selector.lean`](../lean/Squares/Lower/Selector.lean)) | [`n55/`](n55/) |
| **42** | $s(42) \ge \dfrac{69}{10} = 6.90$ | [verified](https://squaremath.org/cases/42.html) (`6.875`), [unverified](https://github.com/jlevy/squares/issues/1466) (`6.95`) | 45-mark $V_4$-symmetric hex mark-cover B&B (`3,611` canonical C4-Voronoi cores / `16,447` leaves; generated from scratch in `12m 50s`) | Lean 4 kernel Parts 1 & 2 + reduction ([`N42.lean`](../lean/Squares/Cases/N42.lean)) + independent exact-integer raw-ray Rust replay (`0` errors, `840.7s`) | [`n42/`](n42/) |

## Verifiers

See [`../rust/README.md`](../rust/README.md) for building and running the independent Rust verifiers.
