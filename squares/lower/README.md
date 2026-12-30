# Square-Packing Lower Bounds (`squares/lower`)

Independently verified lower-bound certificates ($s(n) \ge L$) proving that $n$ interior-disjoint unit squares cannot fit inside a square smaller than $[0, L]^2$.

## Verified Results

| $n$ | Certified Bound | Prior Frontier | Method | Verification | Directory |
|---:|---|---|---|---|---|
| **57** | $s(57) \ge \dfrac{2027}{256} = 7.91796875$ | `7.914` (`+0.00397` over both VLB & RLB) | 14-ray chiral directional-selector measure (`991` segments) | Independent exact `BigRational` + `i128` (`2^-40`) 3D B&B (`726,223` boxes, `0` uncovered, `42.9s`) | [`n57/`](n57/) |

*(Mark-cover branch-and-bound lower bound for `n = 42` is being added next.)*

## Verifiers

See [`../rust/README.md`](../rust/README.md) for building and running the independent Rust verifiers.
