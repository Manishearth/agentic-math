# Square Packing (`squares/`)

Verified upper and lower bounds for the unit-square-in-a-square packing problem: finding $s(n)$, the minimum side length $L$ of a square $[0, L]^2$ that can contain $n$ interior-disjoint unit squares.

## Directory

- [`lean/`](lean/) — Kernel-only Lean 4 (`v4.37.0`) formalizations (zero `sorry`, zero `native_decide`, standard axioms only).
- [`upper/`](upper/) — Upper-bound packing witnesses, emitter script, and table of all 15 Lean-verified upper bounds.
- [`lower/`](lower/) — Independently verified lower-bound witnesses and certificates.
- [`rust/`](rust/) — Zero-trust exact-arithmetic Rust verifiers and provers.

## Findings Summary

### Verified Lower Bounds (`s(n) >= L`)

| Target | Certified Bound | Verification | Details |
|---|---|---|---|
| **$n = 57$** | $s(57) \ge \dfrac{2027}{256} = 7.91796875$ (`+0.00397` over `7.914`) | Independent exact `BigRational` + `i128` (`2^-40`) 3D B&B (`726,223` boxes, `0` uncovered, `42.9s`) | 991-segment 14-ray directional-selector measure; [`lower/n57/`](lower/n57/), [`rust/selector-verify/`](rust/selector-verify/) |

### Verified Upper Bounds (`s(n) <= L`)

| Target | Certified Bound | Verification | Details |
|---|---|---|---|
| **$n = 536$** | $s(536) \le \frac{2365659870130244613}{10^{17}}$ (`23.65659870130244613`) | Lean 4 kernel (`by decide`, `Interval` + sweep-line SAT) | Beats $18 + 4\sqrt{2}$ verified UB by `2.555e-4`; [`N536.lean`](lean/Squares/Cases/N536.lean), [`upper/README.md`](upper/README.md) |
| **$n = 54, 178$** | $s(54) \le 7 - \frac{\sqrt{2}}{2} + \sqrt{1+\sqrt{2}}$, $s(178) \le 13 - \frac{\sqrt{2}}{2} + \sqrt{1+\sqrt{2}}$ | Lean 4 kernel (`by decide`, exact $\mathbb{Q}(\sqrt{1+\sqrt{2}})$) | Exact zero-padding proofs; [`N54.lean`](lean/Squares/Cases/N54.lean), [`N178.lean`](lean/Squares/Cases/N178.lean) |
| **12 counts in `101..294`** | Exact $k + \frac{5}{2}\sqrt{2}$ and $k + 4\sqrt{2}$ (`n = 101, 122, 124, 145, 148, 173, 197, 200, 226, 290, 291, 294`) | Lean 4 kernel (`by decide`, exact $\mathbb{Q}(\sqrt{2})$) | Exact zero-padding proofs; [`upper/README.md`](upper/README.md) |
