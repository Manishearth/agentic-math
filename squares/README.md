# Square Packing (`squares/`)

Verified upper and lower bounds for the unit-square-in-a-square packing problem: finding $s(n)$, the minimum side length $L$ of a square $[0, L]^2$ that can contain $n$ interior-disjoint unit squares. Prior frontier bounds link directly to [The Squares Project](https://squaremath.org/frontier.html) case records.

## Directory

- [`lean/`](lean/) — Kernel-only Lean 4 (`v4.37.0`) formalizations (zero `sorry`, zero `native_decide`, standard axioms only; audit via [`Squares/Verify.lean`](lean/Squares/Verify.lean)).
- [`upper/`](upper/) — Upper-bound packing witnesses, emitter script, and table of all 15 Lean-verified upper bounds.
- [`lower/`](lower/) — Independently verified lower-bound witnesses and certificates.
- [`rust/`](rust/) — Zero-trust exact-arithmetic Rust verifiers and provers.
- [`../ATTRIBUTIONS.md`](../ATTRIBUTIONS.md) — Upstream attributions (CC BY 4.0 frontier credits, original packing discoverers, method credits, and AI-assistance disclosure).

## Findings Summary

### Verified Lower Bounds (`s(n) >= L`)

| Target | Our Bound | Prior Art | Verification | Details |
|---|---|---|---|---|
| **$n = 57$** | $s(57) \ge \dfrac{2027}{256} = 7.91796875$ | [`7.914`](https://squaremath.org/cases/57.html) | Independent exact `BigRational` + `i128` (`2^-40`) 3D B&B (`726,223` boxes, `0` uncovered, `42.9s`) | 991-segment 14-ray directional-selector measure (method via [`jlevy/squares#1485`](https://github.com/jlevy/squares/issues/1485)); [`lower/n57/`](lower/n57/), [`rust/selector-verify/`](rust/selector-verify/) |
| **$n = 55$** | $s(55) \ge \dfrac{997}{128} = 7.7890625$ | [`7.78390224`](https://squaremath.org/cases/55.html) | Independent exact `BigRational` + `i128` (`2^-40`) 3D B&B (`580,766` boxes, `0` uncovered) | 828-segment 14-ray directional-selector measure (method via [`jlevy/squares#1485`](https://github.com/jlevy/squares/issues/1485)); [`lower/n55/`](lower/n55/), [`rust/selector-verify/`](rust/selector-verify/) |
| **$n = 42$** | $s(42) \ge \dfrac{69}{10} = 6.90$ | [verified](https://squaremath.org/cases/42.html) (`6.875`), [unverified](https://github.com/jlevy/squares/issues/1466) (`6.95`) | Lean 4 kernel Parts 1 & 2 + reduction ([`N42.lean`](lean/Squares/Cases/N42.lean)) + independent exact-integer raw-ray Rust replay (`3,611` cores / `16,447` leaves, `0` errors) | 45-mark $V_4$-symmetric hex mark-cover B&B (`+0.025` over verified LB, generated from scratch in `12m 50s`); [`lower/n42/`](lower/n42/), [`rust/mark-cover/`](rust/mark-cover/) |

### Verified Upper Bounds (`s(n) <= L`)

| Target | Our Bound | Prior Art | Verification | Details |
|---|---|---|---|---|
| **$n = 536$** | $s(536) \le \dfrac{2365659870130244613}{10^{17}}$ (`23.65659870130244613`) | [verified](https://squaremath.org/cases/536.html) (`23.65685424`), [queued exact cert](https://github.com/jlevy/squares/issues/1279) (`23.656524965361`) | Lean 4 kernel (`by decide`, `Interval` + sweep-line SAT) | Beats verified UB by `2.555e-4`; [`N536.lean`](lean/Squares/Cases/N536.lean), [`upper/README.md`](upper/README.md) |
| **$n = 54, 178$** | $s(54) \le 7 - \frac{\sqrt{2}}{2} + \sqrt{1+\sqrt{2}}$, $s(178) \le 13 - \frac{\sqrt{2}}{2} + \sqrt{1+\sqrt{2}}$ | [`7.84666719284349`](https://squaremath.org/cases/54.html), [`13.84666719284349`](https://squaremath.org/cases/178.html) (same number, rational-padded) | Lean 4 kernel (`by decide`, exact $\mathbb{Q}(\sqrt{1+\sqrt{2}})$) | Exact zero-padding proofs; [`N54.lean`](lean/Squares/Cases/N54.lean), [`N178.lean`](lean/Squares/Cases/N178.lean) |
| **12 counts in `101..294`** | Exact $k + \frac{5}{2}\sqrt{2}$ and $k + 4\sqrt{2}$ (`n = 101, 122, 124, 145, 148, 173, 197, 200, 226, 290, 291, 294`) | [frontier](https://squaremath.org/frontier.html) (same number, rational-padded; per-count links in [`upper/README.md`](upper/README.md)) | Lean 4 kernel (`by decide`, exact $\mathbb{Q}(\sqrt{2})$) | Exact zero-padding proofs; [`upper/README.md`](upper/README.md) |
