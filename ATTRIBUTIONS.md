# Attributions & Disclosures

This repository is licensed under the [Apache License, Version 2.0](LICENSE). Below are upstream attributions, frontier data credits, original discoverer credits, and AI-assistance disclosures.

## AI-Assistance Disclosure

The formalizations, computational verifiers, and proof explorations in this repository were developed by Manish Goregaokar with substantial assistance from AI coding agents (Google Gemini models via Antigravity). All formal Lean 4 proofs are checked directly by the Lean 4 kernel with zero `sorry` and zero `native_decide`, and all computational lower-bound certificates are verified by standalone exact-arithmetic Rust checkers with zero floating-point decisions.

## Square Packing (`squares/`)

### Frontier Data & Project Attribution (CC BY 4.0)

Square-packing frontier records, case pages, and seed coordinates referenced in this repository come from:

- **Joshua Levy, the squares project** ([https://github.com/jlevy/squares](https://github.com/jlevy/squares), [https://squaremath.org/frontier.html](https://squaremath.org/frontier.html)), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

### Method Attribution (`n = 57`, `n = 55` & `n = 42` Lower Bounds)

- The 14-ray chiral directional-selector lower-bound method used to prove $s(57) \ge \frac{2027}{256} = 7.91796875$ and $s(55) \ge \frac{997}{128} = 7.7890625$ builds on the directional-selector framework introduced by **Joost de Winter** in [`jlevy/squares#1485`](https://github.com/jlevy/squares/issues/1485) (and prior line-measure / weighted-point methods in [`jlevy/squares#1454`](https://github.com/jlevy/squares/issues/1454)). The prior `n = 55` lower bound $\frac{48649389}{6250000} = 7.78390224$ (`T-440`) is by **Joost de Winter** ([`jlevy/squares#1325`](https://github.com/jlevy/squares/issues/1325)).
- The `n = 57` and `n = 55` witnesses ([`squares/lower/n57/witness.json`](squares/lower/n57/witness.json), [`squares/lower/n55/witness.json`](squares/lower/n55/witness.json)), exact-arithmetic Rust verifier ([`squares/rust/selector-verify/`](squares/rust/selector-verify/)), and Lean 4 abstract soundness theorem ([`Squares/Lower/Selector.lean`](squares/lean/Squares/Lower/Selector.lean)) were produced in this project.
- The 45-mark hexagonal mark-cover branch-and-bound method for $s(42) \ge \frac{69}{10} = 6.90$ relates to the unverified $s(42) \ge 6.95$ mark-cover approach reported by **Bailey** in [`jlevy/squares#1466`](https://github.com/jlevy/squares/issues/1466) (and prior mark-cover / Voronoi branch-and-bound methods in [`jlevy/squares`](https://github.com/jlevy/squares)). Our exact-integer raw-ray Rust verifier ([`squares/rust/mark-cover/`](squares/rust/mark-cover/)), certificate ([`squares/lower/n42/cert_n42_6.90.json`](squares/lower/n42/cert_n42_6.90.json)), and Lean 4 kernel reduction ([`Squares/Cases/N42.lean`](squares/lean/Squares/Cases/N42.lean)) were produced in this project.

### Original Packing Discoverers vs. Formalization Credit (`squares/upper/`)

In accordance with `jlevy/squares` attribution guidelines, original packing discoverers are credited separately from Lean 4 formalization:

| Count(s) | Original Packing Discoverer(s) | Contribution in This Repo |
|---|---|---|
| `n = 536` | Prior verified `{0°, 45°}` record: Francisco Couzo / Kirill Tymchishin ([`squaremath.org/cases/536.html`](https://squaremath.org/cases/536.html)); tighter packing with exact rational certificates queued for Stage 4 replay in [`jlevy/squares#1279`](https://github.com/jlevy/squares/issues/1279) (not yet merged into `verified_upper_bound`) | New verified packing (`23.65659870130244613`) and Lean 4 kernel proof ([`N536.lean`](squares/lean/Squares/Cases/N536.lean)) |
| `n = 54` | David W. Cantrell & Joseph DeVincentis (2005, [`squaremath.org/cases/54.html`](https://squaremath.org/cases/54.html)) | Exact zero-padding $\mathbb{Q}(\sqrt{1+\sqrt{2}})$ Lean 4 kernel formalization ([`N54.lean`](squares/lean/Squares/Cases/N54.lean)) |
| `n = 178` | Erich Friedman & David Ellsworth ([`squaremath.org/cases/178.html`](https://squaremath.org/cases/178.html)) | Exact zero-padding $\mathbb{Q}(\sqrt{1+\sqrt{2}})$ Lean 4 kernel formalization ([`N178.lean`](squares/lean/Squares/Cases/N178.lean)) |
| `n = 101, 122, 124, 145, 148, 173, 197, 200, 226, 290, 291, 294` | Erich Friedman & David Ellsworth ([The Squares Project](https://squaremath.org/frontier.html); see per-count links in [`squares/upper/README.md`](squares/upper/README.md)) | Exact zero-padding $\mathbb{Q}(\sqrt{2})$ Lean 4 kernel formalizations (`Squares/Cases/N*.lean`) |

## Algebraic Graph Theory (`graphs/`)

- **Moore-57** automorphism formalizations build on the Hoffman–Singleton theorem and the modular trace–rank framework of Yawara Ishida (`arXiv:2606.29183`, [yawara/moore-graph-57](https://github.com/yawara/moore-graph-57)), as well as classical work of Aschbacher, Higman, and Makhnev–Paduchikh.
- **Conway-99** automorphism reductions relate to classical work of Makhnev–Minakova, Behbahani–Lam (2011), Crnković–Maksimović, and Cesarz–Woldar (2025).
- **Steiner `S(2, q+1, (q+1)(q²+1))` & `PG(3, q)`** spread-system obstructions build on Hoffman-bound coclique polarity in Moore graphs (Brouwer–Haemers) and classical finite-geometry theory of `PG(3, q)` line spreads, regulus reversal, and partial-spread deficiency (André, Bruck–Bose, Hall, Mesner, and Bruen).
