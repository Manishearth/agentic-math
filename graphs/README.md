# Algebraic Graph Theory (`graphs/`)

Formal Lean 4 search-space reductions for open problems in algebraic graph theory:

- **Moore-57** — Existence of a Moore graph of degree 57 and girth 5 (`srg(3250, 57, 0, 1)`).
- **Conway-99** — Existence of Conway's 99-graph (`srg(99, 14, 1, 2)`).
- **Steiner `S(2, q+1, (q+1)(q²+1))` & `PG(3, q)`** — Moore spread systems associated with Hoffman-bound cocliques (`400`-cocliques in Moore-57 at $q = 7$).

## Directory

- [`lean/`](lean/) — Kernel-only Lean 4 (`v4.37.0`) formalizations (Mathlib only; zero `sorry`, zero `native_decide`, standard axioms only).

## Findings Summary

### Steiner `S(2, q+1, (q+1)(q²+1))` & `PG(3, q)` Spread Systems

| Result | Scope / Obstruction | Verification | Lean 4 Module |
|---|---|---|---|
| **Universal spectral obstruction** | Any Moore spread system on $S(2, q+1, (q+1)(q^2+1))$ forces $(2q + 1) \mid 15 \implies q \in \{2, 7\}$ | Lean 4 kernel (`steiner_moore_q_eq_2_or_7`) | [`Spectral.lean`](lean/Graphs/Steiner/Spectral.lean) |
| **Deficiency-1 & 1-plane switch obstruction** | Removing $q^2$ skew lines of $PG(3, q)$ leaves a genuine line; every non-collineation 1-plane switch puts moved blocks in `0` spreads (`0` spreads total if no line of $\pi_0$ is preserved) | Lean 4 kernel (`deficiency_one_line_lemma`, `plane_switch_no_spread_moved`) | [`Deficiency.lean`](lean/Graphs/Steiner/Deficiency.lean) |
| **Singer-cycle coset spreads (`S(2, 8, 400)`)** | Every Singer-cycle negation-switched $S(2, 8, 400)$ design (`128` masks) escapes depth-0 death via explicit 50-block coset spreads | Lean 4 kernel (`cosetSpread_50_isValid`, `cosetSpread_50_neg_isValid`) | [`Deficiency.lean`](lean/Graphs/Steiner/Deficiency.lean) |
| **General-$q$ regular-core `PG(3, q)` closures** | Impossibility of Case A regular ($q \ge 4$), Case A `(1a)` Hall ($q \ge 6$), Case B all Hall (odd $q \ge 7$), Case-2 Hall ($q \ge 4$), $U_{p_0}$ $k = 2$ ($q \ge 6$), $b_{r_0} = q+1$ ($2k < q$), plus unique regular base at distance $\le 3$ ($q \ge 7$) | Lean 4 kernel (`caseA_regular_impossible`, `caseB_all_hall_impossible`, `unique_regular_base_dist_le_3`, …) | [`PG3qClosure.lean`](lean/Graphs/Steiner/PG3qClosure.lean) |

*(Moore-57 and Conway-99 Lean 4 reduction suites are being added next.)*
