# Lean 4 Formalizations (`graphs/lean`)

Kernel-only Lean 4 formal proofs for search-space reductions on the **Moore-57**, **Conway-99**, and **Steiner `S(2, q+1, (q+1)(q²+1))` / `PG(3, q)`** problems.

- **Toolchain:** `leanprover/lean4:v4.37.0` + `mathlib4` (standalone Mathlib dependency; no external theorem libraries required)
- **Verification discipline:** Zero `sorry`, zero `native_decide`, zero custom axioms, zero `unsafe`/`implemented_by`/`extern`. All theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Building

```bash
cd graphs/lean
lake exe cache get
lake build Graphs
```

## Module Map

### Steiner `S(2, q+1, (q+1)(q²+1))` & `PG(3, q)` Spread Systems (`Graphs/Steiner/`)

- [`Spectral.lean`](Graphs/Steiner/Spectral.lean) — Universal spectral obstruction for Moore spread systems (`skewMat_sq_eq`, explicit rational spectral idempotents, `steiner_moore_dvd_15`, and `steiner_moore_q_eq_2_or_7`: only $q \in \{2, 7\}$ survive).
- [`Deficiency.lean`](Graphs/Steiner/Deficiency.lean) — Abstract finite projective 3-space `PG3 q`, the **Deficiency-1 Line Lemma** (`deficiency_one_line_lemma`), **Theorem A1** (`plane_switch_no_spread_moved`, `plane_switch_no_spreads_of_no_fixed` killing 1-plane-switched non-$PG(3, q)$ designs at depth 0), and **Theorem C** (`cosetSpread_50_isValid`, `cosetSpread_50_neg_isValid` proving all 128 Singer-cycle negation-switched $S(2, 8, 400)$ designs admit coset spreads).
- [`PG3qClosure.lean`](Graphs/Steiner/PG3qClosure.lean) — General-$q$ computer-free impossibilities for regular-core Moore spread systems: Case-2 Hall ($q \ge 4$), $U_{p_0}$ $k = 2$ ($q \ge 6$), $b_{r_0} = q + 1$ ($2k < q$), Case A regular ($q \ge 4$), Case A Subcase `(1a)` Hall ($q \ge 6$), Case B all Hall (odd $q \ge 7$, plus `conic_polar_inter_le_two`), and **Unique Regular Base** at reversal distance $\le 3$ (`unique_regular_base_dist_le_3` for $q \ge 7$).
