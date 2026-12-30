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

### Conway-99: `srg(99, 14, 1, 2)` (`Graphs/Conway99/`)

- [`Basic.lean`](Graphs/Conway99/Basic.lean) — Conway-family classification over $\mathbb{Q}$ (`conway_family_params`: $2|V| = k^2 + 2$ and $k \in \{4, 14, 22, 112, 994\}$), explicit rational spectral projections $E_3, E_{-4}, E_{14}$, and $7 \mid (4a_0 + a_1 - 18)$ for order-2 and order-3 automorphisms (`dvd_seven_of_order_two`, `dvd_seven_of_order_three`).
- [`Involution.lean`](Graphs/Conway99/Involution.lean) — Elementary triangle-counting classification of Conway-99 involutions (`conway99_involution_unique`: $a_0 = 1$, $a_1 = 14$, $\operatorname{Fix}(t) \cong K_1$, $\operatorname{tr}(T_t E_3) = \operatorname{tr}(T_t E_{-4}) = 0$, $|\Gamma_2| = 84$, $21$ disjoint $C_4$-blocks).
- [`L23Structure.lean`](Graphs/Conway99/L23Structure.lean) — Tight-subgraph theorem (`tight_subgraph_eq_one`: $|N(u) \cap H| = 1$ for every $u \notin H \cong L_2(3)$), equitable 9-cell partition of $W = V \setminus H$, intersection law ($|H_1 \cap H_2| \in \{0, 1, 3\}$), outer graph matrix identity $A_W^2 + A_W - 12I = 2J - B_H$, exact `180` rainbow triangles (`card_outerTriangles`, `rainbow_triangle_type_equations`), and $P_3 \sqcup K_1$ local bounds.
- [`L23Order3.lean`](Graphs/Conway99/L23Order3.lean) — Uniqueness of `srg(9, 4, 1, 2)` $\cong L_2(3)$, order-3 automorphism classification (`3A`/`3B`), and **`conway99_order3_stabilizing_L23_fixed_point_free`**: every nontrivial order-3 automorphism stabilizing an induced $L_2(3)$ is fixed-point-free on all 99 vertices, unconditionally eliminating $p = 3$ Case 2 ($\operatorname{Fix} \cong K_3$) stabilizing an $L_2(3)$.
- [`L23Involution.lean`](Graphs/Conway99/L23Involution.lean) — Canonical involution frame, exact bijection `involution_stabilized_L23_iff` between $t$-stabilized $L_2(3)$ subgraphs and pairs $i < j \in \operatorname{Fin} 7$ with $q_2(S_{ij}) = O_{ij}$, tight-subgraph clause soundness, and $K_7$ Turán bound `k7_turan_universal_avoid_P3` ($\le 9$ edges).
- [`PrismPhase.lean`](Graphs/Conway99/PrismPhase.lean) — Exact 16-class $P_3 \sqcup K_1$ adjacency-signature formulas on `SimpleGraph V` plus explicit $8 \times 8$ rational verification of the $(k - 4)(k - 16)/2$ phase transition (`conway99_unique_negative_phase`: $k = 14$ is the unique feasible Conway-family SRG in the negative phase).

### Steiner `S(2, q+1, (q+1)(q²+1))` & `PG(3, q)` Spread Systems (`Graphs/Steiner/`)

- [`Spectral.lean`](Graphs/Steiner/Spectral.lean) — Universal spectral obstruction for Moore spread systems (`skewMat_sq_eq`, explicit rational spectral idempotents, `steiner_moore_dvd_15`, and `steiner_moore_q_eq_2_or_7`: only $q \in \{2, 7\}$ survive).
- [`Deficiency.lean`](Graphs/Steiner/Deficiency.lean) — Abstract finite projective 3-space `PG3 q`, the **Deficiency-1 Line Lemma** (`deficiency_one_line_lemma`), **Theorem A1** (`plane_switch_no_spread_moved`, `plane_switch_no_spreads_of_no_fixed` killing 1-plane-switched non-$PG(3, q)$ designs at depth 0), and **Theorem C** (`cosetSpread_50_isValid`, `cosetSpread_50_neg_isValid` proving all 128 Singer-cycle negation-switched $S(2, 8, 400)$ designs admit coset spreads).
- [`PG3qClosure.lean`](Graphs/Steiner/PG3qClosure.lean) — General-$q$ computer-free impossibilities for regular-core Moore spread systems: Case-2 Hall ($q \ge 4$), $U_{p_0}$ $k = 2$ ($q \ge 6$), $b_{r_0} = q + 1$ ($2k < q$), Case A regular ($q \ge 4$), Case A Subcase `(1a)` Hall ($q \ge 6$), Case B all Hall (odd $q \ge 7$, plus `conic_polar_inter_le_two`), and **Unique Regular Base** at reversal distance $\le 3$ (`unique_regular_base_dist_le_3` for $q \ge 7$).
