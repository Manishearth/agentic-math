# Algebraic Graph Theory (`graphs/`)

Formal Lean 4 search-space reductions for open problems in algebraic graph theory:

- **Moore-57** — Existence of a Moore graph of degree 57 and girth 5 (`srg(3250, 57, 0, 1)`).
- **Conway-99** — Existence of Conway's 99-graph (`srg(99, 14, 1, 2)`).
- **Steiner `S(2, q+1, (q+1)(q²+1))` & `PG(3, q)`** — Moore spread systems associated with Hoffman-bound cocliques (`400`-cocliques in Moore-57 at $q = 7$).

## Directory

- [`lean/`](lean/) — Kernel-only Lean 4 (`v4.37.0`) formalizations (Mathlib only; zero `sorry`, zero `native_decide`, standard axioms only).

## Findings Summary

### Conway-99 (`srg(99, 14, 1, 2)`)

| Result | Scope / Obstruction | Verification | Lean 4 Module |
|---|---|---|---|
| **Conway family & spectral divisibility** | Pure-$\mathbb{Q}$ classification $k \in \{4, 14, 22, 112, 994\}$; explicit $E_3, E_{-4}, E_{14}$ and $7 \mid (4a_0 + a_1 - 18)$ for order $2, 3$ | Lean 4 kernel (`conway_family_params`, `dvd_seven_of_order_two`, `dvd_seven_of_order_three`) | [`Basic.lean`](lean/Graphs/Conway99/Basic.lean) |
| **Order-2 involution classification** | Unique involution profile: $a_0 = 1$, $a_1 = 14$, $\operatorname{Fix}(t) \cong K_1$, $\operatorname{tr}(T_t E_3) = 0$, $21$ disjoint $C_4$-blocks in $\Gamma_2$ | Lean 4 kernel (`conway99_involution_unique`) | [`Involution.lean`](lean/Graphs/Conway99/Involution.lean) |
| **$L_2(3)$ tight-subgraph & outer laws** | Exact $\|N(u) \cap H\| = 1$, equitable 9-cell partition, $\|H_1 \cap H_2\| \in \{0, 1, 3\}$, $A_W^2 + A_W - 12I = 2J - B_H$, exact `180` rainbow triangles | Lean 4 kernel (`tight_subgraph_eq_one`, `inducedL23_inter_law`, `card_outerTriangles`) | [`L23Structure.lean`](lean/Graphs/Conway99/L23Structure.lean) |
| **Elimination of $p = 3$ Case 2 stabilizing $L_2(3)$** | Any nontrivial order-3 automorphism stabilizing an induced $L_2(3)$ is fixed-point-free on all 99 vertices (eliminating $\operatorname{Fix} \cong K_3$) | Lean 4 kernel (`conway99_order3_stabilizing_L23_fixed_point_free`) | [`L23Order3.lean`](lean/Graphs/Conway99/L23Order3.lean) |
| **Involution-stabilized $L_2(3)$ bijection & $K_7$ Turán** | Exact bijection between $t$-stabilized $L_2(3)$s and $q_2(S_{ij}) = O_{ij}$, tight-subgraph clause soundness, and $K_7$ Turán bound ($\le 9$ edges) | Lean 4 kernel (`involution_stabilized_L23_iff`, `k7_turan_universal_avoid_P3`) | [`L23Involution.lean`](lean/Graphs/Conway99/L23Involution.lean) |
| **Unique negative prism phase transition** | Exact 16-class $P_3 \sqcup K_1$ formulas + $(k-4)(k-16)/2$ phase transition showing $k = 14$ is the unique Conway-family SRG in the negative phase | Lean 4 kernel (`p3k1_sigClass_cards`, `conway99_unique_negative_phase`) | [`PrismPhase.lean`](lean/Graphs/Conway99/PrismPhase.lean) |

### Steiner `S(2, q+1, (q+1)(q²+1))` & `PG(3, q)` Spread Systems

| Result | Scope / Obstruction | Verification | Lean 4 Module |
|---|---|---|---|
| **Universal spectral obstruction** | Any Moore spread system on $S(2, q+1, (q+1)(q^2+1))$ forces $(2q + 1) \mid 15 \implies q \in \{2, 7\}$ | Lean 4 kernel (`steiner_moore_q_eq_2_or_7`) | [`Spectral.lean`](lean/Graphs/Steiner/Spectral.lean) |
| **Deficiency-1 & 1-plane switch obstruction** | Removing $q^2$ skew lines of $PG(3, q)$ leaves a genuine line; every non-collineation 1-plane switch puts moved blocks in `0` spreads (`0` spreads total if no line of $\pi_0$ is preserved) | Lean 4 kernel (`deficiency_one_line_lemma`, `plane_switch_no_spread_moved`) | [`Deficiency.lean`](lean/Graphs/Steiner/Deficiency.lean) |
| **Singer-cycle coset spreads (`S(2, 8, 400)`)** | Every Singer-cycle negation-switched $S(2, 8, 400)$ design (`128` masks) escapes depth-0 death via explicit 50-block coset spreads | Lean 4 kernel (`cosetSpread_50_isValid`, `cosetSpread_50_neg_isValid`) | [`Deficiency.lean`](lean/Graphs/Steiner/Deficiency.lean) |
| **General-$q$ regular-core `PG(3, q)` closures** | Impossibility of Case A regular ($q \ge 4$), Case A `(1a)` Hall ($q \ge 6$), Case B all Hall (odd $q \ge 7$), Case-2 Hall ($q \ge 4$), $U_{p_0}$ $k = 2$ ($q \ge 6$), $b_{r_0} = q+1$ ($2k < q$), plus unique regular base at distance $\le 3$ ($q \ge 7$) | Lean 4 kernel (`caseA_regular_impossible`, `caseB_all_hall_impossible`, `unique_regular_base_dist_le_3`, …) | [`PG3qClosure.lean`](lean/Graphs/Steiner/PG3qClosure.lean) |

*(Moore-57 Lean 4 reduction suite is being added next.)*
