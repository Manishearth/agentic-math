# Algebraic Graph Theory (`graphs/`)

Formal Lean 4 search-space reductions for open problems in algebraic graph theory:

- **Moore-57** — Existence of a Moore graph of degree 57 and girth 5 (`srg(3250, 57, 0, 1)`).
- **Conway-99** — Existence of Conway's 99-graph (`srg(99, 14, 1, 2)`).
- **Steiner `S(2, q+1, (q+1)(q²+1))` & `PG(3, q)`** — Moore spread systems associated with Hoffman-bound cocliques (`400`-cocliques in Moore-57 at $q = 7$).

## Directory

- [`lean/`](lean/) — Kernel-only Lean 4 (`v4.37.0`) formalizations (27 library modules across 20 top-level entries + [`Graphs/Verify.lean`](lean/Graphs/Verify.lean); Mathlib only, zero `sorry`, zero `native_decide`, standard axioms only).

## Findings Summary

### Moore-57 (`srg(3250, 57, 0, 1)`)

| Result | Scope / Obstruction | Verification | Lean 4 Module |
|---|---|---|---|
| **PID Trace–Rank engine & Hoffman–Singleton** | Elementary PID trace–rank identity over $\mathbb{Z}[1/N]$ ($p \nmid N$); self-contained rational Hoffman–Singleton proof ($d \in \{2, 3, 7, 57\}$) | Lean 4 kernel (`trace_perm_mul_idempotent_eq_finrank`, `moore_degree_mem`) | [`TraceRank.lean`](lean/Graphs/Common/TraceRank.lean), [`Basic.lean`](lean/Graphs/Moore57/Basic.lean) |
| **No involutions & odd $\|\mathrm{Aut}\|$** | Fixed-subgraph trichotomy + Higman-free short proof via $65a_0 = 3200 + 2e + 15r$ and mod-2 star rank ($r \ge m - 1$) | Lean 4 kernel (`moore57_no_involution`, `moore57_aut_odd_order`) | [`NoInvolutions.lean`](lean/Graphs/Moore57/NoInvolutions.lean) |
| **Odd-prime, Frobenius & semiprime reductions** | Exact classifications for $p \in \{3, 5, 7, 11, 13, 19\}$, $C_{13}$ centralizers, no $C_{33}$, Frobenius $F_{39}/F_{57}$ zero self-loops & intra-triple edges, and $C_{15}/C_{35}/C_{55}$ pinnings | Lean 4 kernel (`prime3_classification`..`prime19_classification`, `no_c33`, `c35_pinning`, `c15_pinning`, `c55_pinning`) | [`Automorphisms.lean`](lean/Graphs/Moore57/Automorphisms.lean) |
| **$p = 7$ cycle-orbit laws** | $\le 1$ neighbor per orbit from $U$; unique 2-edge partner orbit at shift difference $\pm 3k \pmod 7$; no 2-edges across distinct step classes | Lean 4 kernel (`p7_law1_fixNbhd_at_most_one_in_orbit`, `p7_law2_cycle_orbit_unique_two_edge`, `p7_law3_two_edge_same_step_class`) | [`P7CycleLaw.lean`](lean/Graphs/Moore57/P7CycleLaw.lean) |
| **Holonomy-Zero Theorem** | For any odd $p \ge 3$ and girth-5 Moore graph of degree $p + 2$ with $x^p = 1$ acting freely off $\mathrm{Fix}(x) \cong C_5$, pentagram holonomy $\sigma = 0$ and $G[U] \cong p C_5$ | Lean 4 kernel (`holonomy_zero_fix_c5_odd`, `holonomy_zero_fix_c5`) | [`HolonomyZero.lean`](lean/Graphs/Moore57/HolonomyZero.lean) |
| **400-coclique $\leftrightarrow$ $S(2, 8, 400)$ polarity** | Outer degree 8, Steiner system $S(2, 8, 400)$, 50-block spreads, $\Gamma_1(C)$ commutant $A_1^2 + A_1 = 49I + S$, $E_7 \mathbf{1}_C = 0$, $e(C, B) = 8\|B\|$ | Lean 4 kernel (`coclique400_steiner_system`, `coclique400_commutant_identity`) | [`Coclique.lean`](lean/Graphs/Moore57/Coclique.lean) |

### Conway-99 (`srg(99, 14, 1, 2)`)

| Result | Scope / Obstruction | Verification | Lean 4 Module |
|---|---|---|---|
| **Conway family & spectral divisibility** | Pure-$\mathbb{Q}$ classification $k \in \{4, 14, 22, 112, 994\}$; explicit $E_3, E_{-4}, E_{14}$ and $7 \mid (4a_0 + a_1 - 18)$ for order $2, 3$ | Lean 4 kernel (`conway_family_params`, `dvd_seven_of_order_two`, `dvd_seven_of_order_three`) | [`Basic.lean`](lean/Graphs/Conway99/Basic.lean) |
| **Order-2 involution classification** | Unique involution profile: $a_0 = 1$, $a_1 = 14$, $\mathrm{Fix}(t) \cong K_1$, $\mathrm{tr}(T_t E_3) = 0$, $21$ disjoint $C_4$-blocks in $\Gamma_2$ | Lean 4 kernel (`conway99_involution_unique`) | [`Involution.lean`](lean/Graphs/Conway99/Involution.lean) |
| **$L_2(3)$ tight-subgraph & outer laws** | Exact $\|N(u) \cap H\| = 1$, equitable 9-cell partition, $\|H_1 \cap H_2\| \in \{0, 1, 3\}$, $A_W^2 + A_W - 12I = 2J - B_H$, exact `180` rainbow triangles | Lean 4 kernel (`tight_subgraph_eq_one`, `inducedL23_inter_law`, `card_outerTriangles`) | [`L23Structure.lean`](lean/Graphs/Conway99/L23Structure.lean) |
| **Elimination of $p = 3$ Case 2 stabilizing $L_2(3)$** | Any nontrivial order-3 automorphism stabilizing an induced $L_2(3)$ is fixed-point-free on all 99 vertices (eliminating $\mathrm{Fix} \cong K_3$) | Lean 4 kernel (`conway99_order3_stabilizing_L23_fixed_point_free`) | [`L23Order3.lean`](lean/Graphs/Conway99/L23Order3.lean) |
| **Involution-stabilized $L_2(3)$ bijection & $K_7$ Turán** | Exact bijection between $t$-stabilized $L_2(3)$s and $q_2(S_{ij}) = O_{ij}$, tight-subgraph clause soundness, and $K_7$ Turán bound ($\le 9$ edges) | Lean 4 kernel (`involution_stabilized_L23_iff`, `k7_turan_universal_avoid_P3`) | [`L23Involution.lean`](lean/Graphs/Conway99/L23Involution.lean) |
| **Disjoint $L_2(3)$ pair theory & $K_5 \Rightarrow K_5 \cup K_2$** | $4 K_2$ matching, $\mu = 2$ saturation, exact degree `3` and disjoint `6`-vertex forbidden-pair unions in `V_rem`, and $K_5 \Rightarrow K_5 \cup K_2$ forcing | Lean 4 kernel (`disj_l23_matching_and_mu_saturation`, `disj_l23_vRem_deg_eq_three`, `disj_l23_vRem_forbidden_union_six`, `k5_forces_k2`) | [`L23Disjoint.lean`](lean/Graphs/Conway99/L23Disjoint.lean) |
| **$p = 3$ Case-1 Class-`3A`/`3B` bijections & `H#52`/`H#122`** | `9 / 27` holonomy dichotomy, Class-`3A` $\leftrightarrow K_3 \subset H_6$, Class-`3B` $\leftrightarrow K_3 \subset Q_2(I)$, zero Class-`3A` on `H#52`/`H#122`, and `H#121` two disjoint triangles | Lean 4 kernel (`q2TriGraph_iso_l23_iff`, `class3A_iff_h6_triangle`, `class3B_iff_q2_triangle`, `no_stabilized_l23_of_k3_free`, `h52_no_class3A`, `h122_no_class3A`, `h121Graph_two_disjoint_triangles`) | [`L23Class3B.lean`](lean/Graphs/Conway99/L23Class3B.lean) |
| **$p = 3$ Case-2 3-way IE & Hoffman coclique `C_22`** | Forced $a_1(g) = 6$, $K_3$ Theorem A ($w_0 \ne w_4$), exact `1,2,2,5,5,4` $W$-partition, `biC_4` $Q = 1$ Theorem B ($Q[1,5]=0$, $T \cap S = \emptyset$, $S$ independent), $g$-invariant Hoffman coclique `C_22` (size `22`, uniform outer degree `4`), and exact `107`-case `parts5` domain | Lean 4 kernel (`case2_a1_eq_six`, `case2_k3_impossible`, `case2_w_partition_exact`, `case2_biC4_q1_impossible`, `case2_hoffman_coclique_C22`, `card_case2Parts5Domain`, `case2_parts5_mem_domain`) | [`Case2Coclique.lean`](lean/Graphs/Conway99/Case2Coclique.lean) |
| **$p = 2$ `7`-vertex Turán classification for $\mathcal{F}_{\min}^{(17)}$** | Exact classification of all `7`-vertex graphs avoiding the `8`-graph minimal family $\mathcal{F}_{\min}^{(17)}$: `11` pairwise non-isomorphic survivors (edge histogram `0:1, 1:1, 2:2, 3:4, 4:1, 5:1, 6:1`), $|E| \le 6$, $|E| \ge 4 \Rightarrow$ star, $\max|E|(\text{non-star}) = 3$, triangle isolation ($K_3 \subseteq G \Rightarrow G \cong K_3$), $\nu(G) \le 2$, no $C_k$ ($k \ge 4$), and pairwise incomparability of $\mathcal{F}_{\min}^{(17)}$ | Lean 4 kernel (`p2_turan17_classification`, `avoidsF17_iff_exists_survivor`, `p2_turan17_edge_le_six`, `p2_turan17_ge_four_is_star`, `p2_turan17_nonstar_edge_le_three`, `p2_turan17_triangle_isolation`, `p2_turan17_matching_le_two`, `p2_turan17_no_cycle_ge_four`, `f17_pairwise_incomparable`) | [`P2Turan17.lean`](lean/Graphs/Conway99/P2Turan17.lean) |
| **Unique negative prism phase transition** | Exact 16-class $P_3 \sqcup K_1$ formulas + $(k-4)(k-16)/2$ phase transition showing $k = 14$ is the unique Conway-family SRG in the negative phase | Lean 4 kernel (`p3k1_sigClass_cards`, `conway99_unique_negative_phase`) | [`PrismPhase.lean`](lean/Graphs/Conway99/PrismPhase.lean) |

### Steiner `S(2, q+1, (q+1)(q²+1))` & `PG(3, q)` Spread Systems

| Result | Scope / Obstruction | Verification | Lean 4 Module |
|---|---|---|---|
| **Universal spectral obstruction** | Any Moore spread system on $S(2, q+1, (q+1)(q^2+1))$ forces $(2q + 1) \mid 15 \implies q \in \{2, 7\}$ | Lean 4 kernel (`steiner_moore_q_eq_2_or_7`) | [`Spectral.lean`](lean/Graphs/Steiner/Spectral.lean) |
| **Deficiency-1 & 1-plane switch obstruction** | Removing $q^2$ skew lines of $PG(3, q)$ leaves a genuine line; every non-collineation 1-plane switch puts moved blocks in `0` spreads (`0` spreads total if no line of $\pi_0$ is preserved) | Lean 4 kernel (`deficiency_one_line_lemma`, `plane_switch_no_spread_moved`) | [`Deficiency.lean`](lean/Graphs/Steiner/Deficiency.lean) |
| **Singer-cycle coset spreads (`S(2, 8, 400)`)** | Every Singer-cycle negation-switched $S(2, 8, 400)$ design (`128` masks) escapes depth-0 death via explicit 50-block coset spreads | Lean 4 kernel (`cosetSpread_50_isValid`, `cosetSpread_50_neg_isValid`) | [`Deficiency.lean`](lean/Graphs/Steiner/Deficiency.lean) |
| **General-$q$ regular-core `PG(3, q)` closures** | Impossibility of Case A regular ($q \ge 4$), Case A `(1a)` Hall ($q \ge 6$), Case B all Hall (odd $q \ge 7$), Case-2 Hall ($q \ge 4$), $U_{p_0}$ $k = 2$ ($q \ge 6$), $b_{r_0} = q+1$ ($2k < q$), plus unique regular base at distance $\le 3$ ($q \ge 7$) | Lean 4 kernel (`caseA_regular_impossible`, `caseB_all_hall_impossible`, `unique_regular_base_dist_le_3`, …) | [`PG3qClosure.lean`](lean/Graphs/Steiner/PG3qClosure.lean) |
