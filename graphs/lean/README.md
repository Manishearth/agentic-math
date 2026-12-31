# Lean 4 Formalizations (`graphs/lean`)

Kernel-only Lean 4 formal proofs for search-space reductions on the **Moore-57**, **Conway-99**, and **Steiner `S(2, q+1, (q+1)(q²+1))` / `PG(3, q)`** problems.

- **Toolchain:** `leanprover/lean4:v4.37.0` + `mathlib4` (standalone Mathlib dependency; no external theorem libraries required)
- **Verification discipline:** Zero `sorry`, zero `native_decide`, zero custom axioms, zero `unsafe`/`implemented_by`/`extern`. All theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Building & Axiom Check

```bash
cd graphs/lean
lake exe cache get
lake build Graphs Graphs.Verify
lake env lean Graphs/Verify.lean
lake env leanchecker Graphs.Verify
```

## Module Map

### Shared Algebraic Engine (`Graphs/Common/`)

- [`TraceRank.lean`](Graphs/Common/TraceRank.lean) — Umbrella module re-exporting the elementary PID proof over `Localization.Away N` (no Krull–Schmidt, no $p$-adics) of the trace–rank identity (`trace_perm_mul_idempotent_eq_finrank`) for any prime $p \nmid N$, Galois trace invariance, and $p = 2$ specialization:
  - [`TraceRank/PermMatrix.lean`](Graphs/Common/TraceRank/PermMatrix.lean) — `permMatrix` and canonical `Localization.Away N` homomorphisms (`awayToRat`, `awayToZMod`).
  - [`TraceRank/Rational.lean`](Graphs/Common/TraceRank/Rational.lean) — Rational prime-order trace integrality (`trace_perm_mul_idempotent_int`) and Galois invariance (`trace_perm_pow_mul_idempotent_eq`).
  - [`TraceRank/PIDModule.lean`](Graphs/Common/TraceRank/PIDModule.lean) — `p`-torsion `ZMod p`-module structures (`zmodModuleOfTorsion`), cyclotomic decomposition, permutation-orbit cohomology helpers, and `quot_pSubmodule_equiv_and_finrank`.
  - [`TraceRank/PIDRank.lean`](Graphs/Common/TraceRank/PIDRank.lean) — Telescoping PID cyclic rank relation (`finrank_eq_pred_mul_quot_of_cyclotomic_zero`, `pid_cyclic_rank_relation`) and `finrank_ratSpan_eq_finrank`.
  - [`TraceRank/Identity.lean`](Graphs/Common/TraceRank/Identity.lean) — Main Trace–Rank Identity (`trace_perm_mul_idempotent_eq_finrank_away`, `trace_perm_mul_idempotent_eq_finrank`), $p = 2$ specialization, and `finrank_idempotent_zmod_eq_val_trace`.

### Moore-57: `srg(3250, 57, 0, 1)` (`Graphs/Moore57/`)

- [`Basic.lean`](Graphs/Moore57/Basic.lean) — `IsMooreGraph`, `IsMoore57`, quadratic adjacency identity $A^2 + A = (d - 1)I + J$, self-contained rational proof of the **Hoffman–Singleton theorem** (`moore_degree_mem`: $d \in \{2, 3, 7, 57\}$), and spectral projections $E_{-8}, E_7$ over $\mathbb{Q}$ and $\mathbb{Z}[1/975], \mathbb{Z}[1/750]$.
- [`NoInvolutions.lean`](Graphs/Moore57/NoInvolutions.lean) — Fixed-subgraph trichotomy (`fixSubgraph_trichotomy`) and Higman-free short proof of **no involutions** (`moore57_no_involution`) and odd automorphism-group order (`moore57_aut_odd_order`) via $65 a_0 = 3200 + 2e + 15r$ and mod-2 star rank `star_mod2_rank_ge`.
- [`Automorphisms.lean`](Graphs/Moore57/Automorphisms.lean) — Umbrella module re-exporting odd-prime classifications and composite exclusions:
  - [`Automorphisms/OddPrimes.lean`](Graphs/Moore57/Automorphisms/OddPrimes.lean) — Prime-order Galois invariance (`prime_a1_pow_eq`) and odd-prime classifications ($p = 3$ Petersen, $p = 5$ $\{\emptyset, C_5, \mathrm{HoSi}\}$, $p = 7, 11, 13, 19$).
  - [`Automorphisms/Composite.lean`](Graphs/Moore57/Automorphisms/Composite.lean) — Composite centralizer exclusions ($C_{13}$ centralizers, `no_c33`), Frobenius $C_p \rtimes C_3$ ($F_{39}, F_{57}$) orbit-edge exclusions, and abelian semiprime pinnings (`c35_pinning`, `c15_pinning`, `c55_pinning`).
- [`P7CycleLaw.lean`](Graphs/Moore57/P7CycleLaw.lean) — Three exact $p = 7$ cycle-orbit laws: $\le 1$ neighbor per orbit from $U$, unique 2-edge partner orbit at shift difference $\pm 3k \pmod 7$, and no 2-edges between distinct step classes.
- [`HolonomyZero.lean`](Graphs/Moore57/HolonomyZero.lean) — **Holonomy-Zero Theorem** (`holonomy_zero_fix_c5_odd`, `holonomy_zero_fix_c5`): for any odd $p \ge 3$ and girth-5 Moore graph of degree $p + 2$ with $x^p = 1$ acting freely off $\mathrm{Fix}(x) \cong C_5$, pentagram holonomy vanishes ($\sigma = 0 \in \mathbb{Z}_p$) and $G[U] \cong p C_5$.
- [`Coclique.lean`](Graphs/Moore57/Coclique.lean) — 400-coclique $\leftrightarrow$ $S(2, 8, 400)$ Steiner polarity, 50-block spreads, $\Gamma_1(C)$ commutant identity $A_1^2 + A_1 = 49I + S$, spectral annihilation $E_7 \mathbf{1}_C = 0$, and $e(C, B) = 8|B|$.

### Conway-99: `srg(99, 14, 1, 2)` (`Graphs/Conway99/`)

- [`Basic.lean`](Graphs/Conway99/Basic.lean) — Conway-family classification over $\mathbb{Q}$ (`conway_family_params`: $2|V| = k^2 + 2$ and $k \in \{4, 14, 22, 112, 994\}$), explicit rational spectral projections $E_3, E_{-4}, E_{14}$, and $7 \mid (4a_0 + a_1 - 18)$ for order-2 and order-3 automorphisms (`dvd_seven_of_order_two`, `dvd_seven_of_order_three`).
- [`Involution.lean`](Graphs/Conway99/Involution.lean) — Elementary triangle-counting classification of Conway-99 involutions (`conway99_involution_unique`: $a_0 = 1$, $a_1 = 14$, $\mathrm{Fix}(t) \cong K_1$, $\mathrm{tr}(T_t E_3) = \mathrm{tr}(T_t E_{-4}) = 0$, $|\Gamma_2| = 84$, $21$ disjoint $C_4$-blocks).
- [`L23Structure.lean`](Graphs/Conway99/L23Structure.lean) — Tight-subgraph theorem (`tight_subgraph_eq_one`: $|N(u) \cap H| = 1$ for every $u \notin H \cong L_2(3)$), equitable 9-cell partition of $W = V \setminus H$, intersection law ($|H_1 \cap H_2| \in \{0, 1, 3\}$), outer graph matrix identity $A_W^2 + A_W - 12I = 2J - B_H$, exact `180` rainbow triangles (`card_outerTriangles`, `rainbow_triangle_type_equations`), and $P_3 \sqcup K_1$ local bounds.
- [`L23Order3.lean`](Graphs/Conway99/L23Order3.lean) — Uniqueness of `srg(9, 4, 1, 2)` $\cong L_2(3)$, order-3 automorphism classification (`3A`/`3B`), and **`conway99_order3_stabilizing_L23_fixed_point_free`**: every nontrivial order-3 automorphism stabilizing an induced $L_2(3)$ is fixed-point-free on all 99 vertices, unconditionally eliminating $p = 3$ Case 2 ($\mathrm{Fix} \cong K_3$) stabilizing an $L_2(3)$.
- [`L23Involution.lean`](Graphs/Conway99/L23Involution.lean) — Canonical involution frame, exact bijection `involution_stabilized_L23_iff` between $t$-stabilized $L_2(3)$ subgraphs and pairs $i < j \in \mathrm{Fin}\,7$ with $q_2(S_{ij}) = O_{ij}$, tight-subgraph clause soundness, and $K_7$ Turán bound `k7_turan_universal_avoid_P3` ($\le 9$ edges).
- [`L23Disjoint.lean`](Graphs/Conway99/L23Disjoint.lean) — Disjoint $t$-stabilized $L_2(3)$ pair theory: $4 K_2$ perfect matching and $\mu = 2$ saturation (`disj_l23_matching_and_mu_saturation`), exact degree `3` and disjoint `6`-vertex forbidden-pair unions in `V_rem` (`disj_l23_vRem_deg_eq_three`, `disj_l23_vRem_forbidden_union_six`), and $K_5 \Rightarrow K_5 \cup K_2$ forcing (`k5_forces_k2`).
- [`L23Class3B.lean`](Graphs/Conway99/L23Class3B.lean) — $p = 3$ Case-1 orbit frame (`6` triangle orbits $T$, `27` independent orbits $I$), `9 / 27` holonomy dichotomy (`q2TriGraph_iso_l23_iff`), Class-`3A` $\leftrightarrow$ $H_6$ triangle bijection (`class3A_iff_h6_triangle`), Class-`3B` $\leftrightarrow$ $Q = 2$ triangle bijection (`class3B_iff_q2_triangle`, `no_stabilized_l23_of_k3_free`), and concrete `H#52` ($C_6$) / `H#122` ($K_{3,3}$) Class-`3A` exclusions + `H#121` ($K_3 \square K_2$) positive control (`h52_no_class3A`, `h122_no_class3A`, `h121Graph_two_disjoint_triangles`).
- [`Case2Coclique.lean`](Graphs/Conway99/Case2Coclique.lean) — $p = 3$ Case-2 ($\mathrm{Fix}(g) \cong K_3$) forced $a_1(g) = 6$ & orbit frame (`case2_a1_eq_six`, `exists_case2Frame`), quotient-matrix identities (`cardRowDeg`, `cardFix`, `cnSelf`, `existsUnique_t2`, `qSq`), 3-way inclusion-exclusion on $W = T \cup (I \setminus \{14\})$ (`case2_k3_impossible` / $K_3$ Theorem A, `case2_w_partition_exact` giving exact `1,2,2,5,5,4` 6-way partition and $N_{U_2}(14) = U_2 \setminus \{w_0, w_4\}$), `biC_4` $Q = 1$ Theorem B (`case2_biC4_q1_impossible`, `case2_tBlock_disjoint_setS`, `case2_setS_independent`, `case2_cardC22Rx`), **Hoffman Coclique `C_22` Theorem** (`case2_hoffman_coclique_C22`: $g$-invariant $22$-coclique with uniform outer degree `4`), and exact `107`-case `parts5` enumeration (`card_case2Parts5Domain`, `case2_parts5_mem_domain`).
- [`Case2G4C4.lean`](Graphs/Conway99/Case2G4C4.lean) — $p = 3$ Case-2 $G_Q = 4, Q = 0$ (`3`-block $C_4$) 3-way inclusion-exclusion & `W`-partition theorem: internal degree lemma `CardTIDeg` (`Case2Frame.cardTIDeg`, `Case2Frame.cardTIDeg_eq_six_or_eight`), automatic $Q[0,4] = Q[1,4] = 0$ and exact `W`-partition counts `|A|=|B|=|C|=8`, $A \cap B = \emptyset$, `|AC|=|BC|=4-Q[14,8]`, `|C'|=2 Q[14,8]`, `|O|=3-2 Q[14,8]` (`case2_g4c4_w_counts`), $Q[14,8]=0$ 5-part partition `(4,4,4,4,0,3)` & exact `392`-case canonical `parts5` domain (`case2_g4c4_q14_8_eq_zero_partition`, `card_case2G4Parts5Domain0`, `case2_g4c4_parts5_mem_domain0`), and $Q[14,8]=1$ 6-part partition `(3,3,5,5,2,1)` with unique $O = \{o^*\}$, master identity $\sum_{AC \cup BC} Q[8, l] - Q[8, o^*] = -2 - Q[14, 9]$ (`case2_g4c4_q8_master_identity`), 3-line impossibility of $N_{U_2}(14) = \{8, 9\}$ (`case2_g4c4_u2_89_impossible`), forced $t_2(8) = o^* \in I \setminus \{14\}$ / $T \cap O = \emptyset$ / $Q[9..11, o^*] = 0$ / $Q[8, AC \cup BC] = 0$ (`case2_g4c4_q14_8_eq_one_pinning`), and exact `712`-case canonical `parts5` domain (`card_case2G4Parts5Domain1`, `case2_g4c4_parts5_mem_domain1`).
- [`P2Turan17.lean`](Graphs/Conway99/P2Turan17.lean) — Exact $7$-vertex Turán classification for the $8$-graph minimal forbidden family $\mathcal{F}_{\min}^{(17)} = \{3 K_2, \mathrm{paw}, C_4, K_3 \cup K_2, K_{1,3} \cup K_2, 2 P_3, P_5, K_{1,3} + p\}$ on Conway-99 $p = 2$: triangle isolation (`p2_turan17_triangle_isolation`), matching bound $\nu(G) \le 2$ (`p2_turan17_matching_le_two`), no cycle $C_k$ ($k \ge 4$, `p2_turan17_no_cycle_ge_four`), exact classification into the `11` pairwise non-isomorphic surviving graphs with edge-count histogram `0:1, 1:1, 2:2, 3:4, 4:1, 5:1, 6:1` (`p2_turan17_classification`, `avoidsF17_iff_exists_survivor`, `survivorGraph_pairwise_noniso`, `survivor17_edge_histogram`), extremal bounds $|E(G)| \le 6$, $|E(G)| \ge 4 \Rightarrow$ star, $\max|E|(\text{non-star}) = 3$ (`p2_turan17_edge_le_six`, `p2_turan17_ge_four_is_star`, `p2_turan17_nonstar_edge_le_three`), and pairwise incomparability of $\mathcal{F}_{\min}^{(17)}$ (`f17_pairwise_incomparable`).
- [`PrismPhase.lean`](Graphs/Conway99/PrismPhase.lean) — Exact 16-class $P_3 \sqcup K_1$ adjacency-signature formulas on `SimpleGraph V` plus explicit $8 \times 8$ rational verification of the $(k - 4)(k - 16)/2$ phase transition (`conway99_unique_negative_phase`: $k = 14$ is the unique feasible Conway-family SRG in the negative phase).

### Steiner `S(2, q+1, (q+1)(q²+1))` & `PG(3, q)` Spread Systems (`Graphs/Steiner/`)

- [`Spectral.lean`](Graphs/Steiner/Spectral.lean) — Universal spectral obstruction for Moore spread systems (`skewMat_sq_eq`, explicit rational spectral idempotents, `steiner_moore_dvd_15`, and `steiner_moore_q_eq_2_or_7`: only $q \in \{2, 7\}$ survive).
- [`Deficiency.lean`](Graphs/Steiner/Deficiency.lean) — Abstract finite projective 3-space `PG3 q`, the **Deficiency-1 Line Lemma** (`deficiency_one_line_lemma`), **Theorem A1** (`plane_switch_no_spread_moved`, `plane_switch_no_spreads_of_no_fixed` killing 1-plane-switched non-$PG(3, q)$ designs at depth 0), and **Theorem C** (`cosetSpread_50_isValid`, `cosetSpread_50_neg_isValid` proving all 128 Singer-cycle negation-switched $S(2, 8, 400)$ designs admit coset spreads).
- [`PG3qClosure.lean`](Graphs/Steiner/PG3qClosure.lean) — General-$q$ computer-free impossibilities for regular-core Moore spread systems: Case-2 Hall ($q \ge 4$), $U_{p_0}$ $k = 2$ ($q \ge 6$), $b_{r_0} = q + 1$ ($2k < q$), Case A regular ($q \ge 4$), Case A Subcase `(1a)` Hall ($q \ge 6$), Case B all Hall (odd $q \ge 7$, plus `conic_polar_inter_le_two`), and **Unique Regular Base** at reversal distance $\le 3$ (`unique_regular_base_dist_le_3` for $q \ge 7$).

### Audit

- [`Verify.lean`](Graphs/Verify.lean) — `#print axioms` verification report across all headline theorems.
