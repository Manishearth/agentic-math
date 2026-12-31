import Graphs

/-!
# Axiom Verification Report (`Graphs.Verify`)

Prints the Lean 4 axioms depended upon by headline theorems across all three
graph-theory suites in `Graphs` (`Moore57`, `Conway99`, `Steiner`) and the
shared `Common.TraceRank` engine.

Every theorem below must report only standard Lean 4 axioms
(`[propext, Classical.choice, Quot.sound]`) with zero `sorryAx`, zero
`Lean.ofReduceBool` (`native_decide`), and zero custom axioms.
-/

-- Common Trace-Rank engine
#print axioms Graphs.Common.trace_perm_mul_idempotent_eq_finrank

-- Moore-57
#print axioms Graphs.Moore57.moore_degree_mem
#print axioms Graphs.Moore57.moore57_no_involution
#print axioms Graphs.Moore57.moore57_aut_odd_order
#print axioms Graphs.Moore57.prime3_classification
#print axioms Graphs.Moore57.prime5_classification
#print axioms Graphs.Moore57.prime7_classification
#print axioms Graphs.Moore57.prime11_classification
#print axioms Graphs.Moore57.prime13_classification
#print axioms Graphs.Moore57.prime19_classification
#print axioms Graphs.Moore57.no_c33
#print axioms Graphs.Moore57.c35_pinning
#print axioms Graphs.Moore57.c15_pinning
#print axioms Graphs.Moore57.c55_pinning
#print axioms Graphs.Moore57.p7_law2_cycle_orbit_unique_two_edge
#print axioms Graphs.Moore57.p7_law3_two_edge_same_step_class
#print axioms Graphs.Moore57.holonomy_zero_fix_c5_odd
#print axioms Graphs.Moore57.coclique400_commutant_identity

-- Conway-99
#print axioms Graphs.Conway99.conway_family_params
#print axioms Graphs.Conway99.conway99_involution_unique
#print axioms Graphs.Conway99.tight_subgraph_eq_one
#print axioms Graphs.Conway99.inducedL23_inter_law
#print axioms Graphs.Conway99.card_outerTriangles
#print axioms Graphs.Conway99.conway99_order3_stabilizing_L23_fixed_point_free
#print axioms Graphs.Conway99.involution_stabilized_L23_iff
#print axioms Graphs.Conway99.k7_turan_universal_avoid_P3
#print axioms Graphs.Conway99.disj_l23_matching_and_mu_saturation
#print axioms Graphs.Conway99.disj_l23_vRem_deg_eq_three
#print axioms Graphs.Conway99.disj_l23_vRem_forbidden_union_six
#print axioms Graphs.Conway99.k5_forces_k2
#print axioms Graphs.Conway99.q2TriGraph_iso_l23_iff
#print axioms Graphs.Conway99.class3A_iff_h6_triangle
#print axioms Graphs.Conway99.class3B_iff_q2_triangle
#print axioms Graphs.Conway99.no_stabilized_l23_of_k3_free
#print axioms Graphs.Conway99.h52_no_class3A
#print axioms Graphs.Conway99.h122_no_class3A
#print axioms Graphs.Conway99.h121Graph_two_disjoint_triangles
#print axioms Graphs.Conway99.q2TriGraph9_nonholonomy_violates_lambda1
#print axioms Graphs.Conway99.q2TriGraph9_holonomy_dichotomy
#print axioms Graphs.Conway99.q2TriGraph9_holonomy_counts
#print axioms Graphs.Conway99.mapShift_antisymm
#print axioms Graphs.Conway99.mapShift_preserves_holonomy_iff
#print axioms Graphs.Conway99.mapShift_vertex_equiv
#print axioms Graphs.Conway99.mapShift_id
#print axioms Graphs.Conway99.mapShift_comp
#print axioms Graphs.Conway99.orbitGauge_actEdge_and_triple_action
#print axioms Graphs.Conway99.holonomyZeroShiftMat_cocycle
#print axioms Graphs.Conway99.exists_gaugedClass3B_of_q2_triangle
#print axioms Graphs.Conway99.transportGraph_isConway99
#print axioms Graphs.Conway99.transportFrame_realizesAtiData
#print axioms Graphs.Conway99.transportFrame_realizesGaugedClass3B
#print axioms Graphs.Conway99.transportFrame_realizesGaugedClass3B_perm
#print axioms Graphs.Conway99.w3g_unsat_soundness
#print axioms Graphs.Conway99.c99g_coverage_eliminates_class3B
#print axioms Graphs.Conway99.card_gl23_linAut_linAnti
#print axioms Graphs.Conway99.linAnti_order_det_profile
#print axioms Graphs.Conway99.linAut_transitive_on_linAnti
#print axioms Graphs.Conway99.linAut_sl2_det_sub_one_eq_zero
#print axioms Graphs.Conway99.rook3Z_aut_affine
#print axioms Graphs.Conway99.rook3Z_antiAut_affine
#print axioms Graphs.Conway99.antiAut_matrix_identity
#print axioms Graphs.Conway99.ramsey_3_3
#print axioms Graphs.Conway99.affine_disjoint_forces_det_zero
#print axioms Graphs.Conway99.no_pure_antiAut_l23_family
#print axioms Graphs.Conway99.conway99_disjoint_l23_antiAut_disjoint_products
#print axioms Graphs.Conway99.conway99_no_pure_antiAut_l23_family
#print axioms Graphs.Conway99.conway99_no_seven_pure_antiAut_l23
#print axioms Graphs.Conway99.conway99_no_eleven_pure_antiAut_l23
#print axioms Graphs.Conway99.linAnti_det_one_sub_ne_zero
#print axioms Graphs.Conway99.linAut_sub_linAnti_det_ne_zero
#print axioms Graphs.Conway99.antiAut_has_adj_image
#print axioms Graphs.Conway99.aut_antiAut_not_disjoint
#print axioms Graphs.Conway99.inElem11_affine_profile
#print axioms Graphs.Conway99.sts_three_dvd_choose_two
#print axioms Graphs.Conway99.no_g144_l23_two_cliques
#print axioms Graphs.Conway99.no_g144_l23_pure_aut
#print axioms Graphs.Conway99.no_g144_l23_partition
#print axioms Graphs.Conway99.conway99_eleven_l23_offdiag_eq
#print axioms Graphs.Conway99.conway99_no_eleven_g144_l23
#print axioms Graphs.Conway99.g8915_valid_ext_cards
#print axioms Graphs.Conway99.g8915_attachSet_mem_valid20
#print axioms Graphs.Conway99.g8915_rim_attach_gives_inducedL23
#print axioms Graphs.Conway99.g8915_attachSet_mem_valid19_of_no_l23
#print axioms Graphs.Conway99.g8915_outer_profile_dichotomy
#print axioms Graphs.Conway99.g8915_profile2_w0_inner_edge_sum
#print axioms Graphs.Conway99.g8915_profile2_impossible
#print axioms Graphs.Conway99.conway99_g8915_unique_profile
#print axioms Graphs.Conway99.conway99_g8915_outer_deg_le_two
#print axioms Graphs.Conway99.conway99_g8915_outer_deg_histogram
#print axioms Graphs.Conway99.case2_a1_eq_six
#print axioms Graphs.Conway99.exists_case2Frame
#print axioms Graphs.Conway99.case2_k3_impossible
#print axioms Graphs.Conway99.case2_w_partition_exact
#print axioms Graphs.Conway99.case2_biC4_q1_impossible
#print axioms Graphs.Conway99.case2_tBlock_disjoint_setS
#print axioms Graphs.Conway99.case2_setS_independent
#print axioms Graphs.Conway99.case2_cardC22Rx
#print axioms Graphs.Conway99.case2_hoffman_coclique_C22
#print axioms Graphs.Conway99.card_case2Parts5Domain
#print axioms Graphs.Conway99.case2_parts5_mem_domain
#print axioms Graphs.Conway99.Case2Frame.cardTIDeg
#print axioms Graphs.Conway99.case2_g4c4_w_counts
#print axioms Graphs.Conway99.case2_g4c4_q14_8_eq_zero_partition
#print axioms Graphs.Conway99.case2_g4c4_q14_8_eq_one_partition
#print axioms Graphs.Conway99.case2_g4c4_q8_master_identity
#print axioms Graphs.Conway99.case2_g4c4_u2_89_impossible
#print axioms Graphs.Conway99.case2_g4c4_q14_8_eq_one_pinning
#print axioms Graphs.Conway99.card_case2G4Parts5Domain0
#print axioms Graphs.Conway99.case2_g4c4_parts5_mem_domain0
#print axioms Graphs.Conway99.card_case2G4Parts5Domain1
#print axioms Graphs.Conway99.case2_g4c4_parts5_mem_domain1
#print axioms Graphs.Conway99.card_survivorId
#print axioms Graphs.Conway99.survivor17_edge_histogram
#print axioms Graphs.Conway99.survivorGraph_pairwise_noniso
#print axioms Graphs.Conway99.survivorGraph_avoidsF17
#print axioms Graphs.Conway99.p2_turan17_triangle_isolation
#print axioms Graphs.Conway99.p2_turan17_matching_le_two
#print axioms Graphs.Conway99.p2_turan17_no_cycle_ge_four
#print axioms Graphs.Conway99.p2_turan17_classification
#print axioms Graphs.Conway99.avoidsF17_iff_exists_survivor
#print axioms Graphs.Conway99.p2_turan17_edge_le_six
#print axioms Graphs.Conway99.p2_turan17_ge_four_is_star
#print axioms Graphs.Conway99.p2_turan17_nonstar_edge_le_three
#print axioms Graphs.Conway99.f17_pairwise_incomparable
#print axioms Graphs.Conway99.card_survivor18Id
#print axioms Graphs.Conway99.survivor18_edge_histogram
#print axioms Graphs.Conway99.survivor18Graph_pairwise_noniso
#print axioms Graphs.Conway99.avoidsF18_imp_avoidsF17
#print axioms Graphs.Conway99.survivor18Graph_avoidsF18
#print axioms Graphs.Conway99.p2_turan18_classification
#print axioms Graphs.Conway99.avoidsF18_iff_exists_survivor18
#print axioms Graphs.Conway99.p2_turan18_star_or_k3_or_2k2
#print axioms Graphs.Conway99.p2_turan18_disconnected_edge_le_two
#print axioms Graphs.Conway99.p2_turan18_connected_is_star_or_triangle
#print axioms Graphs.Conway99.f18_pairwise_incomparable
#print axioms Graphs.Conway99.disj_l23_cnDisj_mem_vRem
#print axioms Graphs.Conway99.k15_implies_k16
#print axioms Graphs.Conway99.k15_0_implies_k16_0
#print axioms Graphs.Conway99.card_survivor19Id
#print axioms Graphs.Conway99.survivor19Graph_edge_card
#print axioms Graphs.Conway99.survivor19_edge_histogram
#print axioms Graphs.Conway99.survivor19Graph_pairwise_noniso
#print axioms Graphs.Conway99.survivor19Graph_avoidsF19
#print axioms Graphs.Conway99.p2_turan19_classification
#print axioms Graphs.Conway99.avoidsF19_iff_exists_survivor19
#print axioms Graphs.Conway99.p2_turan19_star_or_k3_or_2k2
#print axioms Graphs.Conway99.p2_turan19_edge_le_four
#print axioms Graphs.Conway99.p2_turan19_maxDeg_le_four
#print axioms Graphs.Conway99.p2_turan19_unique_max_edge_k14
#print axioms Graphs.Conway99.f19_pairwise_incomparable
#print axioms Graphs.Conway99.l23PairGraph_contains_k15_iff_contains_k16
#print axioms Graphs.Conway99.l23PairGraph_avoids_k15_of_avoids_k16
#print axioms Graphs.Conway99.l23PairGraph_avoidsF19_of_avoidsF18_and_k16
#print axioms Graphs.Conway99.k14_disj_no_missing_spoke_neighbor
#print axioms Graphs.Conway99.k14_disj_q2_disjoint_center_spokes
#print axioms Graphs.Conway99.k14_0_s56_no_t056_neighbor
#print axioms Graphs.Conway99.card_survivor20Id
#print axioms Graphs.Conway99.survivor20Graph_edge_card
#print axioms Graphs.Conway99.survivor20_edge_histogram
#print axioms Graphs.Conway99.survivor20Graph_pairwise_noniso
#print axioms Graphs.Conway99.avoidsF20_imp_avoidsF19
#print axioms Graphs.Conway99.survivor20Graph_avoidsF20
#print axioms Graphs.Conway99.p2_turan20_classification
#print axioms Graphs.Conway99.avoidsF20_iff_exists_survivor20
#print axioms Graphs.Conway99.p2_turan20_star_or_k3_or_2k2
#print axioms Graphs.Conway99.p2_turan20_edge_le_three
#print axioms Graphs.Conway99.p2_turan20_maxDeg_le_three
#print axioms Graphs.Conway99.p2_turan20_max_edge_is_k3_or_k13
#print axioms Graphs.Conway99.f20_pairwise_incomparable
#print axioms Graphs.Conway99.l23PairGraph_avoidsF20_of_avoidsF18_and_k14
#print axioms Graphs.Conway99.l23PairGraph_bounds_of_avoidsF18_and_k14
#print axioms Graphs.Conway99.conway99_unique_negative_phase

-- Steiner PG(3, q)
#print axioms Graphs.Steiner.steiner_moore_q_eq_2_or_7
#print axioms Graphs.Steiner.PG3.deficiency_one_line_lemma
#print axioms Graphs.Steiner.PG3.plane_switch_no_spread_moved
#print axioms Graphs.Steiner.cosetSpread_50_isValid
#print axioms Graphs.Steiner.PG3.caseA_regular_impossible
#print axioms Graphs.Steiner.PG3.caseA_1a_hall_impossible
#print axioms Graphs.Steiner.PG3.caseB_all_hall_impossible
#print axioms Graphs.Steiner.PG3.unique_regular_base_dist_le_3
