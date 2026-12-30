import Graphs.Moore57.Basic

/-!
# 400-Coclique Polarity and Steiner System `S(2, 8, 400)` in Moore-57

This module formalizes the Hoffman-bound 400-coclique theory for a Moore graph of degree 57
(`srg(3250, 57, 0, 1)`).

## Main results

* `Graphs.Moore57.outer_degree_eq_eight`: every vertex `v ∉ C` outside a 400-coclique `C` has
  exactly `8` neighbors in `C`.
* `Graphs.Moore57.coclique400_steiner_system`: the outer neighborhoods `B(v) = N(v) ∩ C`
  (`v ∉ C`) form a Steiner system `S(2, 8, 400)` with 2850 distinct 8-blocks.
* `Graphs.Moore57.outer_closed_nbhd_spread`: for every `v ∉ C`, the closed outer neighborhood
  `{v} ∪ (N(v) \ C)` has size 50 and induces a 50-block spread partitioning `C`.
* `Graphs.Moore57.coclique400_commutant_identity`: on `Γ₁(C) = { v // v ∉ C }`, the induced
  adjacency matrix `A₁` satisfies `A₁ ^ 2 + A₁ = 49 • I + S`, where `S` is the disjoint-block
  adjacency matrix.
* `Graphs.Moore57.projPos7Rat_mulVec_coclique400`: spectral annihilation `E_7 *ᵥ 1_C = 0`.
* `Graphs.Moore57.coclique400_edge_count`: for any `B` disjoint from `C`, `e(C, B) = 8 * |B|`.
-/

namespace Graphs.Moore57

open scoped Matrix BigOperators

section Coclique400

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A 400-coclique (maximum independent set meeting the Hoffman bound `v * (-λ_min) / (k - λ_min)`)
in `G`: an independent set of cardinality `400`. -/
def IsCoclique400 (G : SimpleGraph V) (C : Finset V) : Prop :=
  C.card = 400 ∧ ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v

/-- The block of neighbors of `v` lying inside `C`. -/
def outerBlock (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (v : V) : Finset V :=
  G.neighborFinset v ∩ C

/-- The indicator vector `1_C : V → ℚ` of a subset `C : Finset V`. -/
def indicatorVec (C : Finset V) : V → ℚ :=
  fun v => if v ∈ C then 1 else 0

/-- Every outer vertex `v ∉ C` of a 400-coclique in Moore-57 has exact degree `8` into `C`. -/
theorem outer_degree_eq_eight {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {C : Finset V} (hC : IsCoclique400 G C) :
    ∀ v : V, v ∉ C → (outerBlock G C v).card = 8 := by
  let outer : Finset V := Finset.univ \ C
  have houter_card : outer.card = 2850 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hG.card_eq, hC.1]
  -- First moment: `∑ v ∈ outer, |N(v) ∩ C| = 400 * 57 = 22800`.
  have hm1 : ∑ v ∈ outer, (outerBlock G C v).card = 22800 := by
    have hdouble :
        ∑ v ∈ outer, (outerBlock G C v).card =
          ∑ u ∈ C, (G.neighborFinset u ∩ outer).card := by
      simp only [outerBlock, Finset.card_eq_sum_ones]
      have h1 : ∀ v ∈ outer,
          ∑ u ∈ G.neighborFinset v ∩ C, (1 : ℕ) =
            ∑ u ∈ C, if G.Adj v u then 1 else 0 := by
        intro v _
        rw [← Finset.sum_filter]
        congr 1
        ext u
        simp [SimpleGraph.mem_neighborFinset, and_comm]
      have h2 : ∀ u ∈ C,
          ∑ v ∈ G.neighborFinset u ∩ outer, (1 : ℕ) =
            ∑ v ∈ outer, if G.Adj v u then 1 else 0 := by
        intro u _
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm, and_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_congr rfl h2]
    rw [hdouble]
    have hsub : ∀ u ∈ C, G.neighborFinset u ∩ outer = G.neighborFinset u := by
      intro u hu
      rw [Finset.inter_eq_left]
      intro v hv
      have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).mp hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvC => hC.2 u hu v hvC huv⟩
    have hdeg : ∀ u ∈ C, (G.neighborFinset u ∩ outer).card = 57 := fun u hu => by
      rw [hsub u hu, G.card_neighborFinset_eq_degree, hG.regular u]
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, hC.1, smul_eq_mul]
  -- Second moment: `∑ v ∈ outer, |N(v) ∩ C| * (|N(v) ∩ C| - 1) = 400 * 399 = 159600`.
  have hm2 : ∑ v ∈ outer, (outerBlock G C v).card * ((outerBlock G C v).card - 1) = 159600 := by
    have hex : ∀ p ∈ C.offDiag, ∃! v : V, G.Adj p.1 v ∧ G.Adj p.2 v := by
      intro p hp
      rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
      exact hG.unique_common_neighbor p.1 p.2 hne (hC.2 p.1 h1 p.2 h2)
    let cn : V × V → V := fun p =>
      if hp : p ∈ C.offDiag then Classical.choose (hex p hp) else p.1
    have hcn_spec : ∀ p (hp : p ∈ C.offDiag), G.Adj p.1 (cn p) ∧ G.Adj p.2 (cn p) := by
      intro p hp
      dsimp only [cn]
      split_ifs
      exact (Classical.choose_spec (hex p hp)).1
    have hcn_maps : ∀ p ∈ C.offDiag, cn p ∈ outer := by
      intro p hp
      have h1 : p.1 ∈ C := (Finset.mem_offDiag.mp hp).1
      have hadj := (hcn_spec p hp).1
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => hC.2 p.1 h1 (cn p) hmem hadj⟩
    have hfiber : ∀ v ∈ outer, C.offDiag.filter (fun p => cn p = v) = (outerBlock G C v).offDiag := by
      intro v hv
      ext ⟨u, w⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, outerBlock, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨huC, hwC, huw⟩, hcn_eq⟩
        have hp : (u, w) ∈ C.offDiag := Finset.mem_offDiag.mpr ⟨huC, hwC, huw⟩
        have hadj := hcn_spec (u, w) hp
        rw [hcn_eq] at hadj
        exact ⟨⟨hadj.1.symm, huC⟩, ⟨hadj.2.symm, hwC⟩, huw⟩
      · rintro ⟨⟨hvu, huC⟩, ⟨hvw, hwC⟩, huw⟩
        have hp : (u, w) ∈ C.offDiag := Finset.mem_offDiag.mpr ⟨huC, hwC, huw⟩
        refine ⟨⟨huC, hwC, huw⟩, ?_⟩
        have huniq := (Classical.choose_spec (hex (u, w) hp)).2
        have hval : cn (u, w) = Classical.choose (hex (u, w) hp) := by
          dsimp only [cn]; split_ifs; rfl
        rw [hval]
        exact (huniq v ⟨hvu.symm, hvw.symm⟩).symm
    have hpart := Finset.card_eq_sum_card_fiberwise hcn_maps
    have hsum_eq :
        ∑ v ∈ outer, (C.offDiag.filter (fun p => cn p = v)).card =
          ∑ v ∈ outer, (outerBlock G C v).card * ((outerBlock G C v).card - 1) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hfiber v hv, Finset.offDiag_card]
      have : (outerBlock G C v).card * (outerBlock G C v).card - (outerBlock G C v).card =
          (outerBlock G C v).card * ((outerBlock G C v).card - 1) := by
        cases h : (outerBlock G C v).card with
        | zero => simp
        | succ k => simp [Nat.mul_succ]
      exact this
    rw [hsum_eq] at hpart
    rw [← hpart, Finset.offDiag_card, hC.1]
  -- Variance identity in `ℤ`: `∑ v ∈ outer, (d_C(v) - 8)^2 = 0`.
  have hvar : ∑ v ∈ outer, (((outerBlock G C v).card : ℤ) - 8) ^ 2 = 0 := by
    have h1 : ∀ v ∈ outer,
        (((outerBlock G C v).card : ℤ) - 8) ^ 2 =
          ((outerBlock G C v).card * ((outerBlock G C v).card - 1) : ℕ) -
            15 * ((outerBlock G C v).card : ℤ) + 64 := by
      intro v _
      cases h : (outerBlock G C v).card with
      | zero => norm_num
      | succ k => push_cast; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hm1Z : (∑ v ∈ outer, ((outerBlock G C v).card : ℤ)) = 22800 := by
      exact_mod_cast hm1
    have hm2Z : (∑ v ∈ outer, ((outerBlock G C v).card * ((outerBlock G C v).card - 1) : ℕ) : ℤ) = 159600 := by
      exact_mod_cast hm2
    rw [hm1Z, hm2Z, houter_card]
    norm_num
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => sq_nonneg _)).mp hvar
  intro v hv
  have hv_mem : v ∈ outer := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
  have hsq0 : (((outerBlock G C v).card : ℤ) - 8) ^ 2 = 0 := hall_zero v hv_mem
  have h0 : ((outerBlock G C v).card : ℤ) - 8 = 0 := sq_eq_zero_iff.mp hsq0
  omega

/-- **Steiner System `S(2, 8, 400)`**: the outer neighborhoods `B(v) = N(v) ∩ C` (`v ∉ C`) are
2850 distinct 8-element subsets of `C` such that every pair of distinct vertices in `C` is
contained in a unique block `B(v)`. -/
theorem coclique400_steiner_system {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {C : Finset V} (hC : IsCoclique400 G C) :
    (∀ v : V, v ∉ C → outerBlock G C v ⊆ C ∧ (outerBlock G C v).card = 8) ∧
    (∀ u ∈ C, ∀ w ∈ C, u ≠ w →
      ∃! v : { v : V // v ∉ C }, u ∈ outerBlock G C v.1 ∧ w ∈ outerBlock G C v.1) ∧
    Function.Injective (fun v : { v : V // v ∉ C } => outerBlock G C v.1) := by
  refine ⟨fun v hv => ⟨Finset.inter_subset_right, outer_degree_eq_eight hG hC v hv⟩, ?_, ?_⟩
  · intro u hu w hw huw
    obtain ⟨v, ⟨huv, hwv⟩, huniq⟩ := hG.unique_common_neighbor u w huw (hC.2 u hu w hw)
    have hvC : v ∉ C := fun hv => hC.2 u hu v hv huv
    refine ⟨⟨v, hvC⟩, ?_, ?_⟩
    · simp only [outerBlock, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨⟨huv.symm, hu⟩, ⟨hwv.symm, hw⟩⟩
    · rintro ⟨v', hv'C⟩ ⟨hu', hw'⟩
      simp only [outerBlock, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu' hw'
      exact Subtype.ext (huniq v' ⟨hu'.1.symm, hw'.1.symm⟩)
  · intro v₁ v₂ heq
    change outerBlock G C v₁.1 = outerBlock G C v₂.1 at heq
    by_contra hne
    have hv12 : v₁.1 ≠ v₂.1 := fun h => hne (Subtype.ext h)
    have hcard : (outerBlock G C v₁.1).card = 8 := outer_degree_eq_eight hG hC v₁.1 v₁.2
    have hgt1 : 1 < (outerBlock G C v₁.1).card := by omega
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hgt1
    have hu1 : G.Adj v₁.1 u := (SimpleGraph.mem_neighborFinset G v₁.1 u).mp (Finset.mem_inter.mp hu).1
    have hw1 : G.Adj v₁.1 w := (SimpleGraph.mem_neighborFinset G v₁.1 w).mp (Finset.mem_inter.mp hw).1
    have hu2 : G.Adj v₂.1 u :=
      (SimpleGraph.mem_neighborFinset G v₂.1 u).mp (Finset.mem_inter.mp (heq ▸ hu)).1
    have hw2 : G.Adj v₂.1 w :=
      (SimpleGraph.mem_neighborFinset G v₂.1 w).mp (Finset.mem_inter.mp (heq ▸ hw)).1
    exact huw (hG.common_neighbor_unique hv12 hu1 hu2 hw1 hw2)

/-- **50-Block Spread**: for every outer vertex `v ∉ C`, the closed outer neighborhood
`S(v) = {v} ∪ (N(v) \ C)` has size `50` and its 8-blocks partition `C`. -/
theorem outer_closed_nbhd_spread {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {C : Finset V} (hC : IsCoclique400 G C)
    {v : V} (hv : v ∉ C) :
    let Sv : Finset V := insert v (G.neighborFinset v \ C)
    Sv.card = 50 ∧
    (∀ w ∈ Sv, w ∉ C) ∧
    (Sv : Set V).PairwiseDisjoint (outerBlock G C) ∧
    Sv.biUnion (outerBlock G C) = C := by
  intro Sv
  have hv_not_mem : v ∉ G.neighborFinset v \ C := by
    intro h
    have hadj : G.Adj v v := (SimpleGraph.mem_neighborFinset G v v).mp (Finset.mem_sdiff.mp h).1
    exact G.loopless.irrefl v hadj
  have hnbhd_sdiff : (G.neighborFinset v \ C).card = 49 := by
    have h1 := Finset.card_sdiff_add_card_inter (G.neighborFinset v) C
    have hdeg : (G.neighborFinset v).card = 57 := by
      rw [G.card_neighborFinset_eq_degree, hG.regular v]
    have h8 : (G.neighborFinset v ∩ C).card = 8 := outer_degree_eq_eight hG hC v hv
    omega
  have hSv_card : Sv.card = 50 := by
    rw [Finset.card_insert_of_notMem hv_not_mem, hnbhd_sdiff]
  have hSv_out : ∀ w ∈ Sv, w ∉ C := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hv
    · exact (Finset.mem_sdiff.mp hw').2
  have hdisj : (Sv : Set V).PairwiseDisjoint (outerBlock G C) := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint (outerBlock G C w₁) (outerBlock G C w₂)
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    have h1 : G.Adj w₁ c := (SimpleGraph.mem_neighborFinset G w₁ c).mp (Finset.mem_inter.mp hc1).1
    have h2 : G.Adj w₂ c := (SimpleGraph.mem_neighborFinset G w₂ c).mp (Finset.mem_inter.mp hc2).1
    have hcC : c ∈ C := (Finset.mem_inter.mp hc1).2
    rcases Finset.mem_insert.mp hw₁ with rfl | hw1'
    · rcases Finset.mem_insert.mp hw₂ with rfl | hw2'
      · exact hne rfl
      · have hvw2 : G.Adj w₁ w₂ := (SimpleGraph.mem_neighborFinset G w₁ w₂).mp (Finset.mem_sdiff.mp hw2').1
        exact hG.triangle_free w₁ w₂ c hvw2 h2 h1
    · rcases Finset.mem_insert.mp hw₂ with rfl | hw2'
      · have hvw1 : G.Adj w₂ w₁ := (SimpleGraph.mem_neighborFinset G w₂ w₁).mp (Finset.mem_sdiff.mp hw1').1
        exact hG.triangle_free w₂ w₁ c hvw1 h1 h2
      · have hvw1 : G.Adj v w₁ := (SimpleGraph.mem_neighborFinset G v w₁).mp (Finset.mem_sdiff.mp hw1').1
        have hvw2 : G.Adj v w₂ := (SimpleGraph.mem_neighborFinset G v w₂).mp (Finset.mem_sdiff.mp hw2').1
        have hcv : c = v := hG.common_neighbor_unique hne h1 h2 hvw1.symm hvw2.symm
        exact hv (hcv ▸ hcC)
  have hsub : Sv.biUnion (outerBlock G C) ⊆ C := by
    intro c hc
    rcases Finset.mem_biUnion.mp hc with ⟨w, _, hcw⟩
    exact (Finset.mem_inter.mp hcw).2
  have hunion_card : (Sv.biUnion (outerBlock G C)).card = 400 := by
    rw [Finset.card_biUnion hdisj]
    have h8 : ∀ w ∈ Sv, (outerBlock G C w).card = 8 :=
      fun w hw => outer_degree_eq_eight hG hC w (hSv_out w hw)
    rw [Finset.sum_congr rfl h8, Finset.sum_const, hSv_card, smul_eq_mul]
  have hunion : Sv.biUnion (outerBlock G C) = C :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hunion_card, hC.1])
  exact ⟨hSv_card, hSv_out, hdisj, hunion⟩

/-- The disjoint-blocks adjacency matrix `S` on `Γ₁(C) = { v // v ∉ C }`: entry `(u, w)` is `1`
iff `u ≠ w` and `outerBlock G C u` is disjoint from `outerBlock G C w`. -/
def disjointBlockMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (R : Type*)
    [Zero R] [One R] : Matrix { v : V // v ∉ C } { v : V // v ∉ C } R :=
  Matrix.of fun u w => if u ≠ w ∧ Disjoint (outerBlock G C u.1) (outerBlock G C w.1) then 1 else 0

/-- **Commutant Identity on `Γ₁(C)`**: for any 400-coclique `C` in Moore-57 and any commutative
ring `R`, the induced adjacency matrix `A₁` on `Γ₁(C) = { v // v ∉ C }` satisfies
`A₁ ^ 2 + A₁ = 49 • I + S`. -/
theorem coclique400_commutant_identity {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {C : Finset V} (hC : IsCoclique400 G C) (R : Type*) [CommRing R] :
    let A₁ : Matrix { v : V // v ∉ C } { v : V // v ∉ C } R :=
      (G.adjMatrix R).submatrix Subtype.val Subtype.val
    A₁ * A₁ + A₁ = (49 : R) • (1 : Matrix _ _ R) + disjointBlockMatrix G C R := by
  intro A₁
  ext u w
  simp only [A₁, disjointBlockMatrix, Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply]
  have hsq :
      (∑ k : { v : V // v ∉ C },
        (if G.Adj u.1 k.1 then (1 : R) else 0) * (if G.Adj k.1 w.1 then (1 : R) else 0)) =
        ((Finset.univ.filter (fun k : { v : V // v ∉ C } => G.Adj u.1 k.1 ∧ G.Adj w.1 k.1)).card : R) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : G.Adj u.1 k.1 <;> by_cases h2 : G.Adj w.1 k.1
    · simp [h1, h2, h2.symm]
    · have h2' : ¬ G.Adj k.1 w.1 := fun hk => h2 hk.symm
      simp [h1, h2, h2']
    · simp [h1, h2]
    · simp [h1, h2]
  rw [hsq]
  by_cases huw : u = w
  · subst huw
    have hcard :
        (Finset.univ.filter (fun k : { v : V // v ∉ C } => G.Adj u.1 k.1 ∧ G.Adj u.1 k.1)).card = 49 := by
      have hbij :
          (Finset.univ.filter (fun k : { v : V // v ∉ C } => G.Adj u.1 k.1 ∧ G.Adj u.1 k.1)).card =
            (G.neighborFinset u.1 \ C).card := by
        refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
        · intro k hk
          have hadj : G.Adj u.1 k.1 := (Finset.mem_filter.mp hk).2.1
          exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G u.1 k.1).mpr hadj, k.2⟩
        · intro k₁ _ k₂ _ h; exact Subtype.ext h
        · intro x hx
          have hmem := Finset.mem_sdiff.mp hx
          refine ⟨⟨x, hmem.2⟩, ?_, rfl⟩
          have hadj := (SimpleGraph.mem_neighborFinset G u.1 x).mp hmem.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hadj⟩
      rw [hbij]
      have h1 := Finset.card_sdiff_add_card_inter (G.neighborFinset u.1) C
      have hdeg : (G.neighborFinset u.1).card = 57 := by
        rw [G.card_neighborFinset_eq_degree, hG.regular u.1]
      have h8 : (G.neighborFinset u.1 ∩ C).card = 8 := outer_degree_eq_eight hG hC u.1 u.2
      omega
    rw [hcard]
    simp
  · by_cases hadj : G.Adj u.1 w.1
    · have hempty :
          Finset.univ.filter (fun k : { v : V // v ∉ C } => G.Adj u.1 k.1 ∧ G.Adj w.1 k.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _ ⟨h1, h2⟩
        exact hG.triangle_free u.1 w.1 k.1 hadj h2 h1
      have hdisj : Disjoint (outerBlock G C u.1) (outerBlock G C w.1) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        have h1 : G.Adj u.1 c := (SimpleGraph.mem_neighborFinset G u.1 c).mp (Finset.mem_inter.mp hc1).1
        have h2 : G.Adj w.1 c := (SimpleGraph.mem_neighborFinset G w.1 c).mp (Finset.mem_inter.mp hc2).1
        exact hG.triangle_free u.1 w.1 c hadj h2 h1
      rw [hempty, Finset.card_empty]
      simp [huw, hadj, hdisj]
    · have huw1 : u.1 ≠ w.1 := fun h => huw (Subtype.ext h)
      obtain ⟨z, ⟨huz, hwz⟩, huniq⟩ := hG.unique_common_neighbor u.1 w.1 huw1 hadj
      by_cases hzC : z ∈ C
      · have hempty :
            Finset.univ.filter (fun k : { v : V // v ∉ C } => G.Adj u.1 k.1 ∧ G.Adj w.1 k.1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro k _ ⟨h1, h2⟩
          have hkz : k.1 = z := huniq k.1 ⟨h1, h2⟩
          exact k.2 (hkz ▸ hzC)
        have hndisj : ¬ Disjoint (outerBlock G C u.1) (outerBlock G C w.1) := by
          rw [Finset.not_disjoint_iff]
          exact ⟨z,
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u.1 z).mpr huz, hzC⟩,
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w.1 z).mpr hwz, hzC⟩⟩
        rw [hempty, Finset.card_empty]
        simp [huw, hadj, hndisj]
      · have hsing :
            Finset.univ.filter (fun k : { v : V // v ∉ C } => G.Adj u.1 k.1 ∧ G.Adj w.1 k.1) =
              {⟨z, hzC⟩} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => Subtype.ext (huniq k.1 ⟨h1, h2⟩), fun h => h ▸ ⟨huz, hwz⟩⟩
        have hdisj : Disjoint (outerBlock G C u.1) (outerBlock G C w.1) := by
          rw [Finset.disjoint_left]
          intro c hc1 hc2
          have h1 : G.Adj u.1 c := (SimpleGraph.mem_neighborFinset G u.1 c).mp (Finset.mem_inter.mp hc1).1
          have h2 : G.Adj w.1 c := (SimpleGraph.mem_neighborFinset G w.1 c).mp (Finset.mem_inter.mp hc2).1
          have hcz : c = z := huniq c ⟨h1, h2⟩
          exact hzC (hcz ▸ (Finset.mem_inter.mp hc1).2)
        rw [hsing, Finset.card_singleton]
        simp [huw, hadj, hdisj]

/-- **Spectral Annihilation**: the indicator vector `1_C` of any 400-coclique lies in the kernel
of the eigenvalue-7 spectral projector `E_7`. -/
theorem projPos7Rat_mulVec_coclique400 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {C : Finset V} (hC : IsCoclique400 G C) :
    projPos7Rat G *ᵥ indicatorVec C = 0 := by
  have hA_mul : ∀ v : V, (G.adjMatrix ℚ *ᵥ indicatorVec C) v = if v ∈ C then 0 else 8 := by
    intro v
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, indicatorVec]
    have hsum :
        (∑ u : V, (if G.Adj v u then (1 : ℚ) else 0) * (if u ∈ C then 1 else 0)) =
          ((outerBlock G C v).card : ℚ) := by
      have hfilt : Finset.univ.filter (fun u : V => G.Adj v u ∧ u ∈ C) = outerBlock G C v := by
        ext u; simp [outerBlock, SimpleGraph.mem_neighborFinset]
      rw [← hfilt, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h1 : G.Adj v u <;> by_cases h2 : u ∈ C <;> simp [h1, h2]
    rw [hsum]
    by_cases hv : v ∈ C
    · have hempty : outerBlock G C v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have h1 := (SimpleGraph.mem_neighborFinset G v u).mp (Finset.mem_inter.mp hu).1
        have h2 := (Finset.mem_inter.mp hu).2
        exact hC.2 v hv u h2 h1
      simp [hv, hempty]
    · simp [hv, outer_degree_eq_eight hG hC v hv]
  have hJ_mul : ∀ v : V, (allOnes V ℚ *ᵥ indicatorVec C) v = 400 := by
    intro v
    simp only [Matrix.mulVec, dotProduct, allOnes_apply, one_mul, indicatorVec]
    have h1 : (∑ u : V, if u ∈ C then (1 : ℚ) else 0) = (C.card : ℚ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [h1, hC.1]
    norm_num
  rw [projPos7Rat_eq]
  funext v
  simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
    hA_mul v, hJ_mul v, indicatorVec]
  by_cases hv : v ∈ C
  · simp [hv]
  · simp [hv]; norm_num

/-- **Exact Bipartite Edge Count**: for any 400-coclique `C` and any subset `B` disjoint from `C`,
the number of edges between `C` and `B` is exactly `8 * |B|`. -/
theorem coclique400_edge_count {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {C B : Finset V} (hC : IsCoclique400 G C) (hdisj : Disjoint C B) :
    ((C ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card = 8 * B.card := by
  have hpart :
      ((C ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card =
        ∑ v ∈ B, (outerBlock G C v).card := by
    have hmaps : ∀ p ∈ (C ×ˢ B).filter (fun p => G.Adj p.1 p.2), p.2 ∈ B := fun p hp =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun v hv => ?_
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp2 := Finset.mem_filter.mp hp1.1
      have hprod := Finset.mem_product.mp hp2.1
      have hadj : G.Adj v p.1 := (hp1.2 ▸ hp2.2).symm
      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v p.1).mpr hadj, hprod.1⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext heq (h1.trans h2.symm)
    · intro u hu
      have hu_mem := Finset.mem_inter.mp hu
      have hadj : G.Adj u v := ((SimpleGraph.mem_neighborFinset G v u).mp hu_mem.1).symm
      refine ⟨(u, v), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu_mem.2, hv⟩, hadj⟩, rfl⟩
  rw [hpart]
  have h8 : ∀ v ∈ B, (outerBlock G C v).card = 8 := fun v hv =>
    outer_degree_eq_eight hG hC v (Finset.disjoint_right.mp hdisj hv)
  rw [Finset.sum_congr rfl h8, Finset.sum_const, smul_eq_mul, mul_comm]

end Coclique400

end Graphs.Moore57
