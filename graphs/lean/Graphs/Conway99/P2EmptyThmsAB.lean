import Graphs.Conway99.P2EmptyTheorems
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 `p = 2` Wave-50b Zero-Computer Theorems A & B (`V5-13`)

Formalizes both universal Wave-50b zero-computer `p = 2` (`InvolutionFrame`) theorems in pure
combinatorial / integer arithmetic (**zero floating point, zero `ℝ`, zero `√2`, zero
`native_decide`, zero `sorry`, zero extra axioms, zero edits to existing proofs**).

Remarkably, both theorems hold **unconditionally on EVERY `InvolutionFrame G t`** (without
even assuming `G_{L₂(3)} = ∅`, and hence in particular for all `n₁ ∈ [0, 21]` in
`G_{L₂(3)} = ∅`):

1. **Theorem A (`p2_zero_back_deg_hubPairCount_ne_four_and_le_three` — Universal Zero-Back-Degree
   `k_b ≠ 4` & `k_b ≤ 3`, pure `λ = 1, μ = 2`, ZERO spectral theory):**
   - For ANY distinct hubs `a ≠ b : Fin 7`, if `orbitQNat F (orbitIdxUnord a b false)
     (orbitIdxUnord a b true) = 0` and `p2HubDirDeg F b a = 0` (neither `S_{ab}` nor `O_{ab}` is
     matched at hub `b`), then `p2HubPairCount F b ≠ 4` (by the `8`-line `3 ≤ μ = 2` contradiction
     exhibiting `3` distinct common neighbors `{aL, u⁺, v⁻}` of non-adjacent `S_{ab}⁺` and
     `O_{ab}⁻`), and combining with `p2_hub_five_pairs_forces_sixth` (`k_b ≠ 5`) and `|Pb| ≤ 10`
     (`k_b ≠ 6`) forces **`p2HubPairCount F b ≤ 3`** unconditionally!
   - **Corollary A1:** `1 ≤ p2HubDirDeg F a b ∧ p2HubDirDeg F b a = 0 ⇒
     orbitQNat F S_{ab} O_{ab} = 0 ∧ p2HubPairCount F b ≤ 3`.
   - **Corollary A2:** **`p2HubPairCount F a = 6 ⇒ ∀ b ≠ a, p2HubDirDeg F a b = 2 ∧
     p2HubDirDeg F b a = 0 ∧ orbitQNat F S_{ab} O_{ab} = 0 ∧ p2HubPairCount F b ≤ 3`**.
   - **Corollary A3 (`n₁ = 21`):** `p2ShareOnePairCount F = 21 ∧ p2HubPairCount F b = 4 ⇒
     ∀ a ≠ b, 1 ≤ p2HubDirDeg F b a` (no isolated vertex `P₁` in any `k_b = 4` hub graph).

2. **Theorem B (`p2_twin_dirDeg_bound_and_sum_le_five` — Universal Twin-Pair Degree-Sum Bound
   `2 k_b - d(b → c) ≤ 4` & `k_b + k_c ≤ 5`):**
   - Unconditional disjointness bound `p2HubDirDeg F b c + p2HubDirDeg F c b ≤ 2` (`b ≠ c`).
   - For ANY Twin `Twin(a; b, c)` (`b ≠ a`, `c ≠ a`, `b ≠ c`), refining `P2RCycleMMinusKernel`
     (`r = 2`) with `Q(w, S_{ab}) + Q(w, O_{ab}) = 0` on both `{b, c}` orbits yields
     **`2 * p2HubPairCount F b ≤ 4 + p2HubDirDeg F b c`**,
     **`2 * p2HubPairCount F c ≤ 4 + p2HubDirDeg F c b`**,
     **`p2HubPairCount F b + p2HubPairCount F c ≤ 5`**, and
     **`p2HubPairCount F b = 3 ⇒ p2HubDirDeg F b c = 2 ∧ p2HubDirDeg F c b = 0 ∧
     p2HubPairCount F c ≤ 2`**.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section P2EmptyThmsABDefs

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

open Classical in
/-- Directed hub degree `d(b → a) ∈ {0, 1, 2}`: the number of orbits on `{a, b}` that are matched
in a `|∩| = 1` `q₂`-pair at hub `b`. -/
noncomputable def p2HubDirDeg (F : InvolutionFrame G t) (b a : Fin 7) : ℕ :=
  ((hubShareOneOrbits F b).filter fun u => orbitTouch a u = true).card

private lemma ab_orbitTouch_card (a : Fin 7) :
    ((Finset.univ : Finset (Fin 42)).filter fun w => orbitTouch a w = true).card = 12 :=
  (by decide : ∀ i : Fin 7,
    ((Finset.univ : Finset (Fin 42)).filter fun w => orbitTouch i w = true).card = 12) a

private lemma ab_orbitIdxUnord_comm (i j : Fin 7) (s : Bool) :
    orbitIdxUnord i j s = orbitIdxUnord j i s := by
  revert i j s; decide

private lemma ab_orbitIdxUnord_orbitTable (u : Fin 42) :
    orbitIdxUnord (orbitI u) (orbitJ u) (orbitSide u) = u := by
  revert u; decide

private lemma ab_orbitIdxUnord_pair_eq {i j : Fin 7} (hij : i ≠ j) (s : Bool) :
    ({orbitI (orbitIdxUnord i j s), orbitJ (orbitIdxUnord i j s)} : Finset (Fin 7)) = {i, j} := by
  revert i j s hij; decide

private lemma ab_orbitIdxUnord_side {i j : Fin 7} (hij : i ≠ j) (s : Bool) :
    orbitSide (orbitIdxUnord i j s) = s := by
  revert i j s hij; decide

private lemma ab_orbitTouch_orbitIdxUnord {i j p : Fin 7} (hij : i ≠ j) (s : Bool) :
    orbitTouch p (orbitIdxUnord i j s) = true ↔ p = i ∨ p = j := by
  rw [orbitTouch_iff]
  have hm : p ∈ ({orbitI (orbitIdxUnord i j s), orbitJ (orbitIdxUnord i j s)} : Finset (Fin 7)) ↔
      p ∈ ({i, j} : Finset (Fin 7)) := by rw [ab_orbitIdxUnord_pair_eq hij s]
  simpa [eq_comm] using hm

private lemma ab_orbitIdxUnord_ne_not {i j : Fin 7} (hij : i ≠ j) (s : Bool) :
    orbitIdxUnord i j s ≠ orbitIdxUnord i j (!s) := by
  intro h
  have hs := congrArg orbitSide h
  rw [ab_orbitIdxUnord_side hij s, ab_orbitIdxUnord_side hij (!s)] at hs
  cases s <;> simp at hs

private lemma ab_orbitIdxUnord_eq_iff {a b₁ b₂ : Fin 7} (h1 : a ≠ b₁) (h2 : a ≠ b₂)
    (s₁ s₂ : Bool) :
    orbitIdxUnord a b₁ s₁ = orbitIdxUnord a b₂ s₂ ↔ b₁ = b₂ ∧ s₁ = s₂ := by
  revert a b₁ b₂ s₁ s₂ h1 h2; decide

private lemma ab_pair_orbits_filter {a b : Fin 7} (hab : a ≠ b) :
    ((Finset.univ : Finset (Fin 42)).filter fun w =>
        orbitTouch b w = true ∧ orbitTouch a w = true) =
      {orbitIdxUnord a b false, orbitIdxUnord a b true} := by
  revert a b hab; decide

private lemma ab_same_ij_iff_pair_eq {u v : Fin 42} :
    (orbitI u = orbitI v ∧ orbitJ u = orbitJ v) ↔
      ({orbitI u, orbitJ u} : Finset (Fin 7)) = {orbitI v, orbitJ v} := by
  revert u v; decide

private lemma ab_p2HubDirDeg_eq_inter_card (F : InvolutionFrame G t) {b a : Fin 7} (hba : b ≠ a) :
    p2HubDirDeg F b a =
      (hubShareOneOrbits F b ∩ {orbitIdxUnord a b false, orbitIdxUnord a b true}).card := by
  classical
  dsimp only [p2HubDirDeg]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨hu, hta⟩
    have htb : orbitTouch b u = true := (Finset.mem_filter.mp hu).2.1
    have hm : u ∈ ({orbitIdxUnord a b false, orbitIdxUnord a b true} : Finset (Fin 42)) := by
      rw [← ab_pair_orbits_filter hba.symm]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htb, hta⟩
    exact ⟨hu, hm⟩
  · rintro ⟨hu, hm⟩
    rw [← ab_pair_orbits_filter hba.symm] at hm
    exact ⟨hu, (Finset.mem_filter.mp hm).2.2⟩

private lemma ab_p2HubDirDeg_add_le_two (F : InvolutionFrame G t) {b c : Fin 7} (hbc : b ≠ c) :
    p2HubDirDeg F b c + p2HubDirDeg F c b ≤ 2 := by
  classical
  rw [ab_p2HubDirDeg_eq_inter_card F hbc, ab_p2HubDirDeg_eq_inter_card F hbc.symm]
  have hpair_comm : ({orbitIdxUnord c b false, orbitIdxUnord c b true} : Finset (Fin 42)) =
      {orbitIdxUnord b c false, orbitIdxUnord b c true} := by
    rw [ab_orbitIdxUnord_comm c b false, ab_orbitIdxUnord_comm c b true]
  rw [hpair_comm]
  let Pbc : Finset (Fin 42) := {orbitIdxUnord b c false, orbitIdxUnord b c true}
  have hdisj_hub : Disjoint (hubShareOneOrbits F b) (hubShareOneOrbits F c) :=
    hubShareOneOrbits_pairwiseDisjoint F (Finset.mem_coe.mpr (Finset.mem_univ b))
      (Finset.mem_coe.mpr (Finset.mem_univ c)) hbc
  have hdisj : Disjoint (hubShareOneOrbits F b ∩ Pbc) (hubShareOneOrbits F c ∩ Pbc) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
      Finset.disjoint_left.mp hdisj_hub (Finset.mem_inter.mp hx₁).1 (Finset.mem_inter.mp hx₂).1
  rw [← Finset.card_union_of_disjoint hdisj]
  have hsub : (hubShareOneOrbits F b ∩ Pbc) ∪ (hubShareOneOrbits F c ∩ Pbc) ⊆ Pbc :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  calc ((hubShareOneOrbits F b ∩ Pbc) ∪ (hubShareOneOrbits F c ∩ Pbc)).card
      ≤ Pbc.card := Finset.card_le_card hsub
    _ = 2 := Finset.card_pair (ab_orbitIdxUnord_ne_not hbc false)

private lemma ab_notMem_hubShareOneOrbits_of_dirDeg_zero (F : InvolutionFrame G t)
    {b a : Fin 7} (hba : b ≠ a) (h0 : p2HubDirDeg F b a = 0) (s : Bool) :
    orbitIdxUnord a b s ∉ hubShareOneOrbits F b := by
  classical
  rw [ab_p2HubDirDeg_eq_inter_card F hba, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
  intro hm
  exact h0 (orbitIdxUnord a b s) (Finset.mem_inter.mpr ⟨hm, by cases s <;> simp⟩)

private lemma ab_orbitQNat_eq_zero_of_dirDeg_pos (F : InvolutionFrame G t)
    {a b : Fin 7} (hab : a ≠ b) (hpos : 1 ≤ p2HubDirDeg F a b) :
    orbitQNat F (orbitIdxUnord a b false) (orbitIdxUnord a b true) = 0 := by
  classical
  rw [ab_p2HubDirDeg_eq_inter_card F hab] at hpos
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
  rcases Finset.mem_inter.mp hu with ⟨huP, huPair⟩
  obtain ⟨hta, htv, hne_ij⟩ := (Finset.mem_filter.mp huP).2
  let v := orbitQ2Partner F u
  have hq : IsOrbitQ2 F u v := orbitQ2Partner_spec F u
  have hzc := (p2_indexSharing_q2_zero_other_touching F hta htv hq).2
  have hu_ne : orbitIdxUnord b a false ≠ orbitIdxUnord b a true := ab_orbitIdxUnord_ne_not hab.symm false
  have hpair_ne_v : ∀ w : Fin 42,
      w ∈ ({orbitIdxUnord b a false, orbitIdxUnord b a true} : Finset (Fin 42)) → w ≠ v := by
    intro w hw heq
    apply hne_ij
    rw [ab_same_ij_iff_pair_eq]
    change ({orbitI u, orbitJ u} : Finset (Fin 7)) = {orbitI v, orbitJ v}
    rw [← heq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at huPair hw
    rcases huPair with hu0 | hu0 <;> rcases hw with hw0 | hw0 <;>
      simp only [hu0, hw0, ab_orbitIdxUnord_pair_eq hab.symm]
  simp only [Finset.mem_insert, Finset.mem_singleton] at huPair
  rcases huPair with rfl | rfl
  · have ht1 : orbitTouch a (orbitIdxUnord b a true) = true :=
      (ab_orbitTouch_orbitIdxUnord hab.symm true).mpr (Or.inr rfl)
    have h0 := (hzc (orbitIdxUnord b a true) ht1 hu_ne.symm (hpair_ne_v _ (by simp))).1
    rw [ab_orbitIdxUnord_comm a b false, ab_orbitIdxUnord_comm a b true, orbitQNat_symm]
    exact h0
  · have ht0 : orbitTouch a (orbitIdxUnord b a false) = true :=
      (ab_orbitTouch_orbitIdxUnord hab.symm false).mpr (Or.inr rfl)
    have h0 := (hzc (orbitIdxUnord b a false) ht0 hu_ne (hpair_ne_v _ (by simp))).1
    rw [ab_orbitIdxUnord_comm a b false, ab_orbitIdxUnord_comm a b true]
    exact h0

private lemma ab_hubShareOneOrbits_closed (F : InvolutionFrame G t) (b : Fin 7) :
    ∀ w ∈ hubShareOneOrbits F b, ∃ w' ∈ hubShareOneOrbits F b, IsOrbitQ2 F w w' := by
  intro w hw
  obtain ⟨htw, htv, hne⟩ := (Finset.mem_filter.mp hw).2
  refine ⟨orbitQ2Partner F w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htv, ?_, ?_⟩,
    orbitQ2Partner_spec F w⟩
  · rw [orbitQ2Partner_invol]; exact htw
  · rw [orbitQ2Partner_invol]; exact fun ⟨h1, h2⟩ => hne ⟨h1.symm, h2.symm⟩

/-! ### Section 2: `bPlus` / `bMinus` Canonical Representatives & Theorem A (`3 ≤ μ = 2`) -/

/-- The unique vertex of `orbitSet F x` adjacent to `F.edge b false` (for `orbitTouch b x = true`). -/
private noncomputable def bPlus (F : InvolutionFrame G t) (b : Fin 7) (x : Fin 42) : V :=
  if G.Adj (F.edge b false) (orbitRep F x) then orbitRep F x else t (orbitRep F x)

private lemma bPlus_mem_orbitSet (F : InvolutionFrame G t) (b : Fin 7) (x : Fin 42) :
    bPlus F b x ∈ orbitSet F x := by
  unfold bPlus
  split_ifs <;> simp [orbitSet]

private lemma bMinus_mem_orbitSet (F : InvolutionFrame G t) (b : Fin 7) (x : Fin 42) :
    t (bPlus F b x) ∈ orbitSet F x :=
  (orbitSet_t_mem F x).mpr (bPlus_mem_orbitSet F b x)

private lemma bPlus_mem_gamma2 (F : InvolutionFrame G t) (b : Fin 7) (x : Fin 42) :
    bPlus F b x ∈ gamma2 G F.v₀ := by
  rw [gamma2_eq_biUnion_orbitSet]
  exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, bPlus_mem_orbitSet F b x⟩

private lemma bMinus_mem_gamma2 (F : InvolutionFrame G t) (b : Fin 7) (x : Fin 42) :
    t (bPlus F b x) ∈ gamma2 G F.v₀ := by
  rw [gamma2_eq_biUnion_orbitSet]
  exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, bMinus_mem_orbitSet F b x⟩

private lemma bPlus_adj_edge_false (F : InvolutionFrame G t) {b : Fin 7} {x : Fin 42}
    (hx : orbitTouch b x = true) : G.Adj (F.edge b false) (bPlus F b x) := by
  unfold bPlus
  split_ifs with h
  · exact h
  · have hspec := zVert_spec F (orbitI_ne_orbitJ x) false (orbitSide x)
    rcases (orbitTouch_iff b x).mp hx with hi | hj
    · exfalso; exact h (hi ▸ hspec.2.1)
    · cases hside : orbitSide x
      · exfalso; exact h (hj ▸ hside ▸ hspec.2.2)
      · have h2 : G.Adj (F.edge b true) (orbitRep F x) := by
          unfold orbitRep; rw [← hj, ← hside]; exact hspec.2.2
        have ht2 := t.map_rel_iff.mpr h2
        rw [F.edge_swap b true] at ht2
        simpa using ht2

private lemma bMinus_adj_edge_true (F : InvolutionFrame G t) {b : Fin 7} {x : Fin 42}
    (hx : orbitTouch b x = true) : G.Adj (F.edge b true) (t (bPlus F b x)) := by
  have h := t.map_rel_iff.mpr (bPlus_adj_edge_false F hx)
  rw [F.edge_swap b false] at h
  exact h

private lemma gamma2_nadj_v0 (F : InvolutionFrame G t) {z : V} (hz : z ∈ gamma2 G F.v₀) :
    ¬ G.Adj F.v₀ z := by
  simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
    SimpleGraph.mem_neighborFinset, true_and, not_or] at hz
  exact hz.2

private lemma gamma2_ne_v0 (F : InvolutionFrame G t) {z : V} (hz : z ∈ gamma2 G F.v₀) :
    z ≠ F.v₀ := by
  simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
    SimpleGraph.mem_neighborFinset, true_and, not_or] at hz
  exact hz.1

private lemma gamma2_ne_edge (F : InvolutionFrame G t) {z : V} (hz : z ∈ gamma2 G F.v₀)
    (i : Fin 7) (s : Bool) : z ≠ F.edge i s := by
  intro heq; subst heq; exact gamma2_nadj_v0 F hz (F.edge_adj i s)

private lemma bPlus_nadj_edge_true (F : InvolutionFrame G t) {b : Fin 7} {x : Fin 42}
    (hx : orbitTouch b x = true) : ¬ G.Adj (F.edge b true) (bPlus F b x) := by
  intro hadj
  have h1 := triMate_eq_of_adj F.hG.srg (F.edge_adj_edge_same b false)
    (G.adj_symm (F.edge_adj b false)) (G.adj_symm (F.edge_adj b true))
  have h2 := triMate_eq_of_adj F.hG.srg (F.edge_adj_edge_same b false)
    (bPlus_adj_edge_false F hx) hadj
  exact gamma2_ne_v0 F (bPlus_mem_gamma2 F b x) (h2.trans h1.symm)

private lemma bMinus_nadj_edge_false (F : InvolutionFrame G t) {b : Fin 7} {x : Fin 42}
    (hx : orbitTouch b x = true) : ¬ G.Adj (F.edge b false) (t (bPlus F b x)) := by
  intro hadj
  have h := t.map_rel_iff.mpr hadj
  rw [F.edge_swap b false, F.ht2] at h
  exact bPlus_nadj_edge_true F hx h

private lemma bPlus_eq_of_mem_orbitSet_adj_false (F : InvolutionFrame G t) {b : Fin 7} {x : Fin 42}
    (hx : orbitTouch b x = true) {z : V} (hz : z ∈ orbitSet F x)
    (hadj : G.Adj (F.edge b false) z) : z = bPlus F b x := by
  have hpair : ({bPlus F b x, t (bPlus F b x)} : Finset V) = orbitSet F x := by
    have hne : bPlus F b x ≠ t (bPlus F b x) := by
      unfold bPlus
      split_ifs
      · exact orbitRep_ne_t F x
      · rw [F.ht2]; exact (orbitRep_ne_t F x).symm
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hne, orbitSet_card])
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact bPlus_mem_orbitSet F b x
    · exact bMinus_mem_orbitSet F b x
  rw [← hpair] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · rfl
  · exact (bMinus_nadj_edge_false F hx hadj).elim

private lemma bMinus_eq_of_mem_orbitSet_adj_true (F : InvolutionFrame G t) {b : Fin 7} {x : Fin 42}
    (hx : orbitTouch b x = true) {z : V} (hz : z ∈ orbitSet F x)
    (hadj : G.Adj (F.edge b true) z) : z = t (bPlus F b x) := by
  have ht_adj : G.Adj (F.edge b false) (t z) := by
    have h := t.map_rel_iff.mpr hadj
    rw [F.edge_swap b true] at h; simpa using h
  have htz := bPlus_eq_of_mem_orbitSet_adj_false F hx ((orbitSet_t_mem F x).mpr hz) ht_adj
  rw [← F.ht2 z, htz]

private lemma exists_orbit_bPlus_of_adj_edge_false (F : InvolutionFrame G t) (b : Fin 7) {z : V}
    (hz : z ∈ gamma2 G F.v₀) (hadj : G.Adj (F.edge b false) z) :
    ∃ w : Fin 42, orbitTouch b w = true ∧ z = bPlus F b w := by
  rw [gamma2_eq_biUnion_orbitSet] at hz
  obtain ⟨w, _, hzw⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨s, rfl⟩ := (mem_orbitSet_iff F w z).mp hzw
  have hmem : F.edge b false ∈ G.neighborFinset (orbitVert F w s) ∩ G.neighborFinset F.v₀ :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hadj),
      (SimpleGraph.mem_neighborFinset G _ _).mpr (F.edge_adj b false)⟩
  rw [orbitVert_eq_zVert, zVert_neighbors_in_N0 F (orbitI_ne_orbitJ w)] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have htb : orbitTouch b w = true := by
    rw [orbitTouch_iff]
    rcases hmem with h | h
    · left
      have h' : Function.uncurry F.edge (b, false) = Function.uncurry F.edge (orbitI w, s) := h
      exact (Prod.mk.inj (F.edge_inj h')).1.symm
    · right
      have h' : Function.uncurry F.edge (b, false) =
          Function.uncurry F.edge (orbitJ w, xor s (orbitSide w)) := h
      exact (Prod.mk.inj (F.edge_inj h')).1.symm
  exact ⟨w, htb, bPlus_eq_of_mem_orbitSet_adj_false F htb hzw hadj⟩

private lemma exists_orbit_bMinus_of_adj_edge_true (F : InvolutionFrame G t) (b : Fin 7) {z : V}
    (hz : z ∈ gamma2 G F.v₀) (hadj : G.Adj (F.edge b true) z) :
    ∃ w : Fin 42, orbitTouch b w = true ∧ z = t (bPlus F b w) := by
  have htz_g2 : t z ∈ gamma2 G F.v₀ := by
    rw [gamma2_eq_biUnion_orbitSet] at hz ⊢
    obtain ⟨w, _, hzw⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, (orbitSet_t_mem F w).mpr hzw⟩
  have htz_adj : G.Adj (F.edge b false) (t z) := by
    have h := t.map_rel_iff.mpr hadj
    rw [F.edge_swap b true] at h; simpa using h
  obtain ⟨w, htb, htz_eq⟩ := exists_orbit_bPlus_of_adj_edge_false F b htz_g2 htz_adj
  exact ⟨w, htb, by rw [← F.ht2 z, htz_eq]⟩

private lemma bPlus_s_ab_and_bMinus_o_ab_adj_aL (F : InvolutionFrame G t)
    {a b : Fin 7} (hab : a ≠ b) :
    G.Adj (F.edge a false) (bPlus F b (orbitIdxUnord a b false)) ∧
    G.Adj (F.edge a false) (t (bPlus F b (orbitIdxUnord a b true))) := by
  have hs_spec := zVert_spec F hab false false
  have ho_spec := zVert_spec F hab false true
  have hs_tb : orbitTouch b (orbitIdxUnord a b false) = true :=
    (ab_orbitTouch_orbitIdxUnord hab false).mpr (Or.inr rfl)
  have ho_tb : orbitTouch b (orbitIdxUnord a b true) = true :=
    (ab_orbitTouch_orbitIdxUnord hab true).mpr (Or.inr rfl)
  have hs_mem : zVert F a false b false ∈ orbitSet F (orbitIdxUnord a b false) := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h1 : orbitIdxUnord a b false = orbitIdx a b false := ite_eq_left hlt
      have ht := orbitTable_orbitIdx hlt false
      have hrep : orbitRep F (orbitIdxUnord a b false) = zVert F a false b false := by
        dsimp only [orbitRep, orbitI, orbitJ, orbitSide]; rw [h1, ht]
      rw [← hrep]; simp [orbitSet]
    · have h1 : orbitIdxUnord a b false = orbitIdx b a false := ite_eq_right (not_lt_of_gt hgt)
      have ht := orbitTable_orbitIdx hgt false
      have hrep : orbitRep F (orbitIdxUnord a b false) = zVert F b false a false := by
        dsimp only [orbitRep, orbitI, orbitJ, orbitSide]; rw [h1, ht]
      have heq : zVert F a false b false = orbitRep F (orbitIdxUnord a b false) := by
        rw [hrep, zVert_eq_iff F hab hab.symm]; right; simp
      rw [heq]; simp [orbitSet]
  have ho_mem : zVert F a false b true ∈ orbitSet F (orbitIdxUnord a b true) := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h1 : orbitIdxUnord a b true = orbitIdx a b true := ite_eq_left hlt
      have ht := orbitTable_orbitIdx hlt true
      have hrep : orbitRep F (orbitIdxUnord a b true) = zVert F a false b true := by
        dsimp only [orbitRep, orbitI, orbitJ, orbitSide]; rw [h1, ht]
      rw [← hrep]; simp [orbitSet]
    · have h1 : orbitIdxUnord a b true = orbitIdx b a true := ite_eq_right (not_lt_of_gt hgt)
      have ht := orbitTable_orbitIdx hgt true
      have hrep : orbitRep F (orbitIdxUnord a b true) = zVert F b false a true := by
        dsimp only [orbitRep, orbitI, orbitJ, orbitSide]; rw [h1, ht]
      have heq : zVert F a false b true = t (orbitRep F (orbitIdxUnord a b true)) := by
        rw [hrep, zVert_t_apply F hab.symm false true, zVert_eq_iff F hab hab.symm]
        right; simp
      rw [heq]; simp [orbitSet]
  have hs_eq := bPlus_eq_of_mem_orbitSet_adj_false F hs_tb hs_mem hs_spec.2.2
  have ho_eq := bMinus_eq_of_mem_orbitSet_adj_true F ho_tb ho_mem ho_spec.2.2
  exact ⟨hs_eq ▸ hs_spec.2.1, ho_eq ▸ ho_spec.2.1⟩

private lemma isOrbitQ2_of_adj_bPlus_and_bMinus (F : InvolutionFrame G t) {b : Fin 7} {x y : Fin 42}
    (z : V) (hz : z ∈ orbitSet F x)
    (h1 : G.Adj z (bPlus F b y)) (h2 : G.Adj z (t (bPlus F b y))) :
    IsOrbitQ2 F x y := by
  have hne : bPlus F b y ≠ t (bPlus F b y) := by
    unfold bPlus; split_ifs
    · exact orbitRep_ne_t F y
    · rw [F.ht2]; exact (orbitRep_ne_t F y).symm
  have hsub : ({bPlus F b y, t (bPlus F b y)} : Finset V) ⊆
      G.neighborFinset z ∩ orbitSet F y := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h1,
        bPlus_mem_orbitSet F b y⟩
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h2,
        bMinus_mem_orbitSet F b y⟩
  have hcard_ge : 2 ≤ (G.neighborFinset z ∩ orbitSet F y).card := by
    calc 2 = ({bPlus F b y, t (bPlus F b y)} : Finset V).card := (Finset.card_pair hne).symm
      _ ≤ (G.neighborFinset z ∩ orbitSet F y).card := Finset.card_le_card hsub
  have hq_ge : 2 ≤ orbitQNat F x y := by
    simp only [orbitSet, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hcard_ge
    · rw [← orbitQNat_t_rep F x y]; exact hcard_ge
  have hq_le := orbitQNat_le_two F x y
  exact (isOrbitQ2_iff_orbitQNat_eq_two F x y).mpr (by omega)

private lemma mem_gamma2_of_adj_edge_ne (F : InvolutionFrame G t) {b : Fin 7} {s : Bool} {z : V}
    (hadj : G.Adj (F.edge b s) z) (hne0 : z ≠ F.v₀) (hnet : z ≠ F.edge b (!s)) :
    z ∈ gamma2 G F.v₀ := by
  simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
    SimpleGraph.mem_neighborFinset, true_and, not_or]
  refine ⟨hne0, fun hadj0 => ?_⟩
  have hmem : z ∈ Finset.univ.image (Function.uncurry F.edge) := by
    rw [← F.neighborFinset_v0_eq]
    exact (SimpleGraph.mem_neighborFinset G F.v₀ z).mpr hadj0
  obtain ⟨⟨k, sk⟩, _, rfl⟩ := Finset.mem_image.mp hmem
  by_cases hkb : b = k
  · subst hkb
    cases s <;> cases sk
    · exact G.ne_of_adj hadj rfl
    · exact hnet rfl
    · exact hnet rfl
    · exact G.ne_of_adj hadj rfl
  · exact F.edge_not_adj_of_ne hkb s sk hadj

/-- **Core Theorem A (`3 ≤ μ = 2`):** On ANY `InvolutionFrame G t`, for ANY `a ≠ b : Fin 7`,
if `Q(S_{ab}, O_{ab}) = 0` and `d(b → a) = 0`, then `p2HubPairCount F b ≠ 4`. -/
private lemma p2_zero_back_deg_hubPairCount_ne_four (F : InvolutionFrame G t)
    {a b : Fin 7} (hab : a ≠ b)
    (hq0 : orbitQNat F (orbitIdxUnord a b false) (orbitIdxUnord a b true) = 0)
    (hd0 : p2HubDirDeg F b a = 0) :
    p2HubPairCount F b ≠ 4 := by
  intro hk4
  let s_ab := orbitIdxUnord a b false
  let o_ab := orbitIdxUnord a b true
  have hso_ne : s_ab ≠ o_ab := ab_orbitIdxUnord_ne_not hab false
  have hs_tb : orbitTouch b s_ab = true := (ab_orbitTouch_orbitIdxUnord hab false).mpr (Or.inr rfl)
  have ho_tb : orbitTouch b o_ab = true := (ab_orbitTouch_orbitIdxUnord hab true).mpr (Or.inr rfl)
  let Ab : Finset (Fin 42) := Finset.univ.filter fun w => orbitTouch b w = true
  let Pb : Finset (Fin 42) := hubShareOneOrbits F b
  have hAb12 : Ab.card = 12 := ab_orbitTouch_card b
  have hPb8 : Pb.card = 8 := by
    have h := card_hubShareOneOrbits_eq_two_mul F b
    change Pb.card = 2 * p2HubPairCount F b at h; omega
  have hs_notP : s_ab ∉ Pb := ab_notMem_hubShareOneOrbits_of_dirDeg_zero F hab.symm hd0 false
  have ho_notP : o_ab ∉ Pb := ab_notMem_hubShareOneOrbits_of_dirDeg_zero F hab.symm hd0 true
  have hPb_sub : Pb ⊆ Ab := fun w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
  have hso_sub : ({s_ab, o_ab} : Finset (Fin 42)) ⊆ Ab := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_tb⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho_tb⟩
  have hdisj_Pso : Disjoint Pb {s_ab, o_ab} := by
    rw [Finset.disjoint_right]; intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl; exact hs_notP; exact ho_notP
  let Rem : Finset (Fin 42) := Ab \ (Pb ∪ {s_ab, o_ab})
  have hRem_card : Rem.card = 2 := by
    have hsub : Pb ∪ {s_ab, o_ab} ⊆ Ab := Finset.union_subset hPb_sub hso_sub
    have h : Rem.card + (Pb ∪ {s_ab, o_ab}).card = Ab.card := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint hdisj_Pso, Finset.card_pair hso_ne, hPb8, hAb12] at h
    omega
  -- Helper: any `b`-orbit adjacent to `s_ab` or `o_ab` must lie in `Rem`
  have hPb_zero : ∀ w ∈ Pb, orbitQNat F w s_ab = 0 ∧ orbitQNat F w o_ab = 0 := by
    intro w hw
    obtain ⟨hwb, hvb, _⟩ := (Finset.mem_filter.mp hw).2
    let w' := orbitQ2Partner F w
    have hq := orbitQ2Partner_spec F w
    have hw'_in : w' ∈ Pb := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb, ?_, ?_⟩
      · rw [orbitQ2Partner_invol]; exact hwb
      · rw [orbitQ2Partner_invol]
        have hne := (Finset.mem_filter.mp hw).2.2.2
        exact fun ⟨x, y⟩ => hne ⟨x.symm, y.symm⟩
    have hzc := (p2_indexSharing_q2_zero_other_touching F hwb hvb hq).2
    have h1 := (hzc s_ab hs_tb (fun h => hs_notP (h ▸ hw)) (fun h => hs_notP (h ▸ hw'_in))).1
    have h2 := (hzc o_ab ho_tb (fun h => ho_notP (h ▸ hw)) (fun h => ho_notP (h ▸ hw'_in))).1
    exact ⟨orbitQNat_symm F w s_ab ▸ h1, orbitQNat_symm F w o_ab ▸ h2⟩
  have h_mem_Rem_of_adj_s : ∀ {w : Fin 42}, orbitTouch b w = true →
      ∀ {x y : V}, x ∈ orbitSet F s_ab → y ∈ orbitSet F w → G.Adj x y → w ∈ Rem := by
    intro w hwb x y hx hy hadj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb⟩, ?_⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun hwP => ?_, fun hws => ?_, fun hwo => ?_⟩
    · exact (p2_no_edges_of_orbitQNat_eq_zero F (hPb_zero w hwP).1).1 y hy x hx (G.adj_symm hadj)
    · subst hws
      exact (p2_no_edges_of_orbitQNat_eq_zero F (orbitQNat_self_eq_zero F s_ab)).1 x hx y hy hadj
    · subst hwo
      exact (p2_no_edges_of_orbitQNat_eq_zero F hq0).1 x hx y hy hadj
  have h_mem_Rem_of_adj_o : ∀ {w : Fin 42}, orbitTouch b w = true →
      ∀ {x y : V}, x ∈ orbitSet F o_ab → y ∈ orbitSet F w → G.Adj x y → w ∈ Rem := by
    intro w hwb x y hx hy hadj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb⟩, ?_⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun hwP => ?_, fun hws => ?_, fun hwo => ?_⟩
    · exact (p2_no_edges_of_orbitQNat_eq_zero F (hPb_zero w hwP).2).1 y hy x hx (G.adj_symm hadj)
    · subst hws
      exact (p2_no_edges_of_orbitQNat_eq_zero F hq0).1 y hy x hx (G.adj_symm hadj)
    · subst hwo
      exact (p2_no_edges_of_orbitQNat_eq_zero F (orbitQNat_self_eq_zero F o_ab)).1 x hx y hy hadj
  -- Any `q₂`-pair `(s_ab, w)` or `(o_ab, w)` with `w ∈ Rem` contradicts `s_ab, o_ab ∉ Pb`
  have h_not_q2_s : ∀ {w : Fin 42}, w ∈ Rem → ¬ IsOrbitQ2 F s_ab w := by
    intro w hw hq
    apply hs_notP
    have hwb : orbitTouch b w = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
    have hnot : w ≠ s_ab ∧ w ≠ o_ab := by
      have h := (Finset.mem_sdiff.mp hw).2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact ⟨h.2.1, h.2.2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_tb,
      orbitQ2Partner_eq_of_isOrbitQ2 F hq ▸ hwb, ?_⟩
    rw [orbitQ2Partner_eq_of_isOrbitQ2 F hq, ab_same_ij_iff_pair_eq]
    intro hpeq
    have hpair_w : ({orbitI w, orbitJ w} : Finset (Fin 7)) = {a, b} := by
      rw [← hpeq, ab_orbitIdxUnord_pair_eq hab false]
    have hwa : orbitTouch a w = true := by
      rw [orbitTouch_iff]
      have hm : a ∈ ({orbitI w, orbitJ w} : Finset (Fin 7)) := hpair_w ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h; exact Or.inl h.symm; exact Or.inr h.symm
    have hm : w ∈ ({s_ab, o_ab} : Finset (Fin 42)) := by
      rw [← ab_pair_orbits_filter hab]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb, hwa⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl; exact hnot.1 rfl; exact hnot.2 rfl
  have h_not_q2_o : ∀ {w : Fin 42}, w ∈ Rem → ¬ IsOrbitQ2 F o_ab w := by
    intro w hw hq
    apply ho_notP
    have hwb : orbitTouch b w = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
    have hnot : w ≠ s_ab ∧ w ≠ o_ab := by
      have h := (Finset.mem_sdiff.mp hw).2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact ⟨h.2.1, h.2.2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho_tb,
      orbitQ2Partner_eq_of_isOrbitQ2 F hq ▸ hwb, ?_⟩
    rw [orbitQ2Partner_eq_of_isOrbitQ2 F hq, ab_same_ij_iff_pair_eq]
    intro hpeq
    have hpair_w : ({orbitI w, orbitJ w} : Finset (Fin 7)) = {a, b} := by
      rw [← hpeq, ab_orbitIdxUnord_pair_eq hab true]
    have hwa : orbitTouch a w = true := by
      rw [orbitTouch_iff]
      have hm : a ∈ ({orbitI w, orbitJ w} : Finset (Fin 7)) := hpair_w ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h; exact Or.inl h.symm; exact Or.inr h.symm
    have hm : w ∈ ({s_ab, o_ab} : Finset (Fin 42)) := by
      rw [← ab_pair_orbits_filter hab]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb, hwa⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl; exact hnot.1 rfl; exact hnot.2 rfl
  -- Step 1 (`λ = 1` at `bL`): `s_ab⁺ ~ u⁺` for some `u ∈ Rem`
  have hcm1 : (G.neighborFinset (F.edge b false) ∩ G.neighborFinset (bPlus F b s_ab)).card = 1 :=
    F.hG.srg.adj_common (bPlus_adj_edge_false F hs_tb)
  obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp (hcm1 ▸ Nat.zero_lt_one)
  rcases Finset.mem_inter.mp hz₁ with ⟨hz₁_bL, hz₁_s⟩
  have hadj_bL_z1 : G.Adj (F.edge b false) z₁ := (SimpleGraph.mem_neighborFinset G _ _).mp hz₁_bL
  have hadj_s_z1 : G.Adj (bPlus F b s_ab) z₁ := (SimpleGraph.mem_neighborFinset G _ _).mp hz₁_s
  have hz1_ne0 : z₁ ≠ F.v₀ := fun h =>
    gamma2_nadj_v0 F (bPlus_mem_gamma2 F b s_ab) (G.adj_symm (h ▸ hadj_s_z1))
  have hz1_nebR : z₁ ≠ F.edge b true := fun h =>
    bPlus_nadj_edge_true F hs_tb (G.adj_symm (h ▸ hadj_s_z1))
  obtain ⟨u, hu_tb, rfl⟩ := exists_orbit_bPlus_of_adj_edge_false F b
    (mem_gamma2_of_adj_edge_ne F hadj_bL_z1 hz1_ne0 hz1_nebR) hadj_bL_z1
  have hu_Rem : u ∈ Rem :=
    h_mem_Rem_of_adj_s hu_tb (bPlus_mem_orbitSet F b s_ab) (bPlus_mem_orbitSet F b u) hadj_s_z1
  -- Extract the second element `v` of `Rem = {u, v}`
  have hRem_erase : (Rem.erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hu_Rem, hRem_card]
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hRem_erase
  have hv_mem : v ∈ Rem.erase u := by rw [hv_eq]; simp
  have hvu : v ≠ u := (Finset.mem_erase.mp hv_mem).1
  have hv_Rem : v ∈ Rem := (Finset.mem_erase.mp hv_mem).2
  have hRem_eq : Rem = {u, v} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      by_cases hwu : w = u
      · exact Or.inl hwu
      · right
        have hm : w ∈ Rem.erase u := Finset.mem_erase.mpr ⟨hwu, hw⟩
        rw [hv_eq, Finset.mem_singleton] at hm; exact hm
    · rintro (rfl | rfl); exact hu_Rem; exact hv_Rem
  have hv_tb : orbitTouch b v = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv_Rem).1).2
  -- Step 2 (`λ = 1` at `bL`): `o_ab⁺ ~ v⁺`, hence `o_ab⁻ ~ v⁻`
  have hcm2 : (G.neighborFinset (F.edge b false) ∩ G.neighborFinset (bPlus F b o_ab)).card = 1 :=
    F.hG.srg.adj_common (bPlus_adj_edge_false F ho_tb)
  obtain ⟨z₂, hz₂⟩ := Finset.card_pos.mp (hcm2 ▸ Nat.zero_lt_one)
  rcases Finset.mem_inter.mp hz₂ with ⟨hz₂_bL, hz₂_o⟩
  have hadj_bL_z2 : G.Adj (F.edge b false) z₂ := (SimpleGraph.mem_neighborFinset G _ _).mp hz₂_bL
  have hadj_o_z2 : G.Adj (bPlus F b o_ab) z₂ := (SimpleGraph.mem_neighborFinset G _ _).mp hz₂_o
  have hz2_ne0 : z₂ ≠ F.v₀ := fun h =>
    gamma2_nadj_v0 F (bPlus_mem_gamma2 F b o_ab) (G.adj_symm (h ▸ hadj_o_z2))
  have hz2_nebR : z₂ ≠ F.edge b true := fun h =>
    bPlus_nadj_edge_true F ho_tb (G.adj_symm (h ▸ hadj_o_z2))
  obtain ⟨w₂, hw2_tb, rfl⟩ := exists_orbit_bPlus_of_adj_edge_false F b
    (mem_gamma2_of_adj_edge_ne F hadj_bL_z2 hz2_ne0 hz2_nebR) hadj_bL_z2
  have hw2_Rem : w₂ ∈ Rem :=
    h_mem_Rem_of_adj_o hw2_tb (bPlus_mem_orbitSet F b o_ab) (bPlus_mem_orbitSet F b w₂) hadj_o_z2
  have hw2_eq_v : w₂ = v := by
    rw [hRem_eq] at hw2_Rem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw2_Rem
    rcases hw2_Rem with rfl | rfl
    · exfalso
      -- Both `s_ab⁺` and `o_ab⁺` would be common neighbors of `bL ~ u⁺`, contradicting `λ = 1`
      have heq := (triMate_eq_of_adj F.hG.srg (bPlus_adj_edge_false F hu_tb)
        (bPlus_adj_edge_false F hs_tb) (G.adj_symm hadj_s_z1)).trans
        (triMate_eq_of_adj F.hG.srg (bPlus_adj_edge_false F hu_tb)
          (bPlus_adj_edge_false F ho_tb) (G.adj_symm hadj_o_z2)).symm
      have hdisj := orbitSet_pairwiseDisjoint F (Finset.mem_coe.mpr (Finset.mem_univ s_ab))
        (Finset.mem_coe.mpr (Finset.mem_univ o_ab)) hso_ne
      exact Finset.disjoint_left.mp hdisj (bPlus_mem_orbitSet F b s_ab)
        (heq.symm ▸ bPlus_mem_orbitSet F b o_ab)
    · rfl
  subst w₂
  have hadj_oM_vM : G.Adj (t (bPlus F b o_ab)) (t (bPlus F b v)) :=
    t.map_rel_iff.mpr hadj_o_z2
  -- Step 3 (`μ = 2` on `s_ab⁺` and `bR`): `s_ab⁺ ~ v⁻`
  have hs_ne_bR : bPlus F b s_ab ≠ F.edge b true :=
    gamma2_ne_edge F (bPlus_mem_gamma2 F b s_ab) b true
  have hs_nadj_bR : ¬ G.Adj (bPlus F b s_ab) (F.edge b true) :=
    fun h => bPlus_nadj_edge_true F hs_tb (G.adj_symm h)
  obtain ⟨z₃, ⟨hz3_nebL, hadj_s_z3, hadj_bR_z3⟩, _⟩ :=
    existsUnique_otherCommonNeighbor F.hG.srg hs_ne_bR hs_nadj_bR
      (G.adj_symm (bPlus_adj_edge_false F hs_tb)) (F.edge_adj_edge_same b true)
  have hz3_ne0 : z₃ ≠ F.v₀ := fun h =>
    gamma2_nadj_v0 F (bPlus_mem_gamma2 F b s_ab) (G.adj_symm (h ▸ hadj_s_z3))
  obtain ⟨w₃, hw3_tb, rfl⟩ := exists_orbit_bMinus_of_adj_edge_true F b
    (mem_gamma2_of_adj_edge_ne F (s := true) hadj_bR_z3 hz3_ne0 hz3_nebL)
    hadj_bR_z3
  have hw3_Rem : w₃ ∈ Rem :=
    h_mem_Rem_of_adj_s hw3_tb (bPlus_mem_orbitSet F b s_ab) (bMinus_mem_orbitSet F b w₃) hadj_s_z3
  have hw3_eq_v : w₃ = v := by
    rw [hRem_eq] at hw3_Rem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw3_Rem
    rcases hw3_Rem with rfl | rfl
    · exact (h_not_q2_s hu_Rem (isOrbitQ2_of_adj_bPlus_and_bMinus F (bPlus F b s_ab)
        (bPlus_mem_orbitSet F b s_ab) hadj_s_z1 hadj_s_z3)).elim
    · rfl
  subst w₃
  -- Step 4 (`μ = 2` on `o_ab⁻` and `bL`): `o_ab⁻ ~ u⁺`
  have hoM_ne_bL : t (bPlus F b o_ab) ≠ F.edge b false :=
    gamma2_ne_edge F (bMinus_mem_gamma2 F b o_ab) b false
  have hoM_nadj_bL : ¬ G.Adj (t (bPlus F b o_ab)) (F.edge b false) :=
    fun h => bMinus_nadj_edge_false F ho_tb (G.adj_symm h)
  obtain ⟨z₄, ⟨hz4_nebR, hadj_oM_z4, hadj_bL_z4⟩, _⟩ :=
    existsUnique_otherCommonNeighbor F.hG.srg hoM_ne_bL hoM_nadj_bL
      (G.adj_symm (bMinus_adj_edge_true F ho_tb)) (F.edge_adj_edge_same b false)
  have hz4_ne0 : z₄ ≠ F.v₀ := fun h =>
    gamma2_nadj_v0 F (bMinus_mem_gamma2 F b o_ab) (G.adj_symm (h ▸ hadj_oM_z4))
  obtain ⟨w₄, hw4_tb, rfl⟩ := exists_orbit_bPlus_of_adj_edge_false F b
    (mem_gamma2_of_adj_edge_ne F (s := false) hadj_bL_z4 hz4_ne0 hz4_nebR)
    hadj_bL_z4
  have hw4_Rem : w₄ ∈ Rem :=
    h_mem_Rem_of_adj_o hw4_tb (bMinus_mem_orbitSet F b o_ab) (bPlus_mem_orbitSet F b w₄) hadj_oM_z4
  have hw4_eq_u : w₄ = u := by
    rw [hRem_eq] at hw4_Rem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw4_Rem
    rcases hw4_Rem with rfl | rfl
    · rfl
    · exact (h_not_q2_o hv_Rem (isOrbitQ2_of_adj_bPlus_and_bMinus F (t (bPlus F b o_ab))
        (bMinus_mem_orbitSet F b o_ab) hadj_oM_z4 hadj_oM_vM)).elim
  subst w₄
  -- Step 5: `{aL, u⁺, v⁻}` are `3` distinct common neighbors of non-adjacent `s_ab⁺` and `o_ab⁻`!
  have hs_ne_oM : bPlus F b s_ab ≠ t (bPlus F b o_ab) := by
    intro heq
    have hdisj := orbitSet_pairwiseDisjoint F (Finset.mem_coe.mpr (Finset.mem_univ s_ab))
      (Finset.mem_coe.mpr (Finset.mem_univ o_ab)) hso_ne
    exact Finset.disjoint_left.mp hdisj (bPlus_mem_orbitSet F b s_ab)
      (heq ▸ bMinus_mem_orbitSet F b o_ab)
  have hs_nadj_oM : ¬ G.Adj (bPlus F b s_ab) (t (bPlus F b o_ab)) :=
    (p2_no_edges_of_orbitQNat_eq_zero F hq0).1 _ (bPlus_mem_orbitSet F b s_ab)
      _ (bMinus_mem_orbitSet F b o_ab)
  have hcn2 : (G.neighborFinset (bPlus F b s_ab) ∩ G.neighborFinset (t (bPlus F b o_ab))).card = 2 :=
    F.hG.srg.nonadj_common hs_ne_oM hs_nadj_oM
  obtain ⟨haL_s, haL_oM⟩ := bPlus_s_ab_and_bMinus_o_ab_adj_aL F hab
  have hsub3 : ({F.edge a false, bPlus F b u, t (bPlus F b v)} : Finset V) ⊆
      G.neighborFinset (bPlus F b s_ab) ∩ G.neighborFinset (t (bPlus F b o_ab)) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm haL_s),
        (SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm haL_oM)⟩
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj_s_z1,
        (SimpleGraph.mem_neighborFinset G _ _).mpr hadj_oM_z4⟩
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj_s_z3,
        (SimpleGraph.mem_neighborFinset G _ _).mpr hadj_oM_vM⟩
  have hne12 : F.edge a false ≠ bPlus F b u :=
    (gamma2_ne_edge F (bPlus_mem_gamma2 F b u) a false).symm
  have hne13 : F.edge a false ≠ t (bPlus F b v) :=
    (gamma2_ne_edge F (bMinus_mem_gamma2 F b v) a false).symm
  have hne23 : bPlus F b u ≠ t (bPlus F b v) := by
    intro heq
    have hdisj := orbitSet_pairwiseDisjoint F (Finset.mem_coe.mpr (Finset.mem_univ u))
      (Finset.mem_coe.mpr (Finset.mem_univ v)) hvu.symm
    exact Finset.disjoint_left.mp hdisj (bPlus_mem_orbitSet F b u)
      (heq ▸ bMinus_mem_orbitSet F b v)
  have hcard3 : ({F.edge a false, bPlus F b u, t (bPlus F b v)} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
  have hle := Finset.card_le_card hsub3
  omega

/-! ### Section 3: Headline Public Theorems A & B -/

/-- **Wave-50b Theorem A (`p2_zero_back_deg_hubPairCount_ne_four_and_le_three`):**
Unconditionally on **ANY** involution frame `F : InvolutionFrame G t` (without even assuming
`G_{L₂(3)} = ∅`, hence valid for all `n₁ ∈ [0, 21]`):
1. **Main Theorem A (`λ = 1, μ = 2`):** for any `a ≠ b : Fin 7`,
   `orbitQNat F (orbitIdxUnord a b false) (orbitIdxUnord a b true) = 0 ∧ p2HubDirDeg F b a = 0`
   forces `p2HubPairCount F b ≠ 4` AND **`p2HubPairCount F b ≤ 3`**;
2. **Corollary A1:** for any `a ≠ b : Fin 7`,
   `1 ≤ p2HubDirDeg F a b ∧ p2HubDirDeg F b a = 0` forces
   `orbitQNat F (orbitIdxUnord a b false) (orbitIdxUnord a b true) = 0 ∧ p2HubPairCount F b ≤ 3`;
3. **Corollary A2:** **`p2HubPairCount F a = 6`** forces, for every `b ≠ a`,
   `p2HubDirDeg F a b = 2 ∧ p2HubDirDeg F b a = 0 ∧
    orbitQNat F (orbitIdxUnord a b false) (orbitIdxUnord a b true) = 0 ∧
    p2HubPairCount F b ≤ 3`;
4. **Corollary A3 (`n₁ = 21`):** if `p2ShareOnePairCount F = 21` and `p2HubPairCount F b = 4`,
   then **`∀ a : Fin 7, a ≠ b → 1 ≤ p2HubDirDeg F b a`** (no isolated vertex `P₁` in `H_b`). -/
theorem p2_zero_back_deg_hubPairCount_ne_four_and_le_three (F : InvolutionFrame G t) :
    (∀ {a b : Fin 7}, a ≠ b →
      orbitQNat F (orbitIdxUnord a b false) (orbitIdxUnord a b true) = 0 →
      p2HubDirDeg F b a = 0 →
      p2HubPairCount F b ≠ 4 ∧ p2HubPairCount F b ≤ 3) ∧
    (∀ {a b : Fin 7}, a ≠ b →
      1 ≤ p2HubDirDeg F a b → p2HubDirDeg F b a = 0 →
      orbitQNat F (orbitIdxUnord a b false) (orbitIdxUnord a b true) = 0 ∧
      p2HubPairCount F b ≤ 3) ∧
    (∀ {a : Fin 7}, p2HubPairCount F a = 6 →
      ∀ b : Fin 7, b ≠ a →
        p2HubDirDeg F a b = 2 ∧ p2HubDirDeg F b a = 0 ∧
        orbitQNat F (orbitIdxUnord a b false) (orbitIdxUnord a b true) = 0 ∧
        p2HubPairCount F b ≤ 3) ∧
    (p2ShareOnePairCount F = 21 →
      ∀ {b : Fin 7}, p2HubPairCount F b = 4 →
        ∀ a : Fin 7, a ≠ b → 1 ≤ p2HubDirDeg F b a) := by
  have hmain : ∀ {a b : Fin 7}, a ≠ b →
      orbitQNat F (orbitIdxUnord a b false) (orbitIdxUnord a b true) = 0 →
      p2HubDirDeg F b a = 0 →
      p2HubPairCount F b ≠ 4 ∧ p2HubPairCount F b ≤ 3 := by
    intro a b hab hq0 hd0
    have hne4 := p2_zero_back_deg_hubPairCount_ne_four F hab hq0 hd0
    let s_ab := orbitIdxUnord a b false
    let o_ab := orbitIdxUnord a b true
    have hs_tb : orbitTouch b s_ab = true := (ab_orbitTouch_orbitIdxUnord hab false).mpr (Or.inr rfl)
    have ho_tb : orbitTouch b o_ab = true := (ab_orbitTouch_orbitIdxUnord hab true).mpr (Or.inr rfl)
    have hs_notP : s_ab ∉ hubShareOneOrbits F b :=
      ab_notMem_hubShareOneOrbits_of_dirDeg_zero F hab.symm hd0 false
    have ho_notP : o_ab ∉ hubShareOneOrbits F b :=
      ab_notMem_hubShareOneOrbits_of_dirDeg_zero F hab.symm hd0 true
    have hso_ne : s_ab ≠ o_ab := ab_orbitIdxUnord_ne_not hab false
    let Ab : Finset (Fin 42) := Finset.univ.filter fun w => orbitTouch b w = true
    have hsub : hubShareOneOrbits F b ∪ {s_ab, o_ab} ⊆ Ab := by
      refine Finset.union_subset
        (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩) ?_
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_tb⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho_tb⟩
    have hdisj : Disjoint (hubShareOneOrbits F b) {s_ab, o_ab} := by
      rw [Finset.disjoint_right]; intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl; exact hs_notP; exact ho_notP
    have hcard_le : (hubShareOneOrbits F b).card + 2 ≤ 12 := by
      have h := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hso_ne, ab_orbitTouch_card b] at h
      exact h
    have h2k := card_hubShareOneOrbits_eq_two_mul F b
    have hne5 : p2HubPairCount F b ≠ 5 := by
      intro hk5
      have hP10 : (hubShareOneOrbits F b).card = 10 := by omega
      have hq2 := (p2_hub_five_pairs_forces_sixth F
        (fun w hw => (Finset.mem_filter.mp hw).2.1)
        (ab_hubShareOneOrbits_closed F b) hP10 hs_tb ho_tb hso_ne hs_notP ho_notP).1
      have h2 := (isOrbitQ2_iff_orbitQNat_eq_two F s_ab o_ab).mp hq2
      exact absurd (h2.symm.trans hq0) (by decide)
    exact ⟨hne4, by omega⟩
  have hcor1 : ∀ {a b : Fin 7}, a ≠ b →
      1 ≤ p2HubDirDeg F a b → p2HubDirDeg F b a = 0 →
      orbitQNat F (orbitIdxUnord a b false) (orbitIdxUnord a b true) = 0 ∧
      p2HubPairCount F b ≤ 3 := by
    intro a b hab hpos hd0
    have hq0 := ab_orbitQNat_eq_zero_of_dirDeg_pos F hab hpos
    exact ⟨hq0, (hmain hab hq0 hd0).2⟩
  refine ⟨hmain, hcor1, ?_, ?_⟩
  · intro a hka6 b hba
    have hAa12 : ((Finset.univ : Finset (Fin 42)).filter fun w => orbitTouch a w = true).card = 12 :=
      ab_orbitTouch_card a
    have hsub : hubShareOneOrbits F a ⊆ Finset.univ.filter fun w => orbitTouch a w = true :=
      fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
    have hcard12 : (hubShareOneOrbits F a).card = 12 := by
      have := card_hubShareOneOrbits_eq_two_mul F a; omega
    have hEq : hubShareOneOrbits F a = Finset.univ.filter fun w => orbitTouch a w = true :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hdag : p2HubDirDeg F a b = 2 := by
      rw [ab_p2HubDirDeg_eq_inter_card F hba.symm, hEq]
      have hinter : (Finset.univ.filter fun w => orbitTouch a w = true) ∩
          {orbitIdxUnord b a false, orbitIdxUnord b a true} =
          {orbitIdxUnord b a false, orbitIdxUnord b a true} := by
        refine Finset.inter_eq_right.mpr fun w hw => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (ab_orbitTouch_orbitIdxUnord hba false).mpr (Or.inr rfl)⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (ab_orbitTouch_orbitIdxUnord hba true).mpr (Or.inr rfl)⟩
      rw [hinter]
      simpa using Finset.card_pair (ab_orbitIdxUnord_ne_not hba false)
    have hsum_le := ab_p2HubDirDeg_add_le_two F hba.symm
    have hdba0 : p2HubDirDeg F b a = 0 := by omega
    obtain ⟨hq0, hle3⟩ := hcor1 hba.symm (by omega) hdba0
    exact ⟨hdag, hdba0, hq0, hle3⟩
  · intro hn21 b hkb4 a hab
    have hq0 := ((p2_n1_21_zero_one_cycle F).2 hn21 hab).1
    by_contra hlt
    have hd0 : p2HubDirDeg F b a = 0 := by omega
    exact (hmain hab hq0 hd0).1 hkb4

/-- **Wave-50b Theorem B (`p2_twin_dirDeg_bound_and_sum_le_five`):**
Unconditionally on **ANY** involution frame `F : InvolutionFrame G t` (without even assuming
`G_{L₂(3)} = ∅`, hence valid for all `n₁ ∈ [0, 21]`):
1. For any `b ≠ c : Fin 7`, `p2HubDirDeg F b c + p2HubDirDeg F c b ≤ 2`;
2. For any Twin `Twin(a; b, c)` (`hb : b ≠ a`, `hc : c ≠ a`, `hbc : b ≠ c`,
   `IsOrbitQ2 F (a, b, s₀) (a, c, t₀)` and `IsOrbitQ2 F (a, b, !s₀) (a, c, !t₀)`):
   - **`2 * p2HubPairCount F b ≤ 4 + p2HubDirDeg F b c`**;
   - **`2 * p2HubPairCount F c ≤ 4 + p2HubDirDeg F c b`**;
   - **`p2HubPairCount F b + p2HubPairCount F c ≤ 5`**;
   - **`p2HubPairCount F b = 3 → p2HubDirDeg F b c = 2 ∧ p2HubDirDeg F c b = 0 ∧
     p2HubPairCount F c ≤ 2`**. -/
theorem p2_twin_dirDeg_bound_and_sum_le_five (F : InvolutionFrame G t) :
    (∀ {b c : Fin 7}, b ≠ c → p2HubDirDeg F b c + p2HubDirDeg F c b ≤ 2) ∧
    (∀ {a b c : Fin 7} (_hb : b ≠ a) (_hc : c ≠ a) (_hbc : b ≠ c) (s₀ t₀ : Bool),
      IsOrbitQ2 F (orbitIdxUnord a b s₀) (orbitIdxUnord a c t₀) →
      IsOrbitQ2 F (orbitIdxUnord a b (!s₀)) (orbitIdxUnord a c (!t₀)) →
      2 * p2HubPairCount F b ≤ 4 + p2HubDirDeg F b c ∧
      2 * p2HubPairCount F c ≤ 4 + p2HubDirDeg F c b ∧
      p2HubPairCount F b + p2HubPairCount F c ≤ 5 ∧
      (p2HubPairCount F b = 3 →
        p2HubDirDeg F b c = 2 ∧ p2HubDirDeg F c b = 0 ∧ p2HubPairCount F c ≤ 2)) := by
  have hone : ∀ {a b c : Fin 7} (_hb : b ≠ a) (_hc : c ≠ a) (_hbc : b ≠ c) (s₀ t₀ : Bool),
      IsOrbitQ2 F (orbitIdxUnord a b s₀) (orbitIdxUnord a c t₀) →
      IsOrbitQ2 F (orbitIdxUnord a b (!s₀)) (orbitIdxUnord a c (!t₀)) →
      2 * p2HubPairCount F b ≤ 4 + p2HubDirDeg F b c := by
    classical
    intro a b c hb hc hbc s₀ t₀ hq₁ hq₂
    let u₁ := orbitIdxUnord a b s₀
    let u₂ := orbitIdxUnord a b (!s₀)
    let v₁ := orbitIdxUnord a c t₀
    let v₂ := orbitIdxUnord a c (!t₀)
    have hu12 : u₁ ≠ u₂ := ab_orbitIdxUnord_ne_not hb.symm s₀
    have ht1_b : orbitTouch b u₁ = true := (ab_orbitTouch_orbitIdxUnord hb.symm s₀).mpr (Or.inr rfl)
    have ht2_b : orbitTouch b u₂ = true := (ab_orbitTouch_orbitIdxUnord hb.symm (!s₀)).mpr (Or.inr rfl)
    have ht1_a : orbitTouch a u₁ = true := (ab_orbitTouch_orbitIdxUnord hb.symm s₀).mpr (Or.inl rfl)
    have ht2_a : orbitTouch a u₂ = true := (ab_orbitTouch_orbitIdxUnord hb.symm (!s₀)).mpr (Or.inl rfl)
    have htv1_a : orbitTouch a v₁ = true := (ab_orbitTouch_orbitIdxUnord hc.symm t₀).mpr (Or.inl rfl)
    have hu2_ne_v1 : u₂ ≠ v₁ := fun h =>
      hbc ((ab_orbitIdxUnord_eq_iff hb.symm hc.symm (!s₀) t₀).mp h).1
    have hq0 : orbitQNat F u₁ u₂ = 0 := by
      rw [orbitQNat_symm]
      exact ((p2_indexSharing_q2_zero_other_touching F ht1_a htv1_a hq₁).2 u₂ ht2_a hu12.symm hu2_ne_v1).1
    have htv1_nb : orbitTouch b v₁ = false :=
      Bool.eq_false_iff.mpr fun h => by
        rcases (ab_orbitTouch_orbitIdxUnord hc.symm t₀).mp h with h' | h'
        · exact hb h'
        · exact hbc h'
    have htv2_nb : orbitTouch b v₂ = false :=
      Bool.eq_false_iff.mpr fun h => by
        rcases (ab_orbitTouch_orbitIdxUnord hc.symm (!t₀)).mp h with h' | h'
        · exact hb h'
        · exact hbc h'
    have hn1 : u₁ ∉ hubShareOneOrbits F b := fun hm => by
      have htb := (Finset.mem_filter.mp hm).2.2.1
      rw [orbitQ2Partner_eq_of_isOrbitQ2 F hq₁, htv1_nb] at htb; exact Bool.false_ne_true htb
    have hn2 : u₂ ∉ hubShareOneOrbits F b := fun hm => by
      have htb := (Finset.mem_filter.mp hm).2.2.1
      rw [orbitQ2Partner_eq_of_isOrbitQ2 F hq₂, htv2_nb] at htb; exact Bool.false_ne_true htb
    let Ab : Finset (Fin 42) := Finset.univ.filter fun w => orbitTouch b w = true
    let Pb : Finset (Fin 42) := hubShareOneOrbits F b
    let BC : Finset (Fin 42) := {orbitIdxUnord c b false, orbitIdxUnord c b true}
    let Rb : Finset (Fin 42) := Ab \ (Pb ∪ {u₁, u₂})
    let Rother : Finset (Fin 42) := Rb \ BC
    have hPb_sub : Pb ⊆ Ab := fun w hw =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
    have hu_sub : ({u₁, u₂} : Finset (Fin 42)) ⊆ Ab := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1_b⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2_b⟩
    have hBC_sub : BC ⊆ Ab := by
      intro w hw; simp only [BC, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (ab_orbitTouch_orbitIdxUnord hbc.symm false).mpr (Or.inr rfl)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (ab_orbitTouch_orbitIdxUnord hbc.symm true).mpr (Or.inr rfl)⟩
    have hdisj_Pu : Disjoint Pb {u₁, u₂} := by
      rw [Finset.disjoint_right]; intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl; exact hn1; exact hn2
    have hdisj_BC_u : Disjoint BC {u₁, u₂} := by
      rw [Finset.disjoint_left]; intro w hwBC hwu
      have hwc : orbitTouch c w = true := by
        simp only [BC, Finset.mem_insert, Finset.mem_singleton] at hwBC
        rcases hwBC with rfl | rfl
        · exact (ab_orbitTouch_orbitIdxUnord hbc.symm false).mpr (Or.inl rfl)
        · exact (ab_orbitTouch_orbitIdxUnord hbc.symm true).mpr (Or.inl rfl)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwu
      rcases hwu with rfl | rfl
      · rcases (ab_orbitTouch_orbitIdxUnord hb.symm s₀).mp hwc with h | h
        · exact hc h
        · exact hbc h.symm
      · rcases (ab_orbitTouch_orbitIdxUnord hb.symm (!s₀)).mp hwc with h | h
        · exact hc h
        · exact hbc h.symm
    have hsub_all : Pb ∪ {u₁, u₂} ⊆ Ab := Finset.union_subset hPb_sub hu_sub
    have hRb_card : Rb.card + (Pb.card + 2) = 12 := by
      have h := Finset.card_sdiff_add_card_eq_card hsub_all
      rw [Finset.card_union_of_disjoint hdisj_Pu, Finset.card_pair hu12, ab_orbitTouch_card b] at h
      exact h
    -- `Rb ∩ BC = BC \ Pb`, so `(Rb ∩ BC).card + p2HubDirDeg F b c = 2`
    have hRb_inter_BC : Rb ∩ BC = BC \ Pb := by
      ext w
      simp only [Rb, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or]
      constructor
      · rintro ⟨⟨_, hwP, _⟩, hwBC⟩; exact ⟨hwBC, hwP⟩
      · rintro ⟨hwBC, hwP⟩
        exact ⟨⟨hBC_sub hwBC, hwP, fun hwu => Finset.disjoint_left.mp hdisj_BC_u hwBC hwu⟩, hwBC⟩
    have hBC_card : BC.card = 2 := Finset.card_pair (ab_orbitIdxUnord_ne_not hbc.symm false)
    have hRb_BC_card : (Rb ∩ BC).card + p2HubDirDeg F b c = 2 := by
      rw [hRb_inter_BC, ab_p2HubDirDeg_eq_inter_card F hbc]
      have hcomm : Pb ∩ BC = BC ∩ Pb := Finset.inter_comm Pb BC
      change (BC \ Pb).card + (Pb ∩ BC).card = 2
      rw [hcomm, Finset.card_sdiff_add_card_inter, hBC_card]
    have hRother_card : Rother.card + (Rb ∩ BC).card = Rb.card :=
      Finset.card_sdiff_add_card_inter Rb BC
    -- Zero-Cross on `Pb` gives `∑_{w ∈ Rb} (Q(w, u₁) + Q(w, u₂)) = 4`
    have hPb_zero : ∀ w ∈ Pb, orbitQNat F u₁ w = 0 ∧ orbitQNat F u₂ w = 0 := by
      intro w hw
      obtain ⟨hwb, hvb, _⟩ := (Finset.mem_filter.mp hw).2
      let v := orbitQ2Partner F w
      have hq := orbitQ2Partner_spec F w
      have hv_in : v ∈ Pb := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb, ?_, ?_⟩
        · rw [orbitQ2Partner_invol]; exact hwb
        · rw [orbitQ2Partner_invol]
          have hne := (Finset.mem_filter.mp hw).2.2.2
          exact fun ⟨x, y⟩ => hne ⟨x.symm, y.symm⟩
      have hzc := (p2_indexSharing_q2_zero_other_touching F hwb hvb hq).2
      have h1 := (hzc u₁ ht1_b (fun h => hn1 (h ▸ hw)) (fun h => hn1 (h ▸ hv_in))).1
      have h2 := (hzc u₂ ht2_b (fun h => hn2 (h ▸ hw)) (fun h => hn2 (h ▸ hv_in))).1
      exact ⟨orbitQNat_symm F u₁ w ▸ h1, orbitQNat_symm F u₂ w ▸ h2⟩
    have hsum_Rb : ∀ u : Fin 42, u ∈ ({u₁, u₂} : Finset (Fin 42)) →
        ∑ w ∈ Rb, orbitQNat F w u = 2 := by
      intro u hu
      have ht_u : orbitTouch b u = true := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl; exact ht1_b; exact ht2_b
      have hcn : ∑ w ∈ Ab, orbitQNat F u w = 2 := by
        have h := orbitQ_sum_cn F b u
        rw [ite_eq_left ht_u, ← Finset.sum_filter] at h
        have hcast : ∑ w ∈ Ab, orbitQ F u w = ((∑ w ∈ Ab, orbitQNat F u w : ℕ) : ℤ) := by
          simp [orbitQ, Nat.cast_sum]
        rw [hcast] at h; exact_mod_cast h
      have hAb_split : Ab = Rb ∪ (Pb ∪ {u₁, u₂}) := (Finset.sdiff_union_of_subset hsub_all).symm
      have hP0 : ∑ w ∈ Pb, orbitQNat F u w = 0 := Finset.sum_eq_zero fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl; exact (hPb_zero w hw).1; exact (hPb_zero w hw).2
      have hu0 : ∑ w ∈ ({u₁, u₂} : Finset (Fin 42)), orbitQNat F u w = 0 := by
        rw [Finset.sum_pair hu12]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · rw [orbitQNat_self_eq_zero, hq0]
        · rw [orbitQNat_symm, hq0, orbitQNat_self_eq_zero]
      rw [hAb_split, Finset.sum_union Finset.sdiff_disjoint, Finset.sum_union hdisj_Pu,
        hP0, hu0, add_zero, add_zero] at hcn
      rw [← hcn]
      exact Finset.sum_congr rfl fun w _ => orbitQNat_symm F w u
    have hsum4 : ∑ w ∈ Rb, (orbitQNat F w u₁ + orbitQNat F w u₂) = 4 := by
      rw [Finset.sum_add_distrib, hsum_Rb u₁ (by simp), hsum_Rb u₂ (by simp)]
    -- Twin `M_-` kernel bounds `Q(w, u₁) + Q(w, u₂)` by `0` on `Rb ∩ BC` and `≤ 1` on `Rother`
    have htwin := (p2_twin_r2_mminus_kernel F hb hc hbc s₀ t₀ hq₁ hq₂).2.2.2
    let U := touchPairOrbits a {b, c}
    have hu1_U : u₁ ∈ U := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1_a, ?_⟩
      rcases (orbitTouch_iff b u₁).mp ht1_b with h | h
      · exact Or.inl (by rw [h]; simp)
      · exact Or.inr (by rw [h]; simp)
    have hu2_U : u₂ ∈ U := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2_a, ?_⟩
      rcases (orbitTouch_iff b u₂).mp ht2_b with h | h
      · exact Or.inl (by rw [h]; simp)
      · exact Or.inr (by rw [h]; simp)
    have hsub2 : ({u₁, u₂} : Finset (Fin 42)) ⊆ U := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hu1_U; exact hu2_U
    have hw_notU : ∀ w ∈ Rb, w ∉ U := by
      intro w hwRb hwU
      have hwa : orbitTouch a w = true := (Finset.mem_filter.mp hwU).2.1
      have hwb : orbitTouch b w = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwRb).1).2
      have hm : w ∈ ({orbitIdxUnord a b false, orbitIdxUnord a b true} : Finset (Fin 42)) := by
        rw [← ab_pair_orbits_filter hb.symm]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb, hwa⟩
      have hnot := (Finset.mem_sdiff.mp hwRb).2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      cases s₀ <;> rcases hm with rfl | rfl
      · exact hnot.2.1 rfl
      · exact hnot.2.2 rfl
      · exact hnot.2.2 rfl
      · exact hnot.2.1 rfl
    have hle_sumU : ∀ w : Fin 42,
        orbitQNat F w u₁ + orbitQNat F w u₂ ≤ ∑ u ∈ U, orbitQNat F w u := fun w => by
      have h := Finset.sum_le_sum_of_subset (f := fun u => orbitQNat F w u) hsub2
      rwa [Finset.sum_pair hu12] at h
    have hBC_zero : ∑ w ∈ Rb ∩ BC, (orbitQNat F w u₁ + orbitQNat F w u₂) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      rcases Finset.mem_inter.mp hw with ⟨hwRb, hwBC⟩
      have hwb : orbitTouch b w = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwRb).1).2
      have hwc : orbitTouch c w = true := by
        simp only [BC, Finset.mem_insert, Finset.mem_singleton] at hwBC
        rcases hwBC with rfl | rfl
        · exact (ab_orbitTouch_orbitIdxUnord hbc.symm false).mpr (Or.inl rfl)
        · exact (ab_orbitTouch_orbitIdxUnord hbc.symm true).mpr (Or.inl rfl)
      have h0 := (htwin w (hw_notU w hwRb)).2.1 ⟨hwb, hwc⟩
      change ∑ u ∈ U, orbitQNat F w u = 0 at h0
      have hle := hle_sumU w
      omega
    have hRother_le : ∑ w ∈ Rother, (orbitQNat F w u₁ + orbitQNat F w u₂) ≤ Rother.card := by
      calc ∑ w ∈ Rother, (orbitQNat F w u₁ + orbitQNat F w u₂)
          ≤ ∑ _w ∈ Rother, 1 := Finset.sum_le_sum fun w hw => by
            rcases Finset.mem_sdiff.mp hw with ⟨hwRb, hwNotBC⟩
            have hwb : orbitTouch b w = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwRb).1).2
            have hw_twin := htwin w (hw_notU w hwRb)
            have hsum_le1 : ∑ u ∈ U, orbitQNat F w u ≤ 1 := by
              cases hwa : orbitTouch a w
              · have hwc_false : orbitTouch c w ≠ true := fun hwc => by
                  have hm : w ∈ BC := by
                    dsimp only [BC]; rw [← ab_pair_orbits_filter hbc.symm]
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb, hwc⟩
                  exact hwNotBC hm
                have hc1 : (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ ({b, c} : Finset (Fin 7))).card = 1 := by
                  have hb_in : b ∈ ({orbitI w, orbitJ w} : Finset (Fin 7)) := by
                    rcases (orbitTouch_iff b w).mp hwb with h | h <;> simp [h]
                  have hc_not : c ∉ ({orbitI w, orbitJ w} : Finset (Fin 7)) := fun h => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at h
                    exact hwc_false ((orbitTouch_iff c w).mpr (by rcases h with h | h; exact Or.inl h.symm; exact Or.inr h.symm))
                  have heq : ({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ {b, c} = {b} := by
                    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro ⟨hx, rfl | rfl⟩; exact rfl; exact (hc_not (by simpa using hx)).elim
                    · rintro rfl; exact ⟨by simpa using hb_in, Or.inl rfl⟩
                  rw [heq, Finset.card_singleton]
                rw [hw_twin.2.2.1 hwa hc1]
              · rw [hw_twin.1 hwa]; omega
            exact (hle_sumU w).trans hsum_le1
        _ = Rother.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hsplit_sum : ∑ w ∈ Rb, (orbitQNat F w u₁ + orbitQNat F w u₂) =
        ∑ w ∈ Rother, (orbitQNat F w u₁ + orbitQNat F w u₂) +
        ∑ w ∈ Rb ∩ BC, (orbitQNat F w u₁ + orbitQNat F w u₂) := by
      have hdisj_ro : Disjoint Rother (Rb ∩ BC) :=
        Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
          (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_inter.mp hx₂).2
      rw [← Finset.sum_union hdisj_ro, Finset.sdiff_union_inter]
    have h2k := card_hubShareOneOrbits_eq_two_mul F b
    change Pb.card = 2 * p2HubPairCount F b at h2k
    omega
  refine ⟨fun hbc => ab_p2HubDirDeg_add_le_two F hbc, fun hb hc hbc s₀ t₀ hq₁ hq₂ => ?_⟩
  have hb_le := hone hb hc hbc s₀ t₀ hq₁ hq₂
  have hc_le := hone hc hb hbc.symm t₀ s₀ (isOrbitQ2_symm F hq₁) (isOrbitQ2_symm F hq₂)
  have hd_le := ab_p2HubDirDeg_add_le_two F hbc
  exact ⟨hb_le, hc_le, by omega, fun hkb3 => ⟨by omega, by omega, by omega⟩⟩

end P2EmptyThmsABDefs

end Graphs.Conway99
