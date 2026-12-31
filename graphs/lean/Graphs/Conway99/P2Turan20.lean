import Graphs.Conway99.P2Turan19
import Mathlib.Tactic.FinCases

/-!
# Conway-99 `p = 2` `K_{1,4}` Counting Lemma and Exact `6`-Survivor Turán Classification (`ℱ_min^(20)`)

Building on `Graphs.Conway99.L23Involution`, `Graphs.Conway99.L23Disjoint`,
`Graphs.Conway99.P2Turan18`, and `Graphs.Conway99.P2Turan19`, this module formalizes the
Wave-20 Conway-99 `p = 2` results (`c99_wave20_p2/FINDINGS.md`):

1. **Zero-Assumption `K_{1,4}` Counting & `q₂`-Partner Exclusion
   (`k14_disj_no_missing_spoke_neighbor`, `k14_disj_q2_disjoint_center_spokes`,
   `k14_0_s56_no_t056_neighbor`):**
   In any Conway-99 `p = 2` involution frame `F` carrying `K_{1,4}` centered at `c : Fin 7`
   with missing leaves `a ≠ b` (`c, a, b` pairwise distinct; in particular `(0, 1)..(0, 4)`
   with missing leaves `5, 6`), every vertex `w ∈ soBlock F a b` (in particular
   `x₅₆ = z(5L, 6L) ∈ S₅₆`) has:
   - exact degree `1` into each of the `4` tight spokes `soBlock F c k` (`k ∉ {c, a, b}`),
   - exact total degree `4` into `⋃_{k ≠ c} soBlock F c k` (by `gamma2_double_count_subset`
     at `S = {c}`),
   - hence **zero** neighbors in `soBlock F c a ∪ soBlock F c b`, and
   - `q₂(w)` strictly disjoint from **all `6` center-spoke blocks** `soBlock F c k` (`k ≠ c`),
     eliminating all `12` center-incident `t`-orbits (`8` paired in `K_{1,4}` plus `4` in
     `T_{c,a} ∪ T_{c,b}`) and leaving exact `41 - 12 = 29` candidate `q₂`-partner orbits.
2. **Exact `6 / 1,044`-Survivor Turán Classification for `ℱ_min^(20) = {3 K₂, P₃ ∪ K₂, P₄, K_{1,4}}`**
   (`card_survivor20Id`, `survivor20Graph_edge_card`, `survivor20_edge_histogram`,
   `survivor20Graph_pairwise_noniso`, `avoidsF20_imp_avoidsF19`, `survivor20Graph_avoidsF20`,
   `p2_turan20_classification`, `avoidsF20_iff_exists_survivor20`):
   `G` avoids `ℱ_min^(20)` iff `G` is isomorphic to one of the exact `6` pairwise non-isomorphic
   surviving graphs `{∅, K₂, P₃, 2 K₂, K_{1,3}, K₃}`, with exact edge-count histogram
   `0:1, 1:1, 2:2, 3:2, 4:0, 5:0, 6:0`.
3. **Extremal Bounds & Dichotomy (`ex(7; ℱ_min^(20)) = 3`, `Δ ≤ 3`)**
   (`p2_turan20_star_or_k3_or_2k2`, `p2_turan20_edge_le_three`, `p2_turan20_maxDeg_le_three`,
   `p2_turan20_max_edge_is_k3_or_k13`):
   every `ℱ_min^(20)`-free `7`-vertex graph is a small star `K_{1,k}` (`0 ≤ k ≤ 3`), `K₃`, or
   `2 K₂`, satisfies `|E(G)| ≤ 3` and `Δ(G) ≤ 3`, and achieves `|E(G)| = 3` iff `G ≅ K₃` or
   `G ≅ K_{1,3}`.
4. **Minimality of `ℱ_min^(20)` (`f20_pairwise_incomparable`):**
   the `4` forbidden graphs `{3 K₂, P₃ ∪ K₂, P₄, K_{1,4}}` are pairwise incomparable under
   non-induced subgraph containment (all `12` ordered pairs).
5. **Direct `l23PairGraph` Reduction (`l23PairGraph_avoidsF20_of_avoidsF18_and_k14`,
   `l23PairGraph_bounds_of_avoidsF18_and_k14`):**
   combining `AvoidsF18 (l23PairGraph F)` with `¬ ContainsSubgraph (l23PairGraph F) graphK14`
   immediately places `l23PairGraph F` into the `6` surviving isomorphism classes with
   `|E| ≤ 3` and `Δ ≤ 3`.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section K14Counting

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- **Wave-20 Counting Lemma (`K_{1,4}` Zero-Neighbor Forcing on Missing Spokes):**
If an involution frame `F` of a Conway-99 graph carries `K_{1,4}` centered at `c : Fin 7`
with missing leaves `a, b` (`c, a, b` pairwise distinct, so `IsQ2Pair F c k` holds for all four
`k ∉ {c, a, b}`), then every vertex `w ∈ soBlock F a b` has zero neighbors in both
`soBlock F c a` and `soBlock F c b`. -/
theorem k14_disj_no_missing_spoke_neighbor (F : InvolutionFrame G t) {c a b : Fin 7}
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (hk14 : ∀ k : Fin 7, k ≠ c → k ≠ a → k ≠ b → IsQ2Pair F c k)
    {w : V} (hw : w ∈ soBlock F a b) :
    G.neighborFinset w ∩ soBlock F c a = ∅ ∧ G.neighborFinset w ∩ soBlock F c b = ∅ := by
  have hdc := gamma2_double_count_subset F ({c} : Finset (Fin 7)) hab
    (by simp [hca.symm]) (by simp [hcb.symm]) hw
  have hpb_empty : pairBlock F ({c} : Finset (Fin 7)) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
    obtain ⟨x, hx, y, hy, hxy, _⟩ := (mem_pairBlock_iff F {c} u).mp hu
    simp only [Finset.mem_singleton] at hx hy
    exact hxy (hx.trans hy.symm)
  rw [hpb_empty, Finset.inter_empty, Finset.card_empty, Finset.card_singleton] at hdc
  have hcross_card :
      (G.neighborFinset w ∩ crossBlock F {c} ({c} : Finset (Fin 7))ᶜ).card = 4 := by
    omega
  have hcross_eq :
      G.neighborFinset w ∩ crossBlock F {c} ({c} : Finset (Fin 7))ᶜ =
        (({c} : Finset (Fin 7))ᶜ).biUnion (fun k => G.neighborFinset w ∩ soBlock F c k) := by
    ext u
    simp only [Finset.mem_inter, mem_crossBlock_iff, Finset.mem_singleton, Finset.mem_biUnion]
    constructor
    · rintro ⟨huw, x, rfl, k, hk, huso⟩
      exact ⟨k, hk, huw, huso⟩
    · rintro ⟨k, hk, huw, huso⟩
      exact ⟨huw, c, rfl, k, hk, huso⟩
  have hdisj_k :
      ((({c} : Finset (Fin 7))ᶜ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint
        (fun k => G.neighborFinset w ∩ soBlock F c k) := by
    intro k₁ hk₁ k₂ hk₂ hne
    have h1 : k₁ ≠ c := by simpa using Finset.mem_compl.mp (Finset.mem_coe.mp hk₁)
    have h2 : k₂ ≠ c := by simpa using Finset.mem_compl.mp (Finset.mem_coe.mp hk₂)
    refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (soBlock_disjoint F h1.symm h2.symm ?_)
    rintro (⟨_, rfl⟩ | ⟨hck2, _⟩)
    · exact hne rfl
    · exact h2 hck2.symm
  have hsum4 :
      ∑ k ∈ ({c} : Finset (Fin 7))ᶜ, (G.neighborFinset w ∩ soBlock F c k).card = 4 := by
    rw [← Finset.card_biUnion hdisj_k, ← hcross_eq, hcross_card]
  let Kdisj : Finset (Fin 7) := ({c, a, b} : Finset (Fin 7))ᶜ
  have hcab_card : ({c, a, b} : Finset (Fin 7)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hca, hcb]), Finset.card_pair hab]
  have hKdisj_card : Kdisj.card = 4 := by
    have hcompl := Finset.card_compl ({c, a, b} : Finset (Fin 7))
    rw [Fintype.card_fin, hcab_card] at hcompl
    change Kdisj.card = 7 - 3 at hcompl
    omega
  have hdisj_eq1 : ∀ k ∈ Kdisj, (G.neighborFinset w ∩ soBlock F c k).card = 1 := by
    intro k hk
    simp only [Kdisj, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨hkc, hka, hkb⟩ := hk
    exact isQ2Pair_disj_soBlock_deg_one F (Ne.symm hkc) hab (hk14 k hkc hka hkb)
      hca.symm (Ne.symm hka) hcb.symm (Ne.symm hkb) hw
  have hzero : ∀ q : Fin 7, q ≠ c → q ∉ Kdisj → G.neighborFinset w ∩ soBlock F c q = ∅ := by
    intro q hqc hq_not
    have hsub : insert q Kdisj ⊆ ({c} : Finset (Fin 7))ᶜ := by
      intro k hk
      simp only [Finset.mem_insert, Kdisj, Finset.mem_compl, Finset.mem_singleton, not_or] at hk ⊢
      rcases hk with rfl | hk
      · exact hqc
      · exact hk.1
    have hins :=
      Finset.sum_insert (f := fun k => (G.neighborFinset w ∩ soBlock F c k).card) hq_not
    have hle_sum :
        (G.neighborFinset w ∩ soBlock F c q).card +
          ∑ k ∈ Kdisj, (G.neighborFinset w ∩ soBlock F c k).card ≤ 4 := by
      rw [← hins, ← hsum4]
      exact Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_congr rfl hdisj_eq1, Finset.sum_const, smul_eq_mul, mul_one, hKdisj_card]
      at hle_sum
    exact Finset.card_eq_zero.mp (by omega)
  exact ⟨hzero a hca.symm (by simp [Kdisj]), hzero b hcb.symm (by simp [Kdisj])⟩

/-- **Wave-20 `q₂`-Partner Exclusion (`12` Center-Incident Orbits Eliminated):**
In any Conway-99 `p = 2` involution frame `F` carrying `K_{1,4}` centered at `c` with missing
leaves `a, b`, every vertex `w ∈ soBlock F a b` has `q2 G t w ∩ soBlock F c k = ∅` for all
`k ≠ c` (eliminating all `12` center-incident `t`-orbits and leaving exact `41 - 12 = 29`
candidate `q₂`-partner orbits). -/
theorem k14_disj_q2_disjoint_center_spokes (F : InvolutionFrame G t) {c a b : Fin 7}
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (hk14 : ∀ k : Fin 7, k ≠ c → k ≠ a → k ≠ b → IsQ2Pair F c k)
    {w : V} (hw : w ∈ soBlock F a b) :
    ∀ k : Fin 7, k ≠ c → q2 G t w ∩ soBlock F c k = ∅ := by
  intro k hkc
  obtain ⟨ha0, hb0⟩ := k14_disj_no_missing_spoke_neighbor F hca hcb hab hk14 hw
  by_cases hka : k = a
  · subst hka
    refine Finset.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
    simp only [Finset.mem_inter, q2] at hu
    exact Finset.notMem_empty u (ha0 ▸ Finset.mem_inter.mpr ⟨hu.1.1, hu.2⟩)
  by_cases hkb : k = b
  · subst hkb
    refine Finset.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
    simp only [Finset.mem_inter, q2] at hu
    exact Finset.notMem_empty u (hb0 ▸ Finset.mem_inter.mpr ⟨hu.1.1, hu.2⟩)
  -- For `k ∉ {c, a, b}`, `|N(w) ∩ soBlock F c k| = 1`, whereas any `u ∈ q2 G t w ∩ soBlock F c k`
  -- produces two distinct vertices `{u, t u} ⊆ N(w) ∩ soBlock F c k`.
  have hdeg1 : (G.neighborFinset w ∩ soBlock F c k).card = 1 :=
    isQ2Pair_disj_soBlock_deg_one F hkc.symm hab (hk14 k hkc hka hkb)
      hca.symm (Ne.symm hka) hcb.symm (Ne.symm hkb) hw
  refine Finset.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
  simp only [Finset.mem_inter, q2, SimpleGraph.mem_neighborFinset] at hu
  obtain ⟨⟨hwu, htwu⟩, hu_ck⟩ := hu
  obtain ⟨s₁, s₂, rfl⟩ := (mem_soBlock_iff F c k u).mp hu_ck
  have htu_eq : t (zVert F c s₁ k s₂) = zVert F c (!s₁) k (!s₂) :=
    zVert_t_apply F hkc.symm s₁ s₂
  have htu_ck : t (zVert F c s₁ k s₂) ∈ soBlock F c k :=
    (mem_soBlock_iff F c k _).mpr ⟨!s₁, !s₂, htu_eq⟩
  have htu_ne : zVert F c s₁ k s₂ ≠ t (zVert F c s₁ k s₂) := by
    rw [htu_eq]
    intro h
    have := (zVert_eq_iff F hkc.symm hkc.symm s₁ s₂ (!s₁) (!s₂)).mp h
    cases s₁ <;> simp [hkc.symm] at this
  have hwtu : G.Adj w (t (zVert F c s₁ k s₂)) := by
    have h' := t.map_rel_iff.mpr htwu
    rwa [F.ht2 w] at h'
  have hpair_sub :
      ({zVert F c s₁ k s₂, t (zVert F c s₁ k s₂)} : Finset V) ⊆
        G.neighborFinset w ∩ soBlock F c k := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwu, hu_ck⟩
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwtu, htu_ck⟩
  have hle := Finset.card_le_card hpair_sub
  rw [Finset.card_pair htu_ne, hdeg1] at hle
  omega

/-- Concrete `(0, 1)..(0, 4)` specialization for `x₅₆ = z(5L, 6L) ∈ S₅₆`:
`N(x₅₆) ∩ (T_{0,5} ∪ T_{0,6}) = ∅` and `q₂(x₅₆) ∩ T_{0,k} = ∅` for all `k ≠ 0`. -/
theorem k14_0_s56_no_t056_neighbor (F : InvolutionFrame G t)
    (h01 : IsQ2Pair F 0 1) (h02 : IsQ2Pair F 0 2)
    (h03 : IsQ2Pair F 0 3) (h04 : IsQ2Pair F 0 4) :
    G.neighborFinset (zVert F 5 false 6 false) ∩ (soBlock F 0 5 ∪ soBlock F 0 6) = ∅ ∧
    ∀ k : Fin 7, k ≠ 0 → q2 G t (zVert F 5 false 6 false) ∩ soBlock F 0 k = ∅ := by
  have hk14 : ∀ k : Fin 7, k ≠ 0 → k ≠ 5 → k ≠ 6 → IsQ2Pair F 0 k := by
    intro k hk0 hk5 hk6
    fin_cases k
    · exact absurd rfl hk0
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact absurd rfl hk5
    · exact absurd rfl hk6
  have hw : zVert F 5 false 6 false ∈ soBlock F 5 6 :=
    (mem_soBlock_iff F 5 6 _).mpr ⟨false, false, rfl⟩
  have h05 : (0 : Fin 7) ≠ 5 := by decide
  have h06 : (0 : Fin 7) ≠ 6 := by decide
  have h56 : (5 : Fin 7) ≠ 6 := by decide
  obtain ⟨h5, h6⟩ := k14_disj_no_missing_spoke_neighbor F h05 h06 h56 hk14 hw
  refine ⟨?_, k14_disj_q2_disjoint_center_spokes F h05 h06 h56 hk14 hw⟩
  rw [Finset.inter_union_distrib_left, h5, h6, Finset.empty_union]

end K14Counting

section P2Turan20

/-! ### Section 1: Forbidden Family `ℱ_min^(20)` and `6` Canonical Survivors -/

/-- `K_{1,4}` (`01, 02, 03, 04`) on `Fin 5`. -/
def graphK14 : SimpleGraph (Fin 5) :=
  fromEdgeList [(0, 1), (0, 2), (0, 3), (0, 4)]

instance : DecidableRel graphK14.Adj :=
  inferInstanceAs (DecidableRel (fromEdgeList [(0, 1), (0, 2), (0, 3), (0, 4)]).Adj)

/-- A simple graph on `Fin 7` avoids `ℱ_min^(20)` iff it contains none of the `4` minimal
forbidden graphs `{3 K₂, P₃ ∪ K₂, P₄, K_{1,4}}` as a non-induced subgraph. -/
def AvoidsF20 (G : SimpleGraph (Fin 7)) : Prop :=
  ¬ ContainsSubgraph G graph3K2 ∧
  ¬ ContainsSubgraph G graphP3K2 ∧
  ¬ ContainsSubgraph G graphP4 ∧
  ¬ ContainsSubgraph G graphK14

/-- Identifier for the exact `6` isomorphism classes of `ℱ_min^(20)`-free `7`-vertex graphs. -/
inductive Survivor20Id : Type
  | empty
  | K2
  | P3
  | twoK2
  | K13
  | K3
  deriving DecidableEq

/-- Canonical bijection `Survivor20Id ≃ Fin 6`. -/
def Survivor20Id.equivFin : Survivor20Id ≃ Fin 6 where
  toFun
    | .empty => 0
    | .K2 => 1
    | .P3 => 2
    | .twoK2 => 3
    | .K13 => 4
    | .K3 => 5
  invFun
    | ⟨0, _⟩ => .empty
    | ⟨1, _⟩ => .K2
    | ⟨2, _⟩ => .P3
    | ⟨3, _⟩ => .twoK2
    | ⟨4, _⟩ => .K13
    | ⟨5, _⟩ => .K3
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Survivor20Id :=
  Fintype.ofEquiv (Fin 6) Survivor20Id.equivFin.symm

/-- Canonical embedding of the `6` Wave-20 survivors into the `7` Wave-19 survivors. -/
def Survivor20Id.toSurvivor19Id : Survivor20Id → Survivor19Id
  | .empty => .empty
  | .K2 => .K2
  | .P3 => .P3
  | .twoK2 => .twoK2
  | .K13 => .K13
  | .K3 => .K3

private lemma Survivor20Id.toSurvivor19Id_injective :
    Function.Injective Survivor20Id.toSurvivor19Id := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- Exact count of surviving `ℱ_min^(20)`-free `7`-vertex isomorphism classes (`6`). -/
theorem card_survivor20Id : Fintype.card Survivor20Id = 6 := by
  rw [Fintype.card_congr Survivor20Id.equivFin, Fintype.card_fin]

/-- Canonical `7`-vertex graph representative for each of the `6` surviving classes. -/
def survivor20Graph (id : Survivor20Id) : SimpleGraph (Fin 7) :=
  survivor19Graph id.toSurvivor19Id

instance (id : Survivor20Id) : DecidableRel (survivor20Graph id).Adj :=
  inferInstanceAs (DecidableRel (survivor19Graph id.toSurvivor19Id).Adj)

/-- Exact edge count of each of the `6` canonical surviving graphs. -/
theorem survivor20Graph_edge_card (id : Survivor20Id) :
    (survivor20Graph id).edgeFinset.card =
      match id with
      | .empty => 0
      | .K2 => 1
      | .P3 => 2
      | .twoK2 => 2
      | .K13 => 3
      | .K3 => 3 := by
  cases id <;> exact survivor19Graph_edge_card _

/-- Exact edge-count histogram `0:1, 1:1, 2:2, 3:2` (and `0` survivors at `4`, `5`, or `6` edges)
across all `6` survivors of `ℱ_min^(20)`. -/
theorem survivor20_edge_histogram :
    (Finset.univ.filter fun id : Survivor20Id => (survivor20Graph id).edgeFinset.card = 0).card = 1 ∧
    (Finset.univ.filter fun id : Survivor20Id => (survivor20Graph id).edgeFinset.card = 1).card = 1 ∧
    (Finset.univ.filter fun id : Survivor20Id => (survivor20Graph id).edgeFinset.card = 2).card = 2 ∧
    (Finset.univ.filter fun id : Survivor20Id => (survivor20Graph id).edgeFinset.card = 3).card = 2 ∧
    (Finset.univ.filter fun id : Survivor20Id => (survivor20Graph id).edgeFinset.card = 4).card = 0 ∧
    (Finset.univ.filter fun id : Survivor20Id => (survivor20Graph id).edgeFinset.card = 5).card = 0 ∧
    (Finset.univ.filter fun id : Survivor20Id => (survivor20Graph id).edgeFinset.card = 6).card = 0 := by
  have hcnt : ∀ m : ℕ,
      (Finset.univ.filter fun id : Survivor20Id => (survivor20Graph id).edgeFinset.card = m).card =
        (Finset.univ.filter fun i : Fin 6 =>
          (match Survivor20Id.equivFin.symm i with
          | .empty => 0
          | .K2 => 1
          | .P3 => 2
          | .twoK2 => 2
          | .K13 => 3
          | .K3 => 3) = m).card := by
    intro m
    refine Finset.card_bij (fun id _ => Survivor20Id.equivFin id) ?_
      (fun _ _ _ _ h => Survivor20Id.equivFin.injective h) ?_
    · intro id hid
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.symm_apply_apply, ← survivor20Graph_edge_card id]
      exact (Finset.mem_filter.mp hid).2
    · intro i hi
      refine ⟨Survivor20Id.equivFin.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Equiv.apply_symm_apply _ _⟩
      rw [survivor20Graph_edge_card]
      exact (Finset.mem_filter.mp hi).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hcnt] <;> decide

/-- All `6` canonical surviving `7`-vertex graphs are pairwise non-isomorphic. -/
theorem survivor20Graph_pairwise_noniso :
    ∀ a b : Survivor20Id, Nonempty (survivor20Graph a ≃g survivor20Graph b) → a = b := fun _ _ h =>
  Survivor20Id.toSurvivor19Id_injective (survivor19Graph_pairwise_noniso _ _ h)

/-! ### Section 2: Subsumption, Exact `6`-Survivor Classification & Extremal Bounds (`ex(7) = 3`, `Δ ≤ 3`) -/

private lemma containsSubgraph_of_iso20 {α β γ : Type*} {G₁ : SimpleGraph β} {G₂ : SimpleGraph γ}
    {H : SimpleGraph α} (e : G₁ ≃g G₂) (h : ContainsSubgraph G₁ H) :
    ContainsSubgraph G₂ H := by
  obtain ⟨f, hfi, hfa⟩ := h
  exact ⟨e ∘ f, e.injective.comp hfi, fun u v huv => e.map_rel_iff.mpr (hfa u v huv)⟩

private lemma avoidsF20_of_iso {G₁ G₂ : SimpleGraph (Fin 7)} (e : G₁ ≃g G₂)
    (h : AvoidsF20 G₁) : AvoidsF20 G₂ :=
  ⟨fun hc => h.1 (containsSubgraph_of_iso20 e.symm hc),
   fun hc => h.2.1 (containsSubgraph_of_iso20 e.symm hc),
   fun hc => h.2.2.1 (containsSubgraph_of_iso20 e.symm hc),
   fun hc => h.2.2.2 (containsSubgraph_of_iso20 e.symm hc)⟩

private lemma edgeFinset_card_le_of_sub20 {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph β} {H : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : ContainsSubgraph G H) : H.edgeFinset.card ≤ G.edgeFinset.card := by
  obtain ⟨f, hfi, hfa⟩ := h
  have hsub : H.edgeFinset.image (Sym2.map f) ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with
    | _ u v =>
      exact SimpleGraph.mem_edgeFinset.mpr (hfa u v (SimpleGraph.mem_edgeFinset.mp he'))
  calc H.edgeFinset.card = (H.edgeFinset.image (Sym2.map f)).card :=
        (Finset.card_image_of_injective _ (Sym2.map.injective hfi)).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card hsub

private lemma edgeFinset_card_eq_of_iso20 {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.edgeFinset.card = H.edgeFinset.card := by
  refine Finset.card_bij (fun s _ => Sym2.map e s) ?_ ?_ ?_
  · intro s hs
    induction s using Sym2.ind with
    | _ u v =>
      exact SimpleGraph.mem_edgeFinset.mpr (e.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp hs))
  · intro s₁ _ s₂ _ h; exact Sym2.map.injective e.injective h
  · intro s hs
    induction s using Sym2.ind with
    | _ u v =>
      refine ⟨s(e.symm u, e.symm v), SimpleGraph.mem_edgeFinset.mpr ?_, by simp⟩
      have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp hs
      exact e.map_rel_iff.mp (by simpa using hadj)

private lemma degree_eq_of_iso20 {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : α) : G.degree v = H.degree (e v) := by
  refine Finset.card_bij (fun w _ => e w) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro w hw
    exact (SimpleGraph.mem_neighborFinset H _ _).mpr
      (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset G _ _).mp hw))
  · intro w hw
    refine ⟨e.symm w, (SimpleGraph.mem_neighborFinset G _ _).mpr ?_, e.apply_symm_apply w⟩
    have hadj : H.Adj (e v) w := (SimpleGraph.mem_neighborFinset H _ _).mp hw
    exact e.map_rel_iff.mp (by simpa using hadj)

private lemma graphK14_edge_card : graphK14.edgeFinset.card = 4 := by
  have hh := graphK14.sum_degrees_eq_twice_card_edges
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hh
  change graphK14.degree 0 + (graphK14.degree 1 + (graphK14.degree 2 +
    (graphK14.degree 3 + graphK14.degree 4))) = _ at hh
  have hs : graphK14.degree 0 + graphK14.degree 1 + graphK14.degree 2 +
      graphK14.degree 3 + graphK14.degree 4 = 8 := by decide
  omega

/-- **Subsumption (`ℱ_min^(20) ⟹ ℱ_min^(19)`):**
Since `K_{1,4} ⊆ K_{1,5}`, every `ℱ_min^(20)`-free graph on `Fin 7` is `ℱ_min^(19)`-free. -/
theorem avoidsF20_imp_avoidsF19 {G : SimpleGraph (Fin 7)} (hG : AvoidsF20 G) :
    AvoidsF19 G := by
  refine ⟨hG.1, hG.2.1, hG.2.2.1, fun hc => hG.2.2.2 ?_⟩
  obtain ⟨f, hfi, hfa⟩ := hc
  let emb : Fin 5 → Fin 6 := fun i => ⟨i.val, by omega⟩
  have hemb_inj : Function.Injective emb := fun _ _ h =>
    Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h)
  have hemb_adj : ∀ u v : Fin 5, graphK14.Adj u v → graphK15.Adj (emb u) (emb v) := by decide
  exact ⟨f ∘ emb, hfi.comp hemb_inj, fun u v huv => hfa _ _ (hemb_adj u v huv)⟩

/-- Every one of the `6` canonical surviving graphs avoids all `4` forbidden graphs in `ℱ_min^(20)`. -/
theorem survivor20Graph_avoidsF20 (id : Survivor20Id) : AvoidsF20 (survivor20Graph id) := by
  have h19 := survivor19Graph_avoidsF19 id.toSurvivor19Id
  refine ⟨h19.1, h19.2.1, h19.2.2.1, fun hc => ?_⟩
  have hle := edgeFinset_card_le_of_sub20 hc
  have h4 := graphK14_edge_card
  have h3 : (survivor20Graph id).edgeFinset.card ≤ 3 := by
    rw [survivor20Graph_edge_card id]
    cases id <;> decide
  omega

/-- **Forward `6`-Graph Classification:**
Every `ℱ_min^(20)`-free `7`-vertex graph is isomorphic to one of the `6` canonical surviving
graphs `{∅, K₂, P₃, 2 K₂, K_{1,3}, K₃}`. -/
theorem p2_turan20_classification {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF20 G) :
    ∃ id : Survivor20Id, Nonempty (G ≃g survivor20Graph id) := by
  obtain ⟨id, ⟨e⟩⟩ := p2_turan19_classification (avoidsF20_imp_avoidsF19 hG)
  cases id with
  | empty => exact ⟨.empty, ⟨e⟩⟩
  | K2 => exact ⟨.K2, ⟨e⟩⟩
  | P3 => exact ⟨.P3, ⟨e⟩⟩
  | twoK2 => exact ⟨.twoK2, ⟨e⟩⟩
  | K13 => exact ⟨.K13, ⟨e⟩⟩
  | K3 => exact ⟨.K3, ⟨e⟩⟩
  | K14 =>
    exfalso
    have hsub : ContainsSubgraph (survivor19Graph .K14) graphK14 :=
      ⟨fun i : Fin 5 => ⟨i.val, by omega⟩,
        fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h), by decide⟩
    exact hG.2.2.2 (containsSubgraph_of_iso20 e.symm hsub)

/-- **Exact Characterization of `ℱ_min^(20)`-Free `7`-Vertex Graphs:**
`G` avoids `ℱ_min^(20) = {3 K₂, P₃ ∪ K₂, P₄, K_{1,4}}` if and only if `G` is isomorphic to
one of the exact `6` canonical survivors. -/
theorem avoidsF20_iff_exists_survivor20 {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj] :
    AvoidsF20 G ↔ ∃ id : Survivor20Id, Nonempty (G ≃g survivor20Graph id) := by
  constructor
  · exact p2_turan20_classification
  · rintro ⟨id, ⟨e⟩⟩
    exact avoidsF20_of_iso e.symm (survivor20Graph_avoidsF20 id)

/-- **Complete Structural Classification (`G_{L₂(3)} ∈ {K_{1,0..3}, K₃, 2 K₂}`):**
Every `ℱ_min^(20)`-free `7`-vertex graph is either a small star with at most `3` edges (`K_{1,k}`,
`0 ≤ k ≤ 3`), isomorphic to `K₃`, or isomorphic to `2 K₂`. -/
theorem p2_turan20_star_or_k3_or_2k2 {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF20 G) :
    (IsStar G ∧ G.edgeFinset.card ≤ 3) ∨
    Nonempty (G ≃g survivor20Graph .K3) ∨
    Nonempty (G ≃g survivor20Graph .twoK2) := by
  have he3 : G.edgeFinset.card ≤ 3 := by
    obtain ⟨id, ⟨e⟩⟩ := p2_turan20_classification hG
    rw [edgeFinset_card_eq_of_iso20 e, survivor20Graph_edge_card id]
    cases id <;> decide
  rcases p2_turan19_star_or_k3_or_2k2 (avoidsF20_imp_avoidsF19 hG) with ⟨hstar, _⟩ | hK3 | h2K2
  · exact Or.inl ⟨hstar, he3⟩
  · exact Or.inr (Or.inl hK3)
  · exact Or.inr (Or.inr h2K2)

/-- **Turán Bound (`ex(7; ℱ_min^(20)) = 3`):**
Every `ℱ_min^(20)`-free `7`-vertex graph has at most `3` edges, and both `K_{1,3}` and `K₃`
achieve `3`. -/
theorem p2_turan20_edge_le_three {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF20 G) :
    G.edgeFinset.card ≤ 3 ∧
      (AvoidsF20 (survivor20Graph .K13) ∧ (survivor20Graph .K13).edgeFinset.card = 3) ∧
      (AvoidsF20 (survivor20Graph .K3) ∧ (survivor20Graph .K3).edgeFinset.card = 3) := by
  obtain ⟨id, ⟨e⟩⟩ := p2_turan20_classification hG
  refine ⟨?_,
    ⟨survivor20Graph_avoidsF20 .K13, survivor20Graph_edge_card .K13⟩,
    ⟨survivor20Graph_avoidsF20 .K3, survivor20Graph_edge_card .K3⟩⟩
  rw [edgeFinset_card_eq_of_iso20 e, survivor20Graph_edge_card id]
  cases id <;> decide

/-- **Maximum Degree Bound (`Δ(G_{L₂(3)}) ≤ 3`):**
Every `ℱ_min^(20)`-free `7`-vertex graph has maximum degree at most `3`. -/
theorem p2_turan20_maxDeg_le_three {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF20 G) :
    ∀ v : Fin 7, G.degree v ≤ 3 := by
  obtain ⟨id, ⟨e⟩⟩ := p2_turan20_classification hG
  intro v
  rw [degree_eq_of_iso20 e v]
  generalize e v = u
  cases id <;> revert u <;> decide

/-- **Exact Extremal `3`-Edge Survivors (`{K₃, K_{1,3}}`):**
An `ℱ_min^(20)`-free `7`-vertex graph has `3` edges if and only if it is isomorphic to `K₃`
or `K_{1,3}`. -/
theorem p2_turan20_max_edge_is_k3_or_k13 {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF20 G) :
    G.edgeFinset.card = 3 ↔
      Nonempty (G ≃g survivor20Graph .K3) ∨ Nonempty (G ≃g survivor20Graph .K13) := by
  constructor
  · intro hc
    obtain ⟨id, ⟨e⟩⟩ := p2_turan20_classification hG
    have hid : (survivor20Graph id).edgeFinset.card = 3 := by
      rw [← edgeFinset_card_eq_of_iso20 e, hc]
    rw [survivor20Graph_edge_card id] at hid
    cases id with
    | K3 => exact Or.inl ⟨e⟩
    | K13 => exact Or.inr ⟨e⟩
    | empty | K2 | P3 | twoK2 => simp at hid
  · rintro (h | h)
    · obtain ⟨e⟩ := h; rw [edgeFinset_card_eq_of_iso20 e, survivor20Graph_edge_card .K3]
    · obtain ⟨e⟩ := h; rw [edgeFinset_card_eq_of_iso20 e, survivor20Graph_edge_card .K13]

/-! ### Section 3: Minimality (Pairwise Incomparability) of `ℱ_min^(20)` -/

/-- **Minimality of `ℱ_min^(20)`:** the `4` forbidden graphs `{3 K₂, P₃ ∪ K₂, P₄, K_{1,4}}`
are pairwise incomparable under non-induced subgraph containment (all `12` ordered pairs). -/
theorem f20_pairwise_incomparable :
    ¬ ContainsSubgraph graph3K2 graphP3K2 ∧
    ¬ ContainsSubgraph graph3K2 graphP4 ∧
    ¬ ContainsSubgraph graph3K2 graphK14 ∧
    ¬ ContainsSubgraph graphP3K2 graph3K2 ∧
    ¬ ContainsSubgraph graphP3K2 graphP4 ∧
    ¬ ContainsSubgraph graphP3K2 graphK14 ∧
    ¬ ContainsSubgraph graphP4 graph3K2 ∧
    ¬ ContainsSubgraph graphP4 graphP3K2 ∧
    ¬ ContainsSubgraph graphP4 graphK14 ∧
    ¬ ContainsSubgraph graphK14 graph3K2 ∧
    ¬ ContainsSubgraph graphK14 graphP3K2 ∧
    ¬ ContainsSubgraph graphK14 graphP4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f18_pairwise_incomparable
  have hK14_star : ∀ u v : Fin 5, graphK14.Adj u v → u = 0 ∨ v = 0 := by decide
  have hno2K2 : ∀ a b x y : Fin 5, a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      ¬ (graphK14.Adj a b ∧ graphK14.Adj x y) := by
    intro a b x y hax hay hbx hby ⟨hab, hxy⟩
    rcases hK14_star a b hab with rfl | rfl <;> rcases hK14_star x y hxy with h | h
    · exact hax h.symm
    · exact hay h.symm
    · exact hbx h.symm
    · exact hby h.symm
  have h3K2_e : graph3K2.edgeFinset.card = 3 := by
    have hh := graph3K2.sum_degrees_eq_twice_card_edges
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hh
    change graph3K2.degree 0 + (graph3K2.degree 1 + (graph3K2.degree 2 +
      (graph3K2.degree 3 + (graph3K2.degree 4 + graph3K2.degree 5)))) = _ at hh
    have hs : graph3K2.degree 0 + graph3K2.degree 1 + graph3K2.degree 2 +
        graph3K2.degree 3 + graph3K2.degree 4 + graph3K2.degree 5 = 6 := by decide
    omega
  have hP3K2_e : graphP3K2.edgeFinset.card = 3 := by
    have hh := graphP3K2.sum_degrees_eq_twice_card_edges
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hh
    change graphP3K2.degree 0 + (graphP3K2.degree 1 + (graphP3K2.degree 2 +
      (graphP3K2.degree 3 + graphP3K2.degree 4))) = _ at hh
    have hs : graphP3K2.degree 0 + graphP3K2.degree 1 + graphP3K2.degree 2 +
        graphP3K2.degree 3 + graphP3K2.degree 4 = 6 := by decide
    omega
  have hP4_e : graphP4.edgeFinset.card = 3 := by
    have hh := graphP4.sum_degrees_eq_twice_card_edges
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hh
    change graphP4.degree 0 + (graphP4.degree 1 + (graphP4.degree 2 + graphP4.degree 3)) = _ at hh
    have hs : graphP4.degree 0 + graphP4.degree 1 + graphP4.degree 2 + graphP4.degree 3 = 6 := by
      decide
    omega
  have hK14_e := graphK14_edge_card
  refine ⟨h1, h2, fun hc => ?_, h3, h4, fun hc => ?_, h5, h6, fun hc => ?_, ?_, ?_, ?_⟩
  · have := edgeFinset_card_le_of_sub20 hc; omega
  · have := edgeFinset_card_le_of_sub20 hc; omega
  · have := edgeFinset_card_le_of_sub20 hc; omega
  · rintro ⟨f, hfi, hfa⟩
    exact hno2K2 (f 0) (f 1) (f 2) (f 3)
      (fun h => (by decide : (0 : Fin 6) ≠ 2) (hfi h))
      (fun h => (by decide : (0 : Fin 6) ≠ 3) (hfi h))
      (fun h => (by decide : (1 : Fin 6) ≠ 2) (hfi h))
      (fun h => (by decide : (1 : Fin 6) ≠ 3) (hfi h))
      ⟨hfa 0 1 (by decide), hfa 2 3 (by decide)⟩
  · rintro ⟨f, hfi, hfa⟩
    exact hno2K2 (f 0) (f 1) (f 3) (f 4)
      (fun h => (by decide : (0 : Fin 5) ≠ 3) (hfi h))
      (fun h => (by decide : (0 : Fin 5) ≠ 4) (hfi h))
      (fun h => (by decide : (1 : Fin 5) ≠ 3) (hfi h))
      (fun h => (by decide : (1 : Fin 5) ≠ 4) (hfi h))
      ⟨hfa 0 1 (by decide), hfa 3 4 (by decide)⟩
  · rintro ⟨f, hfi, hfa⟩
    exact hno2K2 (f 0) (f 1) (f 2) (f 3)
      (fun h => (by decide : (0 : Fin 4) ≠ 2) (hfi h))
      (fun h => (by decide : (0 : Fin 4) ≠ 3) (hfi h))
      (fun h => (by decide : (1 : Fin 4) ≠ 2) (hfi h))
      (fun h => (by decide : (1 : Fin 4) ≠ 3) (hfi h))
      ⟨hfa 0 1 (by decide), hfa 2 3 (by decide)⟩

/-! ### Section 4: Direct Wave-20 Reduction on `G_{L₂(3)}` (`l23PairGraph F`) -/

section L23PairGraphBridge20

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- **Combined Wave-20 Reduction on `G_{L₂(3)}`:**
If `l23PairGraph F` avoids `ℱ_min^(18)` and avoids `K_{1,4}`, then it avoids `ℱ_min^(20)`. -/
theorem l23PairGraph_avoidsF20_of_avoidsF18_and_k14 (F : InvolutionFrame G t)
    (h18 : AvoidsF18 (l23PairGraph F))
    (hno14 : ¬ ContainsSubgraph (l23PairGraph F) graphK14) :
    AvoidsF20 (l23PairGraph F) :=
  ⟨h18.1, h18.2.1, h18.2.2, hno14⟩

/-- **Complete Wave-20 Bounds on `G_{L₂(3)}`:**
If `l23PairGraph F` avoids `ℱ_min^(18)` and avoids `K_{1,4}`, then it is isomorphic to one of
the `6` survivors `{∅, K₂, P₃, 2 K₂, K_{1,3}, K₃}`, has at most `3` edges (so `t` stabilizes at
most `3` induced `L₂(3)` subgraphs), and has maximum degree at most `3`. -/
theorem l23PairGraph_bounds_of_avoidsF18_and_k14 (F : InvolutionFrame G t)
    [DecidableRel (l23PairGraph F).Adj]
    (h18 : AvoidsF18 (l23PairGraph F))
    (hno14 : ¬ ContainsSubgraph (l23PairGraph F) graphK14) :
    (∃ id : Survivor20Id, Nonempty (l23PairGraph F ≃g survivor20Graph id)) ∧
    (l23PairGraph F).edgeFinset.card ≤ 3 ∧
    (∀ v : Fin 7, (l23PairGraph F).degree v ≤ 3) := by
  have h20 := l23PairGraph_avoidsF20_of_avoidsF18_and_k14 F h18 hno14
  exact ⟨p2_turan20_classification h20,
         (p2_turan20_edge_le_three h20).1,
         p2_turan20_maxDeg_le_three h20⟩

end L23PairGraphBridge20

end P2Turan20

end Graphs.Conway99
