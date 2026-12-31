import Graphs.Conway99.P2Turan18
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
# Conway-99 `p = 2` Counting Theorem `K_{1,5} ⟹ K_{1,6}` and Exact `7`-Survivor Turán Classification (`ℱ_min^(19)`)

Building on `Graphs.Conway99.L23Involution`, `Graphs.Conway99.L23Disjoint`, and
`Graphs.Conway99.P2Turan18`, this module formalizes the Wave-19 Conway-99 `p = 2` results
(`c99_wave19_p2/FINDINGS.md`):

1. **Elementary Counting Theorem `K_{1,5} ⟹ K_{1,6}` (`k15_implies_k16`, `k15_0_implies_k16_0`):**
   In any Conway-99 `p = 2` involution frame `F` carrying `K_{1,5}` centered at `c : Fin 7`
   with missing leaf `q ≠ c` (in particular `(0, 1)..(0, 5)` with missing leaf `6`), the sixth
   spoke `(c, q)` is uniquely forced to satisfy `IsQ2Pair F c q` (`q₂(S_{c,q}) = O_{c,q}`):
   - All `10` orbits inside `⋃_{k ∉ {c,q}} SO_{c,k}` are eliminated by `isQ2Pair_cross_empty`.
   - Every one of the `30` orbits in `SO_{a,b}` (`c ∉ {a, b}`) has exact total degree `4` into
     `⋃_{k ≠ c} SO_{c,k}` (by `gamma2_double_count_subset` at `S = {c}`), while at least `3`
     disjoint spokes `k ∉ {c, q, a, b}` each contribute `1` tight neighbor, leaving at most
     `1 < 2` neighbors in `SO_{c,q}`.
   - Hence `l23PairGraph F` contains `K_{1,5}` iff it contains `K_{1,6}`
     (`l23PairGraph_contains_k15_iff_contains_k16`, `l23PairGraph_avoids_k15_of_avoids_k16`,
     `l23PairGraph_avoidsF19_of_avoidsF18_and_k16`).
2. **Exact `7 / 1,044`-Survivor Turán Classification for `ℱ_min^(19) = {3 K₂, P₃ ∪ K₂, P₄, K_{1,5}}`**
   (`card_survivor19Id`, `survivor19Graph_edge_card`, `survivor19_edge_histogram`,
   `survivor19Graph_pairwise_noniso`, `survivor19Graph_avoidsF19`, `p2_turan19_classification`,
   `avoidsF19_iff_exists_survivor19`):
   `G` avoids `ℱ_min^(19)` iff `G` is isomorphic to one of the exact `7` pairwise non-isomorphic
   surviving graphs `{∅, K₂, P₃, 2 K₂, K_{1,3}, K₃, K_{1,4}}`, with exact edge-count histogram
   `0:1, 1:1, 2:2, 3:2, 4:1`.
3. **Extremal Bounds & Uniqueness (`ex(7; ℱ_min^(19)) = 4`, `Δ ≤ 4`)**
   (`p2_turan19_star_or_k3_or_2k2`, `p2_turan19_edge_le_four`, `p2_turan19_maxDeg_le_four`,
   `p2_turan19_unique_max_edge_k14`):
   every `ℱ_min^(19)`-free `7`-vertex graph is a star `K_{1,k}` (`0 ≤ k ≤ 4`), `K₃`, or `2 K₂`,
   satisfies `|E(G)| ≤ 4` and `Δ(G) ≤ 4`, and achieves `|E(G)| = 4` iff `G ≅ K_{1,4}`.
4. **Minimality of `ℱ_min^(19)` (`f19_pairwise_incomparable`):**
   the `4` forbidden graphs `{3 K₂, P₃ ∪ K₂, P₄, K_{1,5}}` are pairwise incomparable under
   non-induced subgraph containment.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section K15ImpliesK16

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- The `7`-vertex coordinate-`L₂(3)` pair graph `G_{L₂(3)} ⊆ K₇` of an involution frame `F`:
distinct indices `i ≠ j : Fin 7` are adjacent iff `IsQ2Pair F i j` (i.e., `H_{ij} ≅ L₂(3)`). -/
def l23PairGraph (F : InvolutionFrame G t) : SimpleGraph (Fin 7) where
  Adj i j := i ≠ j ∧ IsQ2Pair F i j
  symm := ⟨fun _ _ ⟨hne, hq⟩ => ⟨hne.symm, isQ2Pair_symm F hne hq⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Elementary Counting Theorem (`K_{1,5} ⟹ K_{1,6}` for any center `c` and missing leaf `q`):**
If an involution frame `F` of a Conway-99 graph satisfies `IsQ2Pair F c k` for all five
`k ∈ Fin 7 \ {c, q}`, then `IsQ2Pair F c q` (`q₂(S_{c,q}) = O_{c,q}`) is uniquely forced. -/
theorem k15_implies_k16 (F : InvolutionFrame G t) {c q : Fin 7} (hcq : c ≠ q)
    (hk15 : ∀ k : Fin 7, k ≠ c → k ≠ q → IsQ2Pair F c k) :
    IsQ2Pair F c q := by
  set s₀ := zVert F c false q false
  set s₁ := zVert F c true q true
  have hts₀ : t s₀ = s₁ := zVert_t_apply F hcq false false
  have hs₀_g2 : s₀ ∈ gamma2 G F.v₀ := zVert_mem_gamma2 F hcq false false
  have hs₀_ne_s₁ : s₀ ≠ s₁ := by
    intro h
    have := (zVert_eq_iff F hcq hcq false false true true).mp h
    simp [hcq] at this
  have hq2_props : (q2 G t s₀).card = 2 ∧ q2 G t s₀ ⊆ gamma2 G F.v₀ := by
    obtain ⟨_, _, _, _, v₀', hfix', _, _, hq2p, _⟩ :=
      conway99_involution_unique F.hG t F.ht2 F.ht_ne
    have hv0_eq : v₀' = F.v₀ := (F.fix_iff v₀').mp ((hfix' v₀').mpr rfl)
    rw [hv0_eq] at hq2p
    exact ⟨(hq2p s₀ hs₀_g2).1, (hq2p s₀ hs₀_g2).2.1⟩
  have hO_card : (oppOrbit F c q).card = 2 := by
    dsimp only [oppOrbit]
    apply Finset.card_pair
    intro h
    have := (zVert_eq_iff F hcq hcq false true true false).mp h
    simp [hcq] at this
  have hsub : q2 G t s₀ ⊆ oppOrbit F c q := by
    intro w hw
    have hw_g2 : w ∈ gamma2 G F.v₀ := hq2_props.2 hw
    have hw_adj : G.Adj s₀ w ∧ G.Adj s₁ w := by
      simp only [q2, hts₀, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
      exact hw
    -- Helper handling any `w ∈ soBlock F c k` (`k ≠ c`):
    -- `k = q` forces `w ∈ oppOrbit F c q`; `k ≠ q` is impossible by `isQ2Pair_cross_empty`.
    have hcase_c : ∀ {k : Fin 7}, k ≠ c → w ∈ soBlock F c k → w ∈ oppOrbit F c q := by
      intro k hkc hw_ck
      by_cases hkq : k = q
      · subst hkq
        rcases Finset.mem_union.mp hw_ck with hwS | hwO
        · exfalso
          simp only [sameOrbit, Finset.mem_insert, Finset.mem_singleton] at hwS
          rcases hwS with rfl | rfl
          · exact G.loopless.irrefl _ hw_adj.1
          · exact G.loopless.irrefl _ hw_adj.2
        · exact hwO
      · exfalso
        have hq_ck : IsQ2Pair F c k := hk15 k hkc hkq
        have hemp := isQ2Pair_cross_empty F hkc.symm hq_ck hw_ck
        have hs₀_cross : s₀ ∈ crossBlock F {c, k} ({c, k} : Finset (Fin 7))ᶜ :=
          (mem_crossBlock_iff F _ _ s₀).mpr
            ⟨c, by simp, q, Finset.mem_compl.mpr (by simp [hcq.symm, Ne.symm hkq]),
              (mem_soBlock_iff F c q s₀).mpr ⟨false, false, rfl⟩⟩
        exact Finset.notMem_empty s₀ (hemp ▸ Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hw_adj.1.symm, hs₀_cross⟩)
    obtain ⟨a, b, hab_lt, hw_ab⟩ := (mem_gamma2_iff_soBlock F w).mp hw_g2
    have hab : a ≠ b := ne_of_lt hab_lt
    by_cases hac : a = c
    · subst hac; exact hcase_c hab.symm hw_ab
    by_cases hbc : b = c
    · subst hbc; exact hcase_c hab (soBlock_comm F hab ▸ hw_ab)
    -- Remaining `30` orbits (`c ∉ {a, b}`): exact double-counting contradiction `5 ≤ 4`
    exfalso
    have hdc := gamma2_double_count_subset F ({c} : Finset (Fin 7)) hab
      (by simp [hac]) (by simp [hbc]) hw_ab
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
    let Kdisj : Finset (Fin 7) := ({c, q, a, b} : Finset (Fin 7))ᶜ
    have hKdisj_ge3 : 3 ≤ Kdisj.card := by
      have hle4 : ({c, q, a, b} : Finset (Fin 7)).card ≤ 4 := by
        calc ({c, q, a, b} : Finset (Fin 7)).card
            ≤ ({q, a, b} : Finset (Fin 7)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({a, b} : Finset (Fin 7)).card + 1 + 1 := by
              have := Finset.card_insert_le q ({a, b} : Finset (Fin 7)); omega
          _ ≤ ({b} : Finset (Fin 7)).card + 1 + 1 + 1 := by
              have := Finset.card_insert_le a ({b} : Finset (Fin 7)); omega
          _ = 4 := by simp
      have hcompl := Finset.card_compl ({c, q, a, b} : Finset (Fin 7))
      rw [Fintype.card_fin] at hcompl
      change Kdisj.card = 7 - ({c, q, a, b} : Finset (Fin 7)).card at hcompl
      omega
    have hq_not_Kdisj : q ∉ Kdisj := by simp [Kdisj]
    have hsub_compl : insert q Kdisj ⊆ ({c} : Finset (Fin 7))ᶜ := by
      intro k hk
      simp only [Finset.mem_insert, Kdisj, Finset.mem_compl, Finset.mem_singleton, not_or] at hk ⊢
      rcases hk with rfl | hk
      · exact hcq.symm
      · exact hk.1
    have hq_ge2 : 2 ≤ (G.neighborFinset w ∩ soBlock F c q).card := by
      have hpair_sub : ({s₀, s₁} : Finset V) ⊆ G.neighborFinset w ∩ soBlock F c q := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hw_adj.1.symm,
             (mem_soBlock_iff F c q s₀).mpr ⟨false, false, rfl⟩⟩
        · exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hw_adj.2.symm,
             (mem_soBlock_iff F c q s₁).mpr ⟨true, true, rfl⟩⟩
      have hle := Finset.card_le_card hpair_sub
      rw [Finset.card_pair hs₀_ne_s₁] at hle
      exact hle
    have hdisj_eq1 : ∀ k ∈ Kdisj, (G.neighborFinset w ∩ soBlock F c k).card = 1 := by
      intro k hk
      simp only [Kdisj, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      obtain ⟨hkc, hkq, hka, hkb⟩ := hk
      have hq_ck : IsQ2Pair F c k := hk15 k hkc hkq
      exact isQ2Pair_disj_soBlock_deg_one F (Ne.symm hkc) hab hq_ck hac (Ne.symm hka) hbc
        (Ne.symm hkb) hw_ab
    have hins :=
      Finset.sum_insert (f := fun k => (G.neighborFinset w ∩ soBlock F c k).card) hq_not_Kdisj
    have hle_sum :
        (G.neighborFinset w ∩ soBlock F c q).card +
          ∑ k ∈ Kdisj, (G.neighborFinset w ∩ soBlock F c k).card ≤ 4 := by
      rw [← hins, ← hsum4]
      exact Finset.sum_le_sum_of_subset hsub_compl
    rw [Finset.sum_congr rfl hdisj_eq1, Finset.sum_const, smul_eq_mul, mul_one] at hle_sum
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hq2_props.1, hO_card])

/-- Concrete `(0, 1)..(0, 5) ⟹ (0, 6)` specialization of `k15_implies_k16`. -/
theorem k15_0_implies_k16_0 (F : InvolutionFrame G t)
    (h01 : IsQ2Pair F 0 1) (h02 : IsQ2Pair F 0 2) (h03 : IsQ2Pair F 0 3)
    (h04 : IsQ2Pair F 0 4) (h05 : IsQ2Pair F 0 5) :
    IsQ2Pair F 0 6 := by
  refine k15_implies_k16 F (by decide : (0 : Fin 7) ≠ 6) fun k hk0 hk6 => ?_
  fin_cases k
  · exact absurd rfl hk0
  · exact h01
  · exact h02
  · exact h03
  · exact h04
  · exact h05
  · exact absurd rfl hk6

end K15ImpliesK16

section P2Turan19

/-! ### Section 1: Forbidden Family `ℱ_min^(19)` and `7` Canonical Survivors -/

/-- `K_{1,5}` (`01, 02, 03, 04, 05`) on `Fin 6`. -/
def graphK15 : SimpleGraph (Fin 6) :=
  fromEdgeList [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)]

instance : DecidableRel graphK15.Adj :=
  inferInstanceAs (DecidableRel (fromEdgeList [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)]).Adj)

/-- `K_{1,6}` (`01, 02, 03, 04, 05, 06`) on `Fin 7`. -/
def graphK16 : SimpleGraph (Fin 7) :=
  fromEdgeList [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6)]

instance : DecidableRel graphK16.Adj :=
  inferInstanceAs (DecidableRel (fromEdgeList [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6)]).Adj)

/-- A simple graph on `Fin 7` avoids `ℱ_min^(19)` iff it contains none of the `4` minimal
forbidden graphs `{3 K₂, P₃ ∪ K₂, P₄, K_{1,5}}` as a non-induced subgraph. -/
def AvoidsF19 (G : SimpleGraph (Fin 7)) : Prop :=
  ¬ ContainsSubgraph G graph3K2 ∧
  ¬ ContainsSubgraph G graphP3K2 ∧
  ¬ ContainsSubgraph G graphP4 ∧
  ¬ ContainsSubgraph G graphK15

/-- Identifier for the exact `7` isomorphism classes of `ℱ_min^(19)`-free `7`-vertex graphs. -/
inductive Survivor19Id : Type
  | empty
  | K2
  | P3
  | twoK2
  | K13
  | K3
  | K14
  deriving DecidableEq

/-- Canonical bijection `Survivor19Id ≃ Fin 7`. -/
def Survivor19Id.equivFin : Survivor19Id ≃ Fin 7 where
  toFun
    | .empty => 0
    | .K2 => 1
    | .P3 => 2
    | .twoK2 => 3
    | .K13 => 4
    | .K3 => 5
    | .K14 => 6
  invFun
    | ⟨0, _⟩ => .empty
    | ⟨1, _⟩ => .K2
    | ⟨2, _⟩ => .P3
    | ⟨3, _⟩ => .twoK2
    | ⟨4, _⟩ => .K13
    | ⟨5, _⟩ => .K3
    | ⟨6, _⟩ => .K14
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Survivor19Id :=
  Fintype.ofEquiv (Fin 7) Survivor19Id.equivFin.symm

/-- Canonical embedding of the `7` Wave-19 survivors into the `9` Wave-18 survivors. -/
def Survivor19Id.toSurvivor18Id : Survivor19Id → Survivor18Id
  | .empty => .empty
  | .K2 => .K2
  | .P3 => .P3
  | .twoK2 => .twoK2
  | .K13 => .K13
  | .K3 => .K3
  | .K14 => .K14

private lemma Survivor19Id.toSurvivor18Id_injective :
    Function.Injective Survivor19Id.toSurvivor18Id := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- Exact count of surviving `ℱ_min^(19)`-free `7`-vertex isomorphism classes (`7`). -/
theorem card_survivor19Id : Fintype.card Survivor19Id = 7 := by
  rw [Fintype.card_congr Survivor19Id.equivFin, Fintype.card_fin]

/-- Canonical `7`-vertex graph representative for each of the `7` surviving classes. -/
def survivor19Graph (id : Survivor19Id) : SimpleGraph (Fin 7) :=
  survivor18Graph id.toSurvivor18Id

instance (id : Survivor19Id) : DecidableRel (survivor19Graph id).Adj :=
  inferInstanceAs (DecidableRel (survivor18Graph id.toSurvivor18Id).Adj)

/-- Exact edge count of each of the `7` canonical surviving graphs. -/
theorem survivor19Graph_edge_card (id : Survivor19Id) :
    (survivor19Graph id).edgeFinset.card =
      match id with
      | .empty => 0
      | .K2 => 1
      | .P3 => 2
      | .twoK2 => 2
      | .K13 => 3
      | .K3 => 3
      | .K14 => 4 := by
  cases id <;> exact survivor18Graph_edge_card _

/-- Exact edge-count histogram `0:1, 1:1, 2:2, 3:2, 4:1` (and `0` survivors at `5` or `6` edges)
across all `7` survivors of `ℱ_min^(19)`. -/
theorem survivor19_edge_histogram :
    (Finset.univ.filter fun id : Survivor19Id => (survivor19Graph id).edgeFinset.card = 0).card = 1 ∧
    (Finset.univ.filter fun id : Survivor19Id => (survivor19Graph id).edgeFinset.card = 1).card = 1 ∧
    (Finset.univ.filter fun id : Survivor19Id => (survivor19Graph id).edgeFinset.card = 2).card = 2 ∧
    (Finset.univ.filter fun id : Survivor19Id => (survivor19Graph id).edgeFinset.card = 3).card = 2 ∧
    (Finset.univ.filter fun id : Survivor19Id => (survivor19Graph id).edgeFinset.card = 4).card = 1 ∧
    (Finset.univ.filter fun id : Survivor19Id => (survivor19Graph id).edgeFinset.card = 5).card = 0 ∧
    (Finset.univ.filter fun id : Survivor19Id => (survivor19Graph id).edgeFinset.card = 6).card = 0 := by
  have hcnt : ∀ m : ℕ,
      (Finset.univ.filter fun id : Survivor19Id => (survivor19Graph id).edgeFinset.card = m).card =
        (Finset.univ.filter fun i : Fin 7 =>
          (match Survivor19Id.equivFin.symm i with
          | .empty => 0
          | .K2 => 1
          | .P3 => 2
          | .twoK2 => 2
          | .K13 => 3
          | .K3 => 3
          | .K14 => 4) = m).card := by
    intro m
    refine Finset.card_bij (fun id _ => Survivor19Id.equivFin id) ?_
      (fun _ _ _ _ h => Survivor19Id.equivFin.injective h) ?_
    · intro id hid
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.symm_apply_apply, ← survivor19Graph_edge_card id]
      exact (Finset.mem_filter.mp hid).2
    · intro i hi
      refine ⟨Survivor19Id.equivFin.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Equiv.apply_symm_apply _ _⟩
      rw [survivor19Graph_edge_card]
      exact (Finset.mem_filter.mp hi).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hcnt] <;> decide

/-- All `7` canonical surviving `7`-vertex graphs are pairwise non-isomorphic. -/
theorem survivor19Graph_pairwise_noniso :
    ∀ a b : Survivor19Id, Nonempty (survivor19Graph a ≃g survivor19Graph b) → a = b := fun _ _ h =>
  Survivor19Id.toSurvivor18Id_injective (survivor18Graph_pairwise_noniso _ _ h)

/-! ### Section 2: Exact `7`-Survivor Classification & Extremal Bounds (`ex(7) = 4`, `Δ ≤ 4`) -/

private lemma containsSubgraph_of_iso19 {α β γ : Type*} {G₁ : SimpleGraph β} {G₂ : SimpleGraph γ}
    {H : SimpleGraph α} (e : G₁ ≃g G₂) (h : ContainsSubgraph G₁ H) :
    ContainsSubgraph G₂ H := by
  obtain ⟨f, hfi, hfa⟩ := h
  exact ⟨e ∘ f, e.injective.comp hfi, fun u v huv => e.map_rel_iff.mpr (hfa u v huv)⟩

private lemma avoidsF19_of_iso {G₁ G₂ : SimpleGraph (Fin 7)} (e : G₁ ≃g G₂)
    (h : AvoidsF19 G₁) : AvoidsF19 G₂ :=
  ⟨fun hc => h.1 (containsSubgraph_of_iso19 e.symm hc),
   fun hc => h.2.1 (containsSubgraph_of_iso19 e.symm hc),
   fun hc => h.2.2.1 (containsSubgraph_of_iso19 e.symm hc),
   fun hc => h.2.2.2 (containsSubgraph_of_iso19 e.symm hc)⟩

private lemma edgeFinset_card_le_of_sub19 {α β : Type*} [Fintype α] [Fintype β]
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

private lemma edgeFinset_card_eq_of_iso19 {α β : Type*} [Fintype α] [Fintype β]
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

private lemma degree_eq_of_iso19 {α β : Type*} [Fintype α] [Fintype β]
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

private lemma graphK15_edge_card : graphK15.edgeFinset.card = 5 := by
  have hh := graphK15.sum_degrees_eq_twice_card_edges
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hh
  change graphK15.degree 0 + (graphK15.degree 1 + (graphK15.degree 2 +
    (graphK15.degree 3 + (graphK15.degree 4 + graphK15.degree 5)))) = _ at hh
  have hs : graphK15.degree 0 + graphK15.degree 1 + graphK15.degree 2 +
      graphK15.degree 3 + graphK15.degree 4 + graphK15.degree 5 = 10 := by decide
  omega

/-- Every one of the `7` canonical surviving graphs avoids all `4` forbidden graphs in `ℱ_min^(19)`. -/
theorem survivor19Graph_avoidsF19 (id : Survivor19Id) : AvoidsF19 (survivor19Graph id) := by
  have h18 := survivor18Graph_avoidsF18 id.toSurvivor18Id
  refine ⟨h18.1, h18.2.1, h18.2.2, fun hc => ?_⟩
  have hle := edgeFinset_card_le_of_sub19 hc
  have h5 := graphK15_edge_card
  have h4 : (survivor19Graph id).edgeFinset.card ≤ 4 := by
    rw [survivor19Graph_edge_card id]
    cases id <;> decide
  omega

/-- **Forward `7`-Graph Classification:**
Every `ℱ_min^(19)`-free `7`-vertex graph is isomorphic to one of the `7` canonical surviving
graphs `{∅, K₂, P₃, 2 K₂, K_{1,3}, K₃, K_{1,4}}`. -/
theorem p2_turan19_classification {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF19 G) :
    ∃ id : Survivor19Id, Nonempty (G ≃g survivor19Graph id) := by
  obtain ⟨id, ⟨e⟩⟩ := p2_turan18_classification ⟨hG.1, hG.2.1, hG.2.2.1⟩
  cases id with
  | empty => exact ⟨.empty, ⟨e⟩⟩
  | K2 => exact ⟨.K2, ⟨e⟩⟩
  | P3 => exact ⟨.P3, ⟨e⟩⟩
  | twoK2 => exact ⟨.twoK2, ⟨e⟩⟩
  | K13 => exact ⟨.K13, ⟨e⟩⟩
  | K3 => exact ⟨.K3, ⟨e⟩⟩
  | K14 => exact ⟨.K14, ⟨e⟩⟩
  | K15 =>
    exfalso
    have hsub : ContainsSubgraph (survivor18Graph .K15) graphK15 :=
      ⟨fun i : Fin 6 => ⟨i.val, by omega⟩,
        fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h), by decide⟩
    exact hG.2.2.2 (containsSubgraph_of_iso19 e.symm hsub)
  | K16 =>
    exfalso
    have hsub : ContainsSubgraph (survivor18Graph .K16) graphK15 :=
      ⟨fun i : Fin 6 => ⟨i.val, by omega⟩,
        fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h), by decide⟩
    exact hG.2.2.2 (containsSubgraph_of_iso19 e.symm hsub)

/-- **Exact Characterization of `ℱ_min^(19)`-Free `7`-Vertex Graphs:**
`G` avoids `ℱ_min^(19) = {3 K₂, P₃ ∪ K₂, P₄, K_{1,5}}` if and only if `G` is isomorphic to
one of the exact `7` canonical survivors. -/
theorem avoidsF19_iff_exists_survivor19 {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj] :
    AvoidsF19 G ↔ ∃ id : Survivor19Id, Nonempty (G ≃g survivor19Graph id) := by
  constructor
  · exact p2_turan19_classification
  · rintro ⟨id, ⟨e⟩⟩
    exact avoidsF19_of_iso e.symm (survivor19Graph_avoidsF19 id)

/-- **Complete Structural Classification (`G_{L₂(3)} ∈ {K_{1,0..4}, K₃, 2 K₂}`):**
Every `ℱ_min^(19)`-free `7`-vertex graph is either a star with at most `4` edges (`K_{1,k}`,
`0 ≤ k ≤ 4`), isomorphic to `K₃`, or isomorphic to `2 K₂`. -/
theorem p2_turan19_star_or_k3_or_2k2 {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF19 G) :
    (IsStar G ∧ G.edgeFinset.card ≤ 4) ∨
    Nonempty (G ≃g survivor19Graph .K3) ∨
    Nonempty (G ≃g survivor19Graph .twoK2) := by
  have he4 : G.edgeFinset.card ≤ 4 := by
    obtain ⟨id, ⟨e⟩⟩ := p2_turan19_classification hG
    rw [edgeFinset_card_eq_of_iso19 e, survivor19Graph_edge_card id]
    cases id <;> decide
  rcases p2_turan18_star_or_k3_or_2k2 ⟨hG.1, hG.2.1, hG.2.2.1⟩ with hstar | hK3 | h2K2
  · exact Or.inl ⟨hstar, he4⟩
  · exact Or.inr (Or.inl hK3)
  · exact Or.inr (Or.inr h2K2)

/-- **Turán Bound (`ex(7; ℱ_min^(19)) = 4`):**
Every `ℱ_min^(19)`-free `7`-vertex graph has at most `4` edges, and `K_{1,4}` achieves `4`. -/
theorem p2_turan19_edge_le_four {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF19 G) :
    G.edgeFinset.card ≤ 4 ∧
      (AvoidsF19 (survivor19Graph .K14) ∧ (survivor19Graph .K14).edgeFinset.card = 4) := by
  obtain ⟨id, ⟨e⟩⟩ := p2_turan19_classification hG
  refine ⟨?_, survivor19Graph_avoidsF19 .K14, survivor19Graph_edge_card .K14⟩
  rw [edgeFinset_card_eq_of_iso19 e, survivor19Graph_edge_card id]
  cases id <;> decide

/-- **Maximum Degree Bound (`Δ(G_{L₂(3)}) ≤ 4`):**
Every `ℱ_min^(19)`-free `7`-vertex graph has maximum degree at most `4`. -/
theorem p2_turan19_maxDeg_le_four {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF19 G) :
    ∀ v : Fin 7, G.degree v ≤ 4 := by
  obtain ⟨id, ⟨e⟩⟩ := p2_turan19_classification hG
  intro v
  rw [degree_eq_of_iso19 e v]
  generalize e v = u
  cases id <;> revert u <;> decide

/-- **Unique Extremal `4`-Edge Survivor (`K_{1,4}`):**
An `ℱ_min^(19)`-free `7`-vertex graph has `4` edges if and only if it is isomorphic to `K_{1,4}`. -/
theorem p2_turan19_unique_max_edge_k14 {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF19 G) :
    G.edgeFinset.card = 4 ↔ Nonempty (G ≃g survivor19Graph .K14) := by
  constructor
  · intro hc
    obtain ⟨id, ⟨e⟩⟩ := p2_turan19_classification hG
    have hid : (survivor19Graph id).edgeFinset.card = 4 := by
      rw [← edgeFinset_card_eq_of_iso19 e, hc]
    rw [survivor19Graph_edge_card id] at hid
    cases id with
    | K14 => exact ⟨e⟩
    | empty | K2 | P3 | twoK2 | K13 | K3 => simp at hid
  · rintro ⟨e⟩
    rw [edgeFinset_card_eq_of_iso19 e, survivor19Graph_edge_card .K14]

/-! ### Section 3: Minimality (Pairwise Incomparability) of `ℱ_min^(19)` -/

/-- **Minimality of `ℱ_min^(19)`:** the `4` forbidden graphs `{3 K₂, P₃ ∪ K₂, P₄, K_{1,5}}`
are pairwise incomparable under non-induced subgraph containment (all `12` ordered pairs). -/
theorem f19_pairwise_incomparable :
    ¬ ContainsSubgraph graph3K2 graphP3K2 ∧
    ¬ ContainsSubgraph graph3K2 graphP4 ∧
    ¬ ContainsSubgraph graph3K2 graphK15 ∧
    ¬ ContainsSubgraph graphP3K2 graph3K2 ∧
    ¬ ContainsSubgraph graphP3K2 graphP4 ∧
    ¬ ContainsSubgraph graphP3K2 graphK15 ∧
    ¬ ContainsSubgraph graphP4 graph3K2 ∧
    ¬ ContainsSubgraph graphP4 graphP3K2 ∧
    ¬ ContainsSubgraph graphP4 graphK15 ∧
    ¬ ContainsSubgraph graphK15 graph3K2 ∧
    ¬ ContainsSubgraph graphK15 graphP3K2 ∧
    ¬ ContainsSubgraph graphK15 graphP4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f18_pairwise_incomparable
  have hK15_star : ∀ u v : Fin 6, graphK15.Adj u v → u = 0 ∨ v = 0 := by decide
  have hno2K2 : ∀ a b x y : Fin 6, a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      ¬ (graphK15.Adj a b ∧ graphK15.Adj x y) := by
    intro a b x y hax hay hbx hby ⟨hab, hxy⟩
    rcases hK15_star a b hab with rfl | rfl <;> rcases hK15_star x y hxy with h | h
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
  have hK15_e := graphK15_edge_card
  refine ⟨h1, h2, fun hc => ?_, h3, h4, fun hc => ?_, h5, h6, fun hc => ?_, ?_, ?_, ?_⟩
  · have := edgeFinset_card_le_of_sub19 hc; omega
  · have := edgeFinset_card_le_of_sub19 hc; omega
  · have := edgeFinset_card_le_of_sub19 hc; omega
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

/-! ### Section 4: Direct Bridge Between `K_{1,5}`-Avoidance and `K_{1,6}`-Avoidance on `G_{L₂(3)}` -/

section L23PairGraphBridge

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- **Exact `K_{1,5} ⟺ K_{1,6}` Equivalence on `G_{L₂(3)}`:**
For any Conway-99 `p = 2` involution frame `F`, its coordinate-`L₂(3)` graph `l23PairGraph F`
contains `K_{1,5}` as a subgraph if and only if it contains `K_{1,6}` as a subgraph. -/
theorem l23PairGraph_contains_k15_iff_contains_k16 (F : InvolutionFrame G t) :
    ContainsSubgraph (l23PairGraph F) graphK15 ↔ ContainsSubgraph (l23PairGraph F) graphK16 := by
  constructor
  · rintro ⟨f, hfi, hfa⟩
    have hcard_img : (Finset.univ.image f).card = 6 := by
      rw [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_fin]
    have hcard_sdiff : (Finset.univ \ Finset.univ.image f).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image f))
      rw [Finset.card_univ, Fintype.card_fin, hcard_img] at h
      omega
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
    have hq_not_img : q ∉ Finset.univ.image f := by
      have hm : q ∈ Finset.univ \ Finset.univ.image f := by rw [hq_eq]; simp
      exact (Finset.mem_sdiff.mp hm).2
    have hq_ne_f : ∀ i : Fin 6, f i ≠ q := fun i h =>
      hq_not_img (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
    have hcq : f 0 ≠ q := hq_ne_f 0
    have hq_c_q : IsQ2Pair F (f 0) q := by
      refine k15_implies_k16 F hcq fun k hkc hkq => ?_
      have hk_img : k ∈ Finset.univ.image f := by
        by_contra hnot
        have hm : k ∈ Finset.univ \ Finset.univ.image f :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        rw [hq_eq, Finset.mem_singleton] at hm
        exact hkq hm
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk_img
      have hi0 : i ≠ 0 := fun h => hkc (congrArg f h)
      have h0i : graphK15.Adj 0 i := by
        fin_cases i
        · exact absurd rfl hi0
        all_goals decide
      exact (hfa 0 i h0i).2
    let f' : Fin 7 → Fin 7 := fun i =>
      if h : i.val < 6 then f ⟨i.val, h⟩ else q
    have hf'_inj : Function.Injective f' := by
      intro i j hij
      by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6
      · simp only [f', hi, hj, ↓reduceDIte] at hij
        have heq := hfi hij
        exact Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) heq)
      · simp only [f', hi, hj, ↓reduceDIte] at hij
        exact absurd hij (hq_ne_f _)
      · simp only [f', hi, hj, ↓reduceDIte] at hij
        exact absurd hij.symm (hq_ne_f _)
      · exact Fin.ext (by omega)
    refine ⟨f', hf'_inj, fun u v huv => ?_⟩
    have hK16_cases : (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := by
      revert u v huv; decide
    have hspoke : ∀ w : Fin 7, w ≠ 0 → (l23PairGraph F).Adj (f' 0) (f' w) := by
      intro w hw0
      change (l23PairGraph F).Adj (f 0) (f' w)
      by_cases hw6 : w.val < 6
      · simp only [f', hw6, ↓reduceDIte]
        have hw_ne0 : (⟨w.val, hw6⟩ : Fin 6) ≠ 0 := fun h =>
          hw0 (Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h))
        have hadj : graphK15.Adj 0 ⟨w.val, hw6⟩ := by
          generalize hidx : (⟨w.val, hw6⟩ : Fin 6) = x at hw_ne0 ⊢
          fin_cases x
          · exact absurd rfl hw_ne0
          all_goals decide
        exact hfa 0 ⟨w.val, hw6⟩ hadj
      · simp only [f', hw6, ↓reduceDIte]
        exact ⟨hcq, hq_c_q⟩
    rcases hK16_cases with ⟨rfl, hv0⟩ | ⟨rfl, hu0⟩
    · exact hspoke v hv0
    · exact (hspoke u hu0).symm
  · rintro ⟨f, hfi, hfa⟩
    let emb : Fin 6 → Fin 7 := fun i => ⟨i.val, by omega⟩
    have hemb_inj : Function.Injective emb := fun _ _ h =>
      Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h)
    have hemb_adj : ∀ u v : Fin 6, graphK15.Adj u v → graphK16.Adj (emb u) (emb v) := by decide
    exact ⟨f ∘ emb, hfi.comp hemb_inj, fun u v huv => hfa _ _ (hemb_adj u v huv)⟩

/-- **Contrapositive `K_{1,6}`-Avoidance ⟹ `K_{1,5}`-Avoidance on `G_{L₂(3)}`:**
Refuting `K_{1,6}` in a Conway-99 `p = 2` involution frame automatically refutes `K_{1,5}` and
hence drops `G_{L₂(3)}` from `ℱ_min^(18)` (`9` survivors) to `ℱ_min^(19)` (`7` survivors,
`ex(7) = 4`, `Δ ≤ 4`). -/
theorem l23PairGraph_avoids_k15_of_avoids_k16 (F : InvolutionFrame G t)
    (hno16 : ¬ ContainsSubgraph (l23PairGraph F) graphK16) :
    ¬ ContainsSubgraph (l23PairGraph F) graphK15 := fun h15 =>
  hno16 ((l23PairGraph_contains_k15_iff_contains_k16 F).mp h15)

/-- **Combined Wave-19 Reduction on `G_{L₂(3)}`:**
If `l23PairGraph F` avoids `ℱ_min^(18)` and avoids `K_{1,6}`, then it avoids `ℱ_min^(19)`
(and hence is isomorphic to one of the `7` survivors `{∅, K₂, P₃, 2 K₂, K_{1,3}, K₃, K_{1,4}}`
with `|E| ≤ 4` and `Δ ≤ 4`). -/
theorem l23PairGraph_avoidsF19_of_avoidsF18_and_k16 (F : InvolutionFrame G t)
    (h18 : AvoidsF18 (l23PairGraph F))
    (hno16 : ¬ ContainsSubgraph (l23PairGraph F) graphK16) :
    AvoidsF19 (l23PairGraph F) :=
  ⟨h18.1, h18.2.1, h18.2.2, l23PairGraph_avoids_k15_of_avoids_k16 F hno16⟩

end L23PairGraphBridge

end P2Turan19

end Graphs.Conway99
