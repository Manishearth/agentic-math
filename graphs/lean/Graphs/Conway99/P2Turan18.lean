import Graphs.Conway99.L23Disjoint
import Graphs.Conway99.P2Turan17
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
# Exact `7`-Vertex Turán Classification for Conway-99 `p = 2` (`ℱ_min^(18)`) and `CnDisj`

Let `G` be a simple graph on `Fin 7` (representing the coordinate-`L₂(3)` pair graph
`G_{L₂(3)} ⊆ K₇` of an involution `t ∈ Aut(G₉₉)`). Building on `Graphs.Conway99.P2Turan17`
and `Graphs.Conway99.L23Disjoint`, this module formalizes the Wave-18 exact `7`-vertex Turán
classification for the `3`-graph minimal forbidden family:

`ℱ_min^(18) = {3 K₂, P₃ ∪ K₂, P₄}`

together with the elementary `λ = 1` disjoint-edge common-neighbor lemma (`CnDisj`) in `V_rem`.

All results are proved strictly structurally (zero `2^21` brute-force enumeration, zero `sorry`,
zero `native_decide`, standard axioms only):

1. **Subsumption (`avoidsF18_imp_avoidsF17`):** `P₄`-free implies `C₄`-free and `paw`-free;
   `P₃ ∪ K₂`-free implies `K₃ ∪ K₂`-free, `K_{1,3} ∪ K₂`-free, `2 P₃`-free, `P₅`-free, and
   `(K_{1,3} + p)`-free, so `AvoidsF18 G → AvoidsF17 G`.
2. **Exact `9`-survivor classification** (`card_survivor18Id`, `survivor18Graph_edge_card`,
   `survivor18_edge_histogram`, `survivor18Graph_pairwise_noniso`, `survivor18Graph_avoidsF18`,
   `p2_turan18_classification`, `avoidsF18_iff_exists_survivor18`):
   `G` avoids `ℱ_min^(18)` iff `G` is isomorphic to one of the exact `9` pairwise non-isomorphic
   surviving graphs `{∅, K₂, P₃, 2 K₂, K_{1,3}, K₃, K_{1,4}, K_{1,5}, K_{1,6}}`, with exact
   edge-count histogram `0:1, 1:1, 2:2, 3:2, 4:1, 5:1, 6:1`.
3. **Structural corollaries** (`p2_turan18_star_or_k3_or_2k2`,
   `p2_turan18_disconnected_edge_le_two`, `p2_turan18_connected_is_star_or_triangle`):
   every `AvoidsF18` graph is a star `K_{1,k}` (`0 ≤ k ≤ 6`), `K₃`, or `2 K₂`; every
   edge-disconnected survivor is isomorphic to `2 K₂` (`max |E|(disconnected) = 2`, hence
   `|E| ≥ 3 ⇒ IsEdgeConnected G`); and every edge-connected survivor is a star or `K₃`.
4. **Minimality of `ℱ_min^(18)`** (`f18_pairwise_incomparable`): the `3` three-edge forbidden
   graphs `{3 K₂, P₃ ∪ K₂, P₄}` are pairwise incomparable under non-induced subgraph containment.
5. **Disjoint-edge `λ = 1` common-neighbor lemma (`CnDisj`, `disj_l23_cnDisj_mem_vRem`):**
   for disjoint `t`-stabilized `L₂(3)` subgraphs `H_{ij}, H_{kl}` (`{i, j} ∩ {k, l} = ∅`) and
   adjacent `x ∈ SO_{ij}, y ∈ SO_{kl}`, their unique `λ = 1` common neighbor `w` lies in the
   exact `12`-vertex block `V_rem`.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section P2Turan18

/-! ### Section 1: Forbidden Family `ℱ_min^(18)` and `9` Canonical Survivors -/

/-- `P₃ ∪ K₂` (`01, 02, 34`) on `Fin 5`. -/
def graphP3K2 : SimpleGraph (Fin 5) :=
  fromEdgeList [(0, 1), (0, 2), (3, 4)]

instance : DecidableRel graphP3K2.Adj :=
  inferInstanceAs (DecidableRel (fromEdgeList [(0, 1), (0, 2), (3, 4)]).Adj)

/-- `P₄` (`01, 12, 23`) on `Fin 4`. -/
def graphP4 : SimpleGraph (Fin 4) :=
  fromEdgeList [(0, 1), (1, 2), (2, 3)]

instance : DecidableRel graphP4.Adj :=
  inferInstanceAs (DecidableRel (fromEdgeList [(0, 1), (1, 2), (2, 3)]).Adj)

/-- A simple graph on `Fin 7` avoids `ℱ_min^(18)` iff it contains none of the `3` minimal
three-edge forbidden graphs `{3 K₂, P₃ ∪ K₂, P₄}` as a non-induced subgraph. -/
def AvoidsF18 (G : SimpleGraph (Fin 7)) : Prop :=
  ¬ ContainsSubgraph G graph3K2 ∧
  ¬ ContainsSubgraph G graphP3K2 ∧
  ¬ ContainsSubgraph G graphP4

/-- A graph on `Fin 7` is edge-connected (has at most one nontrivial connected component, i.e.,
its induced subgraph on non-isolated vertices is connected) iff every two edges lie in the same
connected component. Negating `IsEdgeConnected G` means `G` is disconnected with at least two
edge-bearing components (e.g., `2 K₂`). -/
def IsEdgeConnected (G : SimpleGraph (Fin 7)) : Prop :=
  ∀ u v x y : Fin 7, G.Adj u v → G.Adj x y → G.Reachable u x

/-- Identifier for the exact `9` isomorphism classes of `ℱ_min^(18)`-free `7`-vertex graphs. -/
inductive Survivor18Id : Type
  | empty
  | K2
  | P3
  | twoK2
  | K13
  | K3
  | K14
  | K15
  | K16
  deriving DecidableEq

/-- Canonical bijection `Survivor18Id ≃ Fin 9`. -/
def Survivor18Id.equivFin : Survivor18Id ≃ Fin 9 where
  toFun
    | .empty => 0
    | .K2 => 1
    | .P3 => 2
    | .twoK2 => 3
    | .K13 => 4
    | .K3 => 5
    | .K14 => 6
    | .K15 => 7
    | .K16 => 8
  invFun
    | ⟨0, _⟩ => .empty
    | ⟨1, _⟩ => .K2
    | ⟨2, _⟩ => .P3
    | ⟨3, _⟩ => .twoK2
    | ⟨4, _⟩ => .K13
    | ⟨5, _⟩ => .K3
    | ⟨6, _⟩ => .K14
    | ⟨7, _⟩ => .K15
    | ⟨8, _⟩ => .K16
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Survivor18Id :=
  Fintype.ofEquiv (Fin 9) Survivor18Id.equivFin.symm

/-- Canonical embedding of the `9` Wave-18 survivors into the `11` Wave-17 survivors. -/
def Survivor18Id.toSurvivorId : Survivor18Id → SurvivorId
  | .empty => .empty
  | .K2 => .K2
  | .P3 => .P3
  | .twoK2 => .twoK2
  | .K13 => .K13
  | .K3 => .K3
  | .K14 => .K14
  | .K15 => .K15
  | .K16 => .K16

private lemma Survivor18Id.toSurvivorId_injective :
    Function.Injective Survivor18Id.toSurvivorId := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- Exact count of surviving `ℱ_min^(18)`-free `7`-vertex isomorphism classes (`9`). -/
theorem card_survivor18Id : Fintype.card Survivor18Id = 9 := by
  rw [Fintype.card_congr Survivor18Id.equivFin, Fintype.card_fin]

/-- Canonical `7`-vertex graph representative for each of the `9` surviving classes. -/
def survivor18Graph (id : Survivor18Id) : SimpleGraph (Fin 7) :=
  survivorGraph id.toSurvivorId

instance (id : Survivor18Id) : DecidableRel (survivor18Graph id).Adj :=
  inferInstanceAs (DecidableRel (survivorGraph id.toSurvivorId).Adj)

/-- Exact edge count of each of the `9` canonical surviving graphs. -/
theorem survivor18Graph_edge_card (id : Survivor18Id) :
    (survivor18Graph id).edgeFinset.card =
      match id with
      | .empty => 0
      | .K2 => 1
      | .P3 => 2
      | .twoK2 => 2
      | .K13 => 3
      | .K3 => 3
      | .K14 => 4
      | .K15 => 5
      | .K16 => 6 := by
  cases id <;> exact survivorGraph_edge_card _

/-- Exact edge-count histogram `0:1, 1:1, 2:2, 3:2, 4:1, 5:1, 6:1` across all `9` survivors. -/
theorem survivor18_edge_histogram :
    (Finset.univ.filter fun id : Survivor18Id => (survivor18Graph id).edgeFinset.card = 0).card = 1 ∧
    (Finset.univ.filter fun id : Survivor18Id => (survivor18Graph id).edgeFinset.card = 1).card = 1 ∧
    (Finset.univ.filter fun id : Survivor18Id => (survivor18Graph id).edgeFinset.card = 2).card = 2 ∧
    (Finset.univ.filter fun id : Survivor18Id => (survivor18Graph id).edgeFinset.card = 3).card = 2 ∧
    (Finset.univ.filter fun id : Survivor18Id => (survivor18Graph id).edgeFinset.card = 4).card = 1 ∧
    (Finset.univ.filter fun id : Survivor18Id => (survivor18Graph id).edgeFinset.card = 5).card = 1 ∧
    (Finset.univ.filter fun id : Survivor18Id => (survivor18Graph id).edgeFinset.card = 6).card = 1 := by
  have hcnt : ∀ m : ℕ,
      (Finset.univ.filter fun id : Survivor18Id => (survivor18Graph id).edgeFinset.card = m).card =
        (Finset.univ.filter fun i : Fin 9 =>
          (match Survivor18Id.equivFin.symm i with
          | .empty => 0
          | .K2 => 1
          | .P3 => 2
          | .twoK2 => 2
          | .K13 => 3
          | .K3 => 3
          | .K14 => 4
          | .K15 => 5
          | .K16 => 6) = m).card := by
    intro m
    refine Finset.card_bij (fun id _ => Survivor18Id.equivFin id) ?_
      (fun _ _ _ _ h => Survivor18Id.equivFin.injective h) ?_
    · intro id hid
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.symm_apply_apply, ← survivor18Graph_edge_card id]
      exact (Finset.mem_filter.mp hid).2
    · intro i hi
      refine ⟨Survivor18Id.equivFin.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Equiv.apply_symm_apply _ _⟩
      rw [survivor18Graph_edge_card]
      exact (Finset.mem_filter.mp hi).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hcnt] <;> decide

/-- All `9` canonical surviving `7`-vertex graphs are pairwise non-isomorphic. -/
theorem survivor18Graph_pairwise_noniso :
    ∀ a b : Survivor18Id, Nonempty (survivor18Graph a ≃g survivor18Graph b) → a = b := fun _ _ h =>
  Survivor18Id.toSurvivorId_injective (survivorGraph_pairwise_noniso _ _ h)

/-! ### Section 2: Subsumption `ℱ_min^(18) ⇒ ℱ_min^(17)` -/

private lemma containsSubgraph_trans {α β γ : Type*}
    {G : SimpleGraph γ} {H₂ : SimpleGraph β} {H₁ : SimpleGraph α}
    (h1 : ContainsSubgraph G H₂) (h2 : ContainsSubgraph H₂ H₁) :
    ContainsSubgraph G H₁ := by
  obtain ⟨f, hfi, hfa⟩ := h1
  obtain ⟨g, hgi, hga⟩ := h2
  exact ⟨f ∘ g, hfi.comp hgi, fun u v huv => hfa (g u) (g v) (hga u v huv)⟩

private lemma containsSubgraph_of_iso18 {α β γ : Type*} {G₁ : SimpleGraph β} {G₂ : SimpleGraph γ}
    {H : SimpleGraph α} (e : G₁ ≃g G₂) (h : ContainsSubgraph G₁ H) :
    ContainsSubgraph G₂ H := by
  obtain ⟨f, hfi, hfa⟩ := h
  exact ⟨e ∘ f, e.injective.comp hfi, fun u v huv => e.map_rel_iff.mpr (hfa u v huv)⟩

private lemma avoidsF18_of_iso {G₁ G₂ : SimpleGraph (Fin 7)} (e : G₁ ≃g G₂)
    (h : AvoidsF18 G₁) : AvoidsF18 G₂ :=
  ⟨fun hc => h.1 (containsSubgraph_of_iso18 e.symm hc),
   fun hc => h.2.1 (containsSubgraph_of_iso18 e.symm hc),
   fun hc => h.2.2 (containsSubgraph_of_iso18 e.symm hc)⟩

/-- **Subsumption (`ℱ_min^(18)` strictly implies `ℱ_min^(17)`):**
- `P₄ ⊆ C₄` and `P₄ ⊆ paw`,
- `P₃ ∪ K₂ ⊆ K₃ ∪ K₂, K_{1,3} ∪ K₂, 2 P₃, P₅, K_{1,3} + p`.
Hence every `ℱ_min^(18)`-free `7`-vertex graph is `ℱ_min^(17)`-free. -/
theorem avoidsF18_imp_avoidsF17 {G : SimpleGraph (Fin 7)} (hG : AvoidsF18 G) :
    AvoidsF17 G := by
  rcases hG with ⟨h3K2, hP3K2, hP4⟩
  have hP4_paw : ContainsSubgraph graphPaw graphP4 :=
    ⟨![3, 0, 1, 2], by decide, by decide⟩
  have hP4_C4 : ContainsSubgraph graphC4 graphP4 :=
    ⟨id, Function.injective_id, by decide⟩
  have hP3K2_K3K2 : ContainsSubgraph graphK3K2 graphP3K2 :=
    ⟨id, Function.injective_id, by decide⟩
  have hP3K2_K13K2 : ContainsSubgraph graphK13K2 graphP3K2 :=
    ⟨![0, 1, 2, 4, 5], by decide, by decide⟩
  have hP3K2_2P3 : ContainsSubgraph graph2P3 graphP3K2 :=
    ⟨![0, 1, 2, 3, 4], by decide, by decide⟩
  have hP3K2_P5 : ContainsSubgraph graphP5 graphP3K2 :=
    ⟨![1, 0, 2, 3, 4], by decide, by decide⟩
  have hP3K2_Fork : ContainsSubgraph graphFork graphP3K2 :=
    ⟨![0, 2, 3, 1, 4], by decide, by decide⟩
  exact ⟨h3K2,
    fun hc => hP4 (containsSubgraph_trans hc hP4_paw),
    fun hc => hP4 (containsSubgraph_trans hc hP4_C4),
    fun hc => hP3K2 (containsSubgraph_trans hc hP3K2_K3K2),
    fun hc => hP3K2 (containsSubgraph_trans hc hP3K2_K13K2),
    fun hc => hP3K2 (containsSubgraph_trans hc hP3K2_2P3),
    fun hc => hP3K2 (containsSubgraph_trans hc hP3K2_P5),
    fun hc => hP3K2 (containsSubgraph_trans hc hP3K2_Fork)⟩

/-! ### Section 3: Exact `9`-Survivor Classification and Structural Corollaries -/

private lemma edgeFinset_card_le_of_sub18 {α β : Type*} [Fintype α] [Fintype β]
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

private lemma edgeFinset_card_eq_of_iso18 {α β : Type*} [Fintype α] [Fintype β]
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

private lemma graphP3K2_edge_card : graphP3K2.edgeFinset.card = 3 := by
  have hh := graphP3K2.sum_degrees_eq_twice_card_edges
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hh
  change graphP3K2.degree 0 + (graphP3K2.degree 1 + (graphP3K2.degree 2 +
    (graphP3K2.degree 3 + graphP3K2.degree 4))) = _ at hh
  have hs : graphP3K2.degree 0 + graphP3K2.degree 1 + graphP3K2.degree 2 +
      graphP3K2.degree 3 + graphP3K2.degree 4 = 6 := by decide
  omega

private lemma graphP4_edge_card : graphP4.edgeFinset.card = 3 := by
  have hh := graphP4.sum_degrees_eq_twice_card_edges
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hh
  change graphP4.degree 0 + (graphP4.degree 1 + (graphP4.degree 2 + graphP4.degree 3)) = _ at hh
  have hs : graphP4.degree 0 + graphP4.degree 1 + graphP4.degree 2 + graphP4.degree 3 = 6 := by
    decide
  omega

private lemma avoidsF18_of_isStar {G : SimpleGraph (Fin 7)} (hstar : IsStar G) :
    AvoidsF18 G := by
  obtain ⟨c, hc⟩ := hstar
  have hno2K2 : ∀ a b x y : Fin 7, a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      ¬ (G.Adj a b ∧ G.Adj x y) := by
    intro a b x y hax hay hbx hby ⟨hab, hxy⟩
    rcases hc a b hab with rfl | rfl <;> rcases hc x y hxy with h | h
    · exact hax h.symm
    · exact hay h.symm
    · exact hbx h.symm
    · exact hby h.symm
  refine ⟨?_, ?_, ?_⟩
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

private lemma isStar_fromEdgeList0 (L : List (Fin 7 × Fin 7))
    (hL : ∀ p ∈ L, p.1 = 0 ∨ p.2 = 0) : IsStar (fromEdgeList L) := by
  refine ⟨0, fun u v huv => ?_⟩
  rcases huv with ⟨_, h | h⟩
  · exact hL (u, v) h
  · exact (hL (v, u) h).symm

/-- Every one of the `9` canonical surviving graphs avoids all `3` forbidden graphs in `ℱ_min^(18)`. -/
theorem survivor18Graph_avoidsF18 (id : Survivor18Id) : AvoidsF18 (survivor18Graph id) := by
  cases id
  · exact avoidsF18_of_isStar (isStar_fromEdgeList0 _ (by decide))
  · exact avoidsF18_of_isStar (isStar_fromEdgeList0 _ (by decide))
  · exact avoidsF18_of_isStar (isStar_fromEdgeList0 _ (by decide))
  · -- `2 K₂`: has only `2` edges, whereas `P₃ ∪ K₂` and `P₄` each have `3` edges
    have he2 : (survivor18Graph .twoK2).edgeFinset.card = 2 := survivor18Graph_edge_card .twoK2
    refine ⟨(survivorGraph_avoidsF17 .twoK2).1, fun hc => ?_, fun hc => ?_⟩
    · have := edgeFinset_card_le_of_sub18 hc; have := graphP3K2_edge_card; omega
    · have := edgeFinset_card_le_of_sub18 hc; have := graphP4_edge_card; omega
  · exact avoidsF18_of_isStar (isStar_fromEdgeList0 _ (by decide))
  · -- `K₃`: only `3` non-isolated vertices `{0, 1, 2}`, whereas `P₃ ∪ K₂` (`5`) and `P₄` (`4`)
    -- have no isolated vertices
    have hK3_sub : ∀ u v : Fin 7, (survivor18Graph .K3).Adj u v → u ∈ ({0, 1, 2} : Finset (Fin 7)) := by
      decide
    have hK3_card3 : ({0, 1, 2} : Finset (Fin 7)).card = 3 := by decide
    have hno_ni : ∀ {n : ℕ} {H : SimpleGraph (Fin n)}, 3 < n →
        (∀ u : Fin n, ∃ v : Fin n, H.Adj u v) → ¬ ContainsSubgraph (survivor18Graph .K3) H := by
      intro n H hn hni ⟨f, hfi, hfa⟩
      have hsub : (Finset.univ : Finset (Fin n)).image f ⊆ {0, 1, 2} := by
        intro x hx
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v, huv⟩ := hni u
        exact hK3_sub (f u) (f v) (hfa u v huv)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_fin, hK3_card3] at hle
      omega
    refine ⟨(survivorGraph_avoidsF17 .K3).1,
      hno_ni (by omega) (by decide), hno_ni (by omega) (by decide)⟩
  · exact avoidsF18_of_isStar (isStar_fromEdgeList0 _ (by decide))
  · exact avoidsF18_of_isStar (isStar_fromEdgeList0 _ (by decide))
  · exact avoidsF18_of_isStar (isStar_fromEdgeList0 _ (by decide))

/-- **Forward `9`-Graph Classification:**
Every `ℱ_min^(18)`-free `7`-vertex graph is isomorphic to one of the `9` canonical surviving
graphs `{∅, K₂, P₃, 2 K₂, K_{1,3}, K₃, K_{1,4}, K_{1,5}, K_{1,6}}`. -/
theorem p2_turan18_classification {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF18 G) :
    ∃ id : Survivor18Id, Nonempty (G ≃g survivor18Graph id) := by
  obtain ⟨id, ⟨e⟩⟩ := p2_turan17_classification (avoidsF18_imp_avoidsF17 hG)
  cases id with
  | empty => exact ⟨.empty, ⟨e⟩⟩
  | K2 => exact ⟨.K2, ⟨e⟩⟩
  | P3 => exact ⟨.P3, ⟨e⟩⟩
  | twoK2 => exact ⟨.twoK2, ⟨e⟩⟩
  | K13 => exact ⟨.K13, ⟨e⟩⟩
  | K3 => exact ⟨.K3, ⟨e⟩⟩
  | P4 =>
    exfalso
    have hsub : ContainsSubgraph (survivorGraph .P4) graphP4 :=
      ⟨fun i : Fin 4 => ⟨i.val, by omega⟩,
        fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h), by decide⟩
    exact hG.2.2 (containsSubgraph_of_iso18 e.symm hsub)
  | P3K2 =>
    exfalso
    have hsub : ContainsSubgraph (survivorGraph .P3K2) graphP3K2 :=
      ⟨fun i : Fin 5 => ⟨i.val, by omega⟩,
        fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h), by decide⟩
    exact hG.2.1 (containsSubgraph_of_iso18 e.symm hsub)
  | K14 => exact ⟨.K14, ⟨e⟩⟩
  | K15 => exact ⟨.K15, ⟨e⟩⟩
  | K16 => exact ⟨.K16, ⟨e⟩⟩

/-- **Exact Characterization of `ℱ_min^(18)`-Free `7`-Vertex Graphs:**
`G` avoids `ℱ_min^(18) = {3 K₂, P₃ ∪ K₂, P₄}` if and only if `G` is isomorphic to one of the
exact `9` canonical survivors. -/
theorem avoidsF18_iff_exists_survivor18 {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj] :
    AvoidsF18 G ↔ ∃ id : Survivor18Id, Nonempty (G ≃g survivor18Graph id) := by
  constructor
  · exact p2_turan18_classification
  · rintro ⟨id, ⟨e⟩⟩
    exact avoidsF18_of_iso e.symm (survivor18Graph_avoidsF18 id)

private lemma isStar_of_iso {G H : SimpleGraph (Fin 7)} (e : G ≃g H) (hH : IsStar H) :
    IsStar G := by
  obtain ⟨c, hc⟩ := hH
  refine ⟨e.symm c, fun u v huv => ?_⟩
  rcases hc (e u) (e v) (e.map_rel_iff.mpr huv) with h | h
  · exact Or.inl (e.injective (h.trans (e.apply_symm_apply c).symm))
  · exact Or.inr (e.injective (h.trans (e.apply_symm_apply c).symm))

private lemma isEdgeConnected_of_iso {G H : SimpleGraph (Fin 7)} (e : G ≃g H)
    (hH : IsEdgeConnected H) : IsEdgeConnected G := by
  intro u v x y huv hxy
  obtain ⟨p⟩ := hH (e u) (e v) (e x) (e y) (e.map_rel_iff.mpr huv) (e.map_rel_iff.mpr hxy)
  have hp : G.Walk (e.symm (e u)) (e.symm (e x)) := p.map e.symm.toHom
  rw [e.symm_apply_apply, e.symm_apply_apply] at hp
  exact ⟨hp⟩

private lemma isEdgeConnected_of_isStar {G : SimpleGraph (Fin 7)} (hstar : IsStar G) :
    IsEdgeConnected G := by
  obtain ⟨c, hc⟩ := hstar
  intro u v x y huv hxy
  have huc : G.Reachable u c := by
    rcases hc u v huv with huc' | hvc'
    · rw [huc']
    · rw [← hvc']; exact huv.reachable
  have hcx : G.Reachable c x := by
    rcases hc x y hxy with hxc' | hyc'
    · rw [hxc']
    · rw [← hyc']; exact hxy.symm.reachable
  exact huc.trans hcx

private lemma isEdgeConnected_K3 : IsEdgeConnected (survivor18Graph .K3) := by
  have hmem : ∀ u v : Fin 7, (survivor18Graph .K3).Adj u v → u = 0 ∨ u = 1 ∨ u = 2 := by decide
  have h01 : (survivor18Graph .K3).Adj 0 1 := by decide
  have h02 : (survivor18Graph .K3).Adj 0 2 := by decide
  have h12 : (survivor18Graph .K3).Adj 1 2 := by decide
  intro u v x y huv hxy
  rcases hmem u v huv with rfl | rfl | rfl <;> rcases hmem x y hxy with rfl | rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact h01.reachable
  · exact h02.reachable
  · exact h01.symm.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact h12.reachable
  · exact h02.symm.reachable
  · exact h12.symm.reachable
  · exact SimpleGraph.Reachable.refl _

private lemma not_isEdgeConnected_twoK2 : ¬ IsEdgeConnected (survivor18Graph .twoK2) := by
  intro hconn
  obtain ⟨p⟩ := hconn 0 1 2 3 (by decide) (by decide)
  have hinv : ∀ {a b : Fin 7}, (survivor18Graph .twoK2).Walk a b →
      (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons u v _ huv _ ih =>
      intro hu
      have hv : v = 0 ∨ v = 1 := by
        have hstep : ∀ x y : Fin 7, (survivor18Graph .twoK2).Adj x y →
            (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) := by decide
        exact hstep u v huv hu
      exact ih hv
  have h2 := hinv p (Or.inl rfl)
  exact absurd h2 (by decide)

/-- **Complete Structural Dichotomy (`G_{L₂(3)} ∈ {K_{1,k}, K₃, 2 K₂}`):**
Every `ℱ_min^(18)`-free `7`-vertex graph is either a star (`K_{1,k}`, `0 ≤ k ≤ 6`),
isomorphic to `K₃`, or isomorphic to `2 K₂`. -/
theorem p2_turan18_star_or_k3_or_2k2 {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF18 G) :
    IsStar G ∨ Nonempty (G ≃g survivor18Graph .K3) ∨ Nonempty (G ≃g survivor18Graph .twoK2) := by
  obtain ⟨id, ⟨e⟩⟩ := p2_turan18_classification hG
  cases id
  · exact Or.inl (isStar_of_iso e (isStar_fromEdgeList0 _ (by decide)))
  · exact Or.inl (isStar_of_iso e (isStar_fromEdgeList0 _ (by decide)))
  · exact Or.inl (isStar_of_iso e (isStar_fromEdgeList0 _ (by decide)))
  · exact Or.inr (Or.inr ⟨e⟩)
  · exact Or.inl (isStar_of_iso e (isStar_fromEdgeList0 _ (by decide)))
  · exact Or.inr (Or.inl ⟨e⟩)
  · exact Or.inl (isStar_of_iso e (isStar_fromEdgeList0 _ (by decide)))
  · exact Or.inl (isStar_of_iso e (isStar_fromEdgeList0 _ (by decide)))
  · exact Or.inl (isStar_of_iso e (isStar_fromEdgeList0 _ (by decide)))

/-- **Connectedness Threshold (`max |E|(disconnected) = 2`, hence `|E| ≥ 3 ⇒ IsEdgeConnected`):**
Every edge-disconnected `ℱ_min^(18)`-free `7`-vertex graph is isomorphic to `2 K₂` and has
exact edge count `2` (in particular `|E(G)| ≤ 2`). -/
theorem p2_turan18_disconnected_edge_le_two {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF18 G) (hdisc : ¬ IsEdgeConnected G) :
    Nonempty (G ≃g survivor18Graph .twoK2) ∧ G.edgeFinset.card = 2 ∧ G.edgeFinset.card ≤ 2 := by
  rcases p2_turan18_star_or_k3_or_2k2 hG with hstar | hK3 | h2K2
  · exact (hdisc (isEdgeConnected_of_isStar hstar)).elim
  · obtain ⟨eK3⟩ := hK3
    exact (hdisc (isEdgeConnected_of_iso eK3 isEdgeConnected_K3)).elim
  · obtain ⟨e2K2⟩ := h2K2
    have hc : G.edgeFinset.card = 2 := by
      rw [edgeFinset_card_eq_of_iso18 e2K2, survivor18Graph_edge_card .twoK2]
    exact ⟨⟨e2K2⟩, hc, by omega⟩

/-- **Edge-Connected Classification:**
Every edge-connected `ℱ_min^(18)`-free `7`-vertex graph is either a star (`K_{1,k}`, `0 ≤ k ≤ 6`)
or isomorphic to `K₃`. -/
theorem p2_turan18_connected_is_star_or_triangle {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF18 G) (hconn : IsEdgeConnected G) :
    IsStar G ∨ Nonempty (G ≃g survivor18Graph .K3) := by
  rcases p2_turan18_star_or_k3_or_2k2 hG with hstar | hK3 | h2K2
  · exact Or.inl hstar
  · exact Or.inr hK3
  · obtain ⟨e2K2⟩ := h2K2
    exact (not_isEdgeConnected_twoK2 (isEdgeConnected_of_iso e2K2.symm hconn)).elim

/-! ### Section 4: Minimality (Pairwise Incomparability) of `ℱ_min^(18)` -/

/-- **Minimality of `ℱ_min^(18)`:** the `3` three-edge forbidden graphs `{3 K₂, P₃ ∪ K₂, P₄}`
are pairwise incomparable under non-induced subgraph containment (all `6` ordered pairs). -/
theorem f18_pairwise_incomparable :
    ¬ ContainsSubgraph graph3K2 graphP3K2 ∧
    ¬ ContainsSubgraph graph3K2 graphP4 ∧
    ¬ ContainsSubgraph graphP3K2 graph3K2 ∧
    ¬ ContainsSubgraph graphP3K2 graphP4 ∧
    ¬ ContainsSubgraph graphP4 graph3K2 ∧
    ¬ ContainsSubgraph graphP4 graphP3K2 := by
  have hcard_lt : ∀ {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)},
      m < n → ¬ ContainsSubgraph G H := fun hlt ⟨f, hfi, _⟩ => by
    have hle := Fintype.card_le_of_injective f hfi
    simp only [Fintype.card_fin] at hle
    omega
  have hdeg_le : ∀ {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
      [DecidableRel G.Adj] [DecidableRel H.Adj] {f : Fin n → Fin m},
      Function.Injective f → (∀ u v, H.Adj u v → G.Adj (f u) (f v)) →
      ∀ u : Fin n, H.degree u ≤ G.degree (f u) := by
    intro m n G H _ _ f hfi hfa u
    have hsub : (H.neighborFinset u).image f ⊆ G.neighborFinset (f u) := by
      intro w hw; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      exact (SimpleGraph.mem_neighborFinset G _ _).mpr
        (hfa u x ((SimpleGraph.mem_neighborFinset H u x).mp hx))
    calc H.degree u = ((H.neighborFinset u).image f).card :=
          (Finset.card_image_of_injective _ hfi).symm
      _ ≤ G.degree (f u) := Finset.card_le_card hsub
  have h3K2_d1 : ∀ v : Fin 6, graph3K2.degree v ≤ 1 := by decide
  refine ⟨?_, ?_, hcard_lt (by omega), ?_, hcard_lt (by omega), hcard_lt (by omega)⟩
  · rintro ⟨f, hfi, hfa⟩
    have h0 : graphP3K2.degree 0 ≤ graph3K2.degree (f 0) := hdeg_le hfi hfa 0
    have h2 : graphP3K2.degree 0 = 2 := by decide
    have h1 := h3K2_d1 (f 0)
    omega
  · rintro ⟨f, hfi, hfa⟩
    have h1 : graphP4.degree 1 ≤ graph3K2.degree (f 1) := hdeg_le hfi hfa 1
    have h2 : graphP4.degree 1 = 2 := by decide
    have hd := h3K2_d1 (f 1)
    omega
  · -- `P₃ ∪ K₂` cannot contain `P₄`: connected `P₄` (`4` vertices) must map into a single
    -- component of `P₃ ∪ K₂`, whose components have sizes `3` (`{0, 1, 2}`) and `2` (`{3, 4}`)
    rintro ⟨f, hfi, hfa⟩
    have hcomp : ∀ u v : Fin 5, graphP3K2.Adj u v → (u.val < 3 ↔ v.val < 3) := by decide
    have h01 := hcomp _ _ (hfa 0 1 (by decide))
    have h12 := hcomp _ _ (hfa 1 2 (by decide))
    have h23 := hcomp _ _ (hfa 2 3 (by decide))
    have hall : ∀ i : Fin 4, (f i).val < 3 ↔ (f 0).val < 3 := fun i => by
      fin_cases i <;> tauto
    by_cases hlt : (f 0).val < 3
    · have hsub : (Finset.univ : Finset (Fin 4)).image f ⊆ {0, 1, 2} := by
        intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        have hi : (f i).val < 3 := (hall i).mpr hlt
        have hv : f i = 0 ∨ f i = 1 ∨ f i = 2 := by
          have : (f i).val = 0 ∨ (f i).val = 1 ∨ (f i).val = 2 := by omega
          rcases this with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        simpa using hv
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_fin] at hle
      have hc3 : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
      omega
    · have hsub : (Finset.univ : Finset (Fin 4)).image f ⊆ {3, 4} := by
        intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        have hi : ¬ (f i).val < 3 := fun h => hlt ((hall i).mp h)
        have hv : f i = 3 ∨ f i = 4 := by
          have : (f i).val = 3 ∨ (f i).val = 4 := by omega
          rcases this with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        simpa using hv
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_fin] at hle
      have hc2 : ({3, 4} : Finset (Fin 5)).card = 2 := by decide
      omega

end P2Turan18

/-! ### Section 5: Disjoint-Edge `λ = 1` Common-Neighbor Lemma (`CnDisj` in `V_rem`) -/

section CnDisj

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

private lemma ordPairsIn_card_three {S : Finset (Fin 7)} (hS : S.card = 3) :
    (ordPairsIn S).card = 3 := by
  let swap : Fin 7 × Fin 7 → Fin 7 × Fin 7 := fun u => (u.2, u.1)
  have hdisj : Disjoint (ordPairsIn S) ((ordPairsIn S).image swap) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    obtain ⟨⟨c, d⟩, hcd, heq⟩ := Finset.mem_image.mp h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact lt_irrefl _ (lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp hcd).2)
  have hunion : ordPairsIn S ∪ (ordPairsIn S).image swap =
      (S ×ˢ S).filter fun u => u.1 ≠ u.2 := by
    ext ⟨a, b⟩; simp only [Finset.mem_union, ordPairsIn, Finset.mem_filter,
      Finset.mem_product, Finset.mem_image, swap, Prod.mk.injEq]
    constructor
    · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨⟨c, d⟩, ⟨⟨hc, hd⟩, hlt⟩, rfl, rfl⟩)
      · exact ⟨⟨ha, hb⟩, ne_of_lt hlt⟩
      · exact ⟨⟨hd, hc⟩, ne_of_gt hlt⟩
    · rintro ⟨⟨ha, hb⟩, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
      · exact Or.inr ⟨(b, a), ⟨⟨hb, ha⟩, hgt⟩, rfl, rfl⟩
  have hfilt : (S ×ˢ S) \ S.image (fun a => (a, a)) = (S ×ˢ S).filter fun u => u.1 ≠ u.2 := by
    ext ⟨a, b⟩; simp [eq_comm]; tauto
  have hs := Finset.card_sdiff_add_card_eq_card (show S.image (fun a => (a, a)) ⊆ S ×ˢ S from
    fun u hu => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu; simp [ha])
  rw [hfilt, Finset.card_product,
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hS] at hs
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun u v h => by rcases u; rcases v; simp_all [swap])] at hc
  omega

/-- **Exact `λ = 1` Disjoint-Edge Common-Neighbor Lemma (`CnDisj`):**
For pairwise distinct `i, j, k, l : Fin 7` with `IsQ2Pair F i j` and `IsQ2Pair F k l`
(disjoint `t`-stabilized `L₂(3)` subgraphs `H_{ij}` and `H_{kl}`), and any adjacent pair
`x ∈ SO_{ij}, y ∈ SO_{kl}` (`G.Adj x y`):
1. `|V_rem| = 12`,
2. `x` and `y` have a unique common neighbor `w` in `G` (by `λ = 1`), and
3. every common neighbor `w` of `x` and `y` lies in `V_rem` (justifying the exact `12`-way
   `CnDisj` branch split in `c99_cert_checker`). -/
theorem disj_l23_cnDisj_mem_vRem (F : InvolutionFrame G t) {i j k l : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hq₁ : IsQ2Pair F i j) (hq₂ : IsQ2Pair F k l)
    {x y : V} (hx : x ∈ soBlock F i j) (hy : y ∈ soBlock F k l) (hxy : G.Adj x y) :
    (vRem F i j k l).card = 12 ∧
    (∀ w : V, G.Adj x w → G.Adj y w → w ∈ vRem F i j k l) ∧
    (∃! w : V, w ∈ vRem F i j k l ∧ G.Adj x w ∧ G.Adj y w) := by
  -- (1) `|vRem F i j k l| = 12`
  have hrem_card : (remIdx i j k l).card = 3 := by
    have h4 : ({i, j, k, l} : Finset (Fin 7)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hik, hil]),
        Finset.card_insert_of_notMem (by simp [hjk, hjl]), Finset.card_pair hkl]
    rw [remIdx, Finset.card_compl, h4, Fintype.card_fin]
  have hvRem_card : (vRem F i j k l).card = 12 := by
    have hterm : ∀ u ∈ ordPairsIn (remIdx i j k l), (soBlock F u.1 u.2).card = 4 := fun u hu =>
      soBlock_card F (ne_of_lt (Finset.mem_filter.mp hu).2)
    rw [vRem, pairBlock, Finset.card_biUnion (pairBlock_pairwiseDisjoint F _),
      Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, ordPairsIn_card_three hrem_card]
  -- (2) Any common neighbor `w` of `x` and `y` lies in `vRem F i j k l`
  have hmem_vRem : ∀ w : V, G.Adj x w → G.Adj y w → w ∈ vRem F i j k l := by
    intro w hxw hyw
    -- First show `w ∈ Γ₂(v₀)`
    have hw_g2 : w ∈ gamma2 G F.v₀ := by
      simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        SimpleGraph.mem_neighborFinset, true_and, not_or]
      refine ⟨?_, ?_⟩
      · rintro rfl
        have hxg2 := soBlock_subset_gamma2 F hij hx
        simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset, true_and, not_or] at hxg2
        exact hxg2.2 hxw.symm
      · intro hv0w
        have hwN0 : w ∈ Finset.univ.image (Function.uncurry F.edge) := by
          rw [← F.neighborFinset_v0_eq]; exact (SimpleGraph.mem_neighborFinset G _ _).mpr hv0w
        obtain ⟨⟨a, sa⟩, _, rfl⟩ := Finset.mem_image.mp hwN0
        obtain ⟨si, sj, rfl⟩ := (mem_soBlock_iff F i j x).mp hx
        obtain ⟨sk, sl, rfl⟩ := (mem_soBlock_iff F k l y).mp hy
        have ha1 := (zVert_adj_edge_iff F hij si sj sa).mp hxw.symm
        have ha2 := (zVert_adj_edge_iff F hkl sk sl sa).mp hyw.symm
        rcases ha1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases ha2 with ⟨h, _⟩ | ⟨h, _⟩
        · exact hik h
        · exact hil h
        · exact hjk h
        · exact hjl h
    -- Decompose `w ∈ soBlock F a b` (`a < b`)
    obtain ⟨a, b, hab_lt, hw_ab⟩ := (mem_gamma2_iff_soBlock F w).mp hw_g2
    have hab : a ≠ b := ne_of_lt hab_lt
    -- Helper: `{a, b}` cannot meet `{p, q}` when `x' ∈ soBlock F p q` and `y' ∈ soBlock F r s`
    -- (disjoint) are both adjacent to `w` and `IsQ2Pair F p q`
    have hdisj_pair : ∀ {p q r s : Fin 7}, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
        IsQ2Pair F p q → ∀ {u₁ u₂ : V}, u₁ ∈ soBlock F p q → u₂ ∈ soBlock F r s →
        G.Adj u₁ u₂ → G.Adj u₁ w → G.Adj u₂ w → a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q := by
      intro p q r s hpq hpr hps hqr hqs hrs hqpq u₁ u₂ hu₁ hu₂ hu₁₂ hu₁w hu₂w
      have hnot_pq : w ∉ soBlock F p q := by
        intro hw_pq
        have h1 := isQ2Pair_disj_soBlock_deg_one F hpq hrs hqpq hpr.symm hqr.symm hps.symm hqs.symm hu₂
        have hu₁_in : u₁ ∈ G.neighborFinset u₂ ∩ soBlock F p q :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hu₁₂.symm, hu₁⟩
        have hw_in : w ∈ G.neighborFinset u₂ ∩ soBlock F p q :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hu₂w, hw_pq⟩
        have heq := Finset.card_le_one.mp (by omega : (G.neighborFinset u₂ ∩ soBlock F p q).card ≤ 1)
          u₁ hu₁_in w hw_in
        exact G.loopless.irrefl _ (heq ▸ hu₁w)
      have hnot_cross : w ∉ crossBlock F {p, q} ({p, q} : Finset (Fin 7))ᶜ := by
        intro hwc
        have hemp := isQ2Pair_cross_empty F hpq hqpq hu₁
        exact Finset.notMem_empty w (hemp ▸ Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hu₁w, hwc⟩)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro rfl
        by_cases hbq : b = q
        · subst hbq; exact hnot_pq hw_ab
        · exact hnot_cross ((mem_crossBlock_iff F _ _ w).mpr
            ⟨a, by simp, b, Finset.mem_compl.mpr (by simp [hab.symm, hbq]), hw_ab⟩)
      · rintro rfl
        by_cases hbp : b = p
        · subst hbp; exact hnot_pq (soBlock_comm F hab ▸ hw_ab)
        · exact hnot_cross ((mem_crossBlock_iff F _ _ w).mpr
            ⟨a, by simp, b, Finset.mem_compl.mpr (by simp [hbp, hab.symm]), hw_ab⟩)
      · rintro rfl
        by_cases haq : a = q
        · subst haq; exact hnot_pq (soBlock_comm F hab ▸ hw_ab)
        · exact hnot_cross ((mem_crossBlock_iff F _ _ w).mpr
            ⟨b, by simp, a, Finset.mem_compl.mpr (by simp [hab, haq]), soBlock_comm F hab ▸ hw_ab⟩)
      · rintro rfl
        by_cases hap : a = p
        · subst hap; exact hnot_pq hw_ab
        · exact hnot_cross ((mem_crossBlock_iff F _ _ w).mpr
            ⟨b, by simp, a, Finset.mem_compl.mpr (by simp [hap, hab]), soBlock_comm F hab ▸ hw_ab⟩)
    obtain ⟨hai, haj, hbi, hbj⟩ := hdisj_pair hij hik hil hjk hjl hkl hq₁ hx hy hxy hxw hyw
    obtain ⟨hak, hal, hbk, hbl⟩ :=
      hdisj_pair hkl hik.symm hjk.symm hil.symm hjl.symm hij hq₂ hy hx hxy.symm hyw hxw
    exact (mem_pairBlock_iff F (remIdx i j k l) w).mpr
      ⟨a, Finset.mem_compl.mpr (by simp [hai, haj, hak, hal]),
       b, Finset.mem_compl.mpr (by simp [hbi, hbj, hbk, hbl]), hab, hw_ab⟩
  -- (3) Unique common neighbor via `λ = 1`
  obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp (F.hG.srg.adj_common hxy)
  have hw₀_mem : w₀ ∈ G.neighborFinset x ∩ G.neighborFinset y := by rw [hw₀_eq]; simp
  have hx0 : G.Adj x w₀ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw₀_mem).1
  have hy0 : G.Adj y w₀ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw₀_mem).2
  refine ⟨hvRem_card, hmem_vRem, ⟨w₀, ⟨hmem_vRem w₀ hx0 hy0, hx0, hy0⟩, ?_⟩⟩
  rintro w ⟨_, hxw, hyw⟩
  have hm : w ∈ G.neighborFinset x ∩ G.neighborFinset y :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxw,
      (SimpleGraph.mem_neighborFinset G _ _).mpr hyw⟩
  rw [hw₀_eq, Finset.mem_singleton] at hm
  exact hm

end CnDisj

end Graphs.Conway99
