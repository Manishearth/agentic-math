import Graphs.Conway99.P2Turan20

/-!
# Conway-99 `p = 2` Exact `5`-Survivor Triangle-Free Forest Turán Classification (`ℱ_min^(21)`)

Building on `Graphs.Conway99.P2Turan17`–`P2Turan20`, this module formalizes the Wave-21
Conway-99 `p = 2` Turán collapse following the zero-assumption `[proof-checked]` refutation of
`K₃` (`01, 02, 12`) (`conway99/archive/c99_wave21_p2/FINDINGS.md`: `6,535 / 6,535` leaves
`VERIFIED_K3_Q2_TREE`, `56.05 GB`, `m0l = free, S = 0, 0 ¬q₂`):

1. **Exact `5 / 1,044`-Survivor Turán Classification for
   `ℱ_min^(21) = {3 K₂, P₃ ∪ K₂, P₄, K_{1,4}, K₃}`**
   (`card_survivor21Id`, `survivor21Graph_edge_card`, `survivor21_edge_histogram`,
   `survivor21Graph_pairwise_noniso`, `avoidsF21_imp_avoidsF20`, `survivor21Graph_avoidsF21`,
   `p2_turan21_classification`, `avoidsF21_iff_exists_survivor21`):
   `G` avoids `ℱ_min^(21)` iff `G` is isomorphic to one of the exact `5` pairwise non-isomorphic
   surviving `7`-vertex graphs `{∅, K₂, P₃, 2 K₂, K_{1,3}}`, with exact edge-count histogram
   `0:1, 1:1, 2:2, 3:1, 4:0, 5:0, 6:0`.
2. **Triangle-Free Forest Dichotomy & Extremal Bounds (`ex(7; ℱ_min^(21)) = 3`, `Δ ≤ 3`)**
   (`p2_turan21_triangle_free_forest`, `p2_turan21_edge_le_three`,
   `p2_turan21_maxDeg_le_three`, `p2_turan21_unique_max_edge_k13`):
   every `ℱ_min^(21)`-free `7`-vertex graph is a **triangle-free forest** (`∀ k, ¬ HasCycle G k`),
   is either a small star `K_{1,k}` (`0 ≤ k ≤ 3`) or `2 K₂`, satisfies `|E(G)| ≤ 3` and
   `Δ(G) ≤ 3`, and achieves `|E(G)| = 3` **uniquely** at `G ≅ K_{1,3}`.
3. **Minimality of `ℱ_min^(21)` (`f21_pairwise_incomparable`):**
   the `5` forbidden graphs `{3 K₂, P₃ ∪ K₂, P₄, K_{1,4}, K₃}` are pairwise incomparable under
   non-induced subgraph containment (all `20` ordered pairs).
4. **Direct `l23PairGraph` Reduction (`l23PairGraph_avoidsF21_of_avoidsF20_and_k3`,
   `l23PairGraph_bounds_of_avoidsF18_k14_k3`):**
   combining `AvoidsF18 (l23PairGraph F)` with `¬ ContainsSubgraph (l23PairGraph F) graphK14`
   and `¬ ContainsSubgraph (l23PairGraph F) graphK3` places `l23PairGraph F` into the `5`
   surviving triangle-free forest classes `{∅, K₂, P₃, 2 K₂, K_{1,3}}` with `|E| ≤ 3` and
   `Δ ≤ 3`.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section P2Turan21

/-! ### Section 1: Forbidden Family `ℱ_min^(21)` and `5` Canonical Triangle-Free Forest Survivors -/

/-- A simple graph on `Fin 7` avoids `ℱ_min^(21)` iff it contains none of the `5` minimal
forbidden graphs `{3 K₂, P₃ ∪ K₂, P₄, K_{1,4}, K₃}` as a non-induced subgraph. -/
def AvoidsF21 (G : SimpleGraph (Fin 7)) : Prop :=
  ¬ ContainsSubgraph G graph3K2 ∧
  ¬ ContainsSubgraph G graphP3K2 ∧
  ¬ ContainsSubgraph G graphP4 ∧
  ¬ ContainsSubgraph G graphK14 ∧
  ¬ ContainsSubgraph G graphK3

/-- Identifier for the exact `5` isomorphism classes of `ℱ_min^(21)`-free `7`-vertex graphs. -/
inductive Survivor21Id : Type
  | empty
  | K2
  | P3
  | twoK2
  | K13
  deriving DecidableEq

/-- Canonical bijection `Survivor21Id ≃ Fin 5`. -/
def Survivor21Id.equivFin : Survivor21Id ≃ Fin 5 where
  toFun
    | .empty => 0
    | .K2 => 1
    | .P3 => 2
    | .twoK2 => 3
    | .K13 => 4
  invFun
    | ⟨0, _⟩ => .empty
    | ⟨1, _⟩ => .K2
    | ⟨2, _⟩ => .P3
    | ⟨3, _⟩ => .twoK2
    | ⟨4, _⟩ => .K13
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Survivor21Id :=
  Fintype.ofEquiv (Fin 5) Survivor21Id.equivFin.symm

/-- Canonical embedding of the `5` Wave-21 survivors into the `6` Wave-20 survivors. -/
def Survivor21Id.toSurvivor20Id : Survivor21Id → Survivor20Id
  | .empty => .empty
  | .K2 => .K2
  | .P3 => .P3
  | .twoK2 => .twoK2
  | .K13 => .K13

private lemma Survivor21Id.toSurvivor20Id_injective :
    Function.Injective Survivor21Id.toSurvivor20Id := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- Exact count of surviving `ℱ_min^(21)`-free `7`-vertex isomorphism classes (`5`). -/
theorem card_survivor21Id : Fintype.card Survivor21Id = 5 := by
  rw [Fintype.card_congr Survivor21Id.equivFin, Fintype.card_fin]

/-- Canonical `7`-vertex graph representative for each of the `5` surviving classes. -/
def survivor21Graph (id : Survivor21Id) : SimpleGraph (Fin 7) :=
  survivor20Graph id.toSurvivor20Id

instance (id : Survivor21Id) : DecidableRel (survivor21Graph id).Adj :=
  inferInstanceAs (DecidableRel (survivor20Graph id.toSurvivor20Id).Adj)

/-- Exact edge count of each of the `5` canonical surviving graphs. -/
theorem survivor21Graph_edge_card (id : Survivor21Id) :
    (survivor21Graph id).edgeFinset.card =
      match id with
      | .empty => 0
      | .K2 => 1
      | .P3 => 2
      | .twoK2 => 2
      | .K13 => 3 := by
  cases id <;> exact survivor20Graph_edge_card _

/-- Exact edge-count histogram `0:1, 1:1, 2:2, 3:1` (and `0` survivors at `4`, `5`, or `6` edges)
across all `5` survivors of `ℱ_min^(21)`. -/
theorem survivor21_edge_histogram :
    (Finset.univ.filter fun id : Survivor21Id => (survivor21Graph id).edgeFinset.card = 0).card = 1 ∧
    (Finset.univ.filter fun id : Survivor21Id => (survivor21Graph id).edgeFinset.card = 1).card = 1 ∧
    (Finset.univ.filter fun id : Survivor21Id => (survivor21Graph id).edgeFinset.card = 2).card = 2 ∧
    (Finset.univ.filter fun id : Survivor21Id => (survivor21Graph id).edgeFinset.card = 3).card = 1 ∧
    (Finset.univ.filter fun id : Survivor21Id => (survivor21Graph id).edgeFinset.card = 4).card = 0 ∧
    (Finset.univ.filter fun id : Survivor21Id => (survivor21Graph id).edgeFinset.card = 5).card = 0 ∧
    (Finset.univ.filter fun id : Survivor21Id => (survivor21Graph id).edgeFinset.card = 6).card = 0 := by
  have hcnt : ∀ m : ℕ,
      (Finset.univ.filter fun id : Survivor21Id => (survivor21Graph id).edgeFinset.card = m).card =
        (Finset.univ.filter fun i : Fin 5 =>
          (match Survivor21Id.equivFin.symm i with
          | .empty => 0
          | .K2 => 1
          | .P3 => 2
          | .twoK2 => 2
          | .K13 => 3) = m).card := by
    intro m
    refine Finset.card_bij (fun id _ => Survivor21Id.equivFin id) ?_
      (fun _ _ _ _ h => Survivor21Id.equivFin.injective h) ?_
    · intro id hid
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.symm_apply_apply, ← survivor21Graph_edge_card id]
      exact (Finset.mem_filter.mp hid).2
    · intro i hi
      refine ⟨Survivor21Id.equivFin.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Equiv.apply_symm_apply _ _⟩
      rw [survivor21Graph_edge_card]
      exact (Finset.mem_filter.mp hi).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hcnt] <;> decide

/-- All `5` canonical surviving `7`-vertex graphs are pairwise non-isomorphic. -/
theorem survivor21Graph_pairwise_noniso :
    ∀ a b : Survivor21Id, Nonempty (survivor21Graph a ≃g survivor21Graph b) → a = b := fun _ _ h =>
  Survivor21Id.toSurvivor20Id_injective (survivor20Graph_pairwise_noniso _ _ h)

/-! ### Section 2: Subsumption, Exact `5`-Survivor Classification, Triangle-Free Forests & Bounds -/

private lemma containsSubgraph_of_iso21 {α β γ : Type*} {G₁ : SimpleGraph β} {G₂ : SimpleGraph γ}
    {H : SimpleGraph α} (e : G₁ ≃g G₂) (h : ContainsSubgraph G₁ H) :
    ContainsSubgraph G₂ H := by
  obtain ⟨f, hfi, hfa⟩ := h
  exact ⟨e ∘ f, e.injective.comp hfi, fun u v huv => e.map_rel_iff.mpr (hfa u v huv)⟩

private lemma avoidsF21_of_iso {G₁ G₂ : SimpleGraph (Fin 7)} (e : G₁ ≃g G₂)
    (h : AvoidsF21 G₁) : AvoidsF21 G₂ :=
  ⟨fun hc => h.1 (containsSubgraph_of_iso21 e.symm hc),
   fun hc => h.2.1 (containsSubgraph_of_iso21 e.symm hc),
   fun hc => h.2.2.1 (containsSubgraph_of_iso21 e.symm hc),
   fun hc => h.2.2.2.1 (containsSubgraph_of_iso21 e.symm hc),
   fun hc => h.2.2.2.2 (containsSubgraph_of_iso21 e.symm hc)⟩

private lemma edgeFinset_card_eq_of_iso21 {α β : Type*} [Fintype α] [Fintype β]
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

/-- **Subsumption (`ℱ_min^(21) ⟹ ℱ_min^(20)`):**
Every `ℱ_min^(21)`-free graph on `Fin 7` is `ℱ_min^(20)`-free. -/
theorem avoidsF21_imp_avoidsF20 {G : SimpleGraph (Fin 7)} (hG : AvoidsF21 G) :
    AvoidsF20 G :=
  ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1⟩

/-- Every one of the `5` canonical surviving graphs avoids all `5` forbidden graphs in `ℱ_min^(21)`. -/
theorem survivor21Graph_avoidsF21 (id : Survivor21Id) : AvoidsF21 (survivor21Graph id) := by
  have h20 := survivor20Graph_avoidsF20 id.toSurvivor20Id
  refine ⟨h20.1, h20.2.1, h20.2.2.1, h20.2.2.2, ?_⟩
  rintro ⟨f, _, hfa⟩
  have h01 := hfa 0 1 (by decide)
  have h02 := hfa 0 2 (by decide)
  have h12 := hfa 1 2 (by decide)
  have hnoTri : ∀ a b c : Fin 7,
      ¬ ((survivor21Graph id).Adj a b ∧ (survivor21Graph id).Adj a c ∧
         (survivor21Graph id).Adj b c) := by
    cases id <;> decide
  exact hnoTri (f 0) (f 1) (f 2) ⟨h01, h02, h12⟩

/-- **Forward `5`-Graph Classification:**
Every `ℱ_min^(21)`-free `7`-vertex graph is isomorphic to one of the `5` canonical surviving
graphs `{∅, K₂, P₃, 2 K₂, K_{1,3}}`. -/
theorem p2_turan21_classification {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF21 G) :
    ∃ id : Survivor21Id, Nonempty (G ≃g survivor21Graph id) := by
  obtain ⟨id, ⟨e⟩⟩ := p2_turan20_classification (avoidsF21_imp_avoidsF20 hG)
  cases id with
  | empty => exact ⟨.empty, ⟨e⟩⟩
  | K2 => exact ⟨.K2, ⟨e⟩⟩
  | P3 => exact ⟨.P3, ⟨e⟩⟩
  | twoK2 => exact ⟨.twoK2, ⟨e⟩⟩
  | K13 => exact ⟨.K13, ⟨e⟩⟩
  | K3 =>
    exfalso
    have hsub : ContainsSubgraph (survivor20Graph .K3) graphK3 :=
      ⟨fun i : Fin 3 => ⟨i.val, by omega⟩,
        fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h), by decide⟩
    exact hG.2.2.2.2 (containsSubgraph_of_iso21 e.symm hsub)

/-- **Exact Characterization of `ℱ_min^(21)`-Free `7`-Vertex Graphs:**
`G` avoids `ℱ_min^(21) = {3 K₂, P₃ ∪ K₂, P₄, K_{1,4}, K₃}` if and only if `G` is isomorphic to
one of the exact `5` canonical survivors `{∅, K₂, P₃, 2 K₂, K_{1,3}}`. -/
theorem avoidsF21_iff_exists_survivor21 {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj] :
    AvoidsF21 G ↔ ∃ id : Survivor21Id, Nonempty (G ≃g survivor21Graph id) := by
  constructor
  · exact p2_turan21_classification
  · rintro ⟨id, ⟨e⟩⟩
    exact avoidsF21_of_iso e.symm (survivor21Graph_avoidsF21 id)

/-- **Triangle-Free Forest Dichotomy (`G_{L₂(3)} ∈ {K_{1,0..3}, 2 K₂}`):**
Every `ℱ_min^(21)`-free `7`-vertex graph is a **triangle-free forest**:
1. triangle-free (`∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)`),
2. acyclic (`∀ k, ¬ HasCycle G k`), and
3. either a small star `K_{1,k}` (`0 ≤ k ≤ 3`) or `2 K₂`. -/
theorem p2_turan21_triangle_free_forest {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF21 G) :
    (∀ a b c : Fin 7, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)) ∧
    (∀ k : ℕ, ¬ HasCycle G k) ∧
    ((IsStar G ∧ G.edgeFinset.card ≤ 3) ∨ Nonempty (G ≃g survivor21Graph .twoK2)) := by
  have h20 := avoidsF21_imp_avoidsF20 hG
  have h17 := avoidsF18_imp_avoidsF17 ⟨hG.1, hG.2.1, hG.2.2.1⟩
  have htri : ∀ a b c : Fin 7, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) := by
    intro a b c ⟨hab, hbc, hac⟩
    have hne_ab : a ≠ b := G.ne_of_adj hab
    have hne_bc : b ≠ c := G.ne_of_adj hbc
    have hne_ac : a ≠ c := G.ne_of_adj hac
    let f : Fin 3 → Fin 7 := fun i =>
      match i.val with
      | 0 => a
      | 1 => b
      | _ => c
    have hfi : Function.Injective f := by
      intro x y h
      fin_cases x <;> fin_cases y
      · rfl
      · exact (hne_ab h).elim
      · exact (hne_ac h).elim
      · exact (hne_ab h.symm).elim
      · rfl
      · exact (hne_bc h).elim
      · exact (hne_ac h.symm).elim
      · exact (hne_bc h.symm).elim
      · rfl
    have hfa : ∀ u v : Fin 3, graphK3.Adj u v → G.Adj (f u) (f v) := by
      intro u v huv
      fin_cases u <;> fin_cases v
      · exact absurd huv (by decide)
      · exact hab
      · exact hac
      · exact hab.symm
      · exact absurd huv (by decide)
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact absurd huv (by decide)
    exact hG.2.2.2.2 ⟨f, hfi, hfa⟩
  have hacyc : ∀ k : ℕ, ¬ HasCycle G k := by
    intro k hk
    obtain ⟨hk3, f, _, hstep⟩ := hk
    by_cases hk4 : 4 ≤ k
    · exact p2_turan17_no_cycle_ge_four h17 hk4 ⟨hk3, f, ‹_›, hstep⟩
    · have hk_eq : k = 3 := by omega
      subst hk_eq
      exact htri (f 0) (f 1) (f 2) ⟨hstep 0, hstep 1, (hstep 2).symm⟩
  have hdich : (IsStar G ∧ G.edgeFinset.card ≤ 3) ∨ Nonempty (G ≃g survivor21Graph .twoK2) := by
    rcases p2_turan20_star_or_k3_or_2k2 h20 with hstar | hK3 | h2K2
    · exact Or.inl hstar
    · exfalso
      obtain ⟨e⟩ := hK3
      have hsub : ContainsSubgraph (survivor20Graph .K3) graphK3 :=
        ⟨fun i : Fin 3 => ⟨i.val, by omega⟩,
          fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h), by decide⟩
      exact hG.2.2.2.2 (containsSubgraph_of_iso21 e.symm hsub)
    · exact Or.inr h2K2
  exact ⟨htri, hacyc, hdich⟩

/-- **Turán Bound (`ex(7; ℱ_min^(21)) = 3`):**
Every `ℱ_min^(21)`-free `7`-vertex graph has at most `3` edges, achieved by `K_{1,3}`. -/
theorem p2_turan21_edge_le_three {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF21 G) :
    G.edgeFinset.card ≤ 3 ∧
      (AvoidsF21 (survivor21Graph .K13) ∧ (survivor21Graph .K13).edgeFinset.card = 3) :=
  ⟨(p2_turan20_edge_le_three (avoidsF21_imp_avoidsF20 hG)).1,
   survivor21Graph_avoidsF21 .K13, survivor21Graph_edge_card .K13⟩

/-- **Maximum Degree Bound (`Δ(G_{L₂(3)}) ≤ 3`):**
Every `ℱ_min^(21)`-free `7`-vertex graph has maximum degree at most `3`. -/
theorem p2_turan21_maxDeg_le_three {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF21 G) :
    ∀ v : Fin 7, G.degree v ≤ 3 :=
  p2_turan20_maxDeg_le_three (avoidsF21_imp_avoidsF20 hG)

/-- **Unique Extremal `3`-Edge Survivor (`K_{1,3}`):**
An `ℱ_min^(21)`-free `7`-vertex graph has `3` edges if and only if it is isomorphic to `K_{1,3}`. -/
theorem p2_turan21_unique_max_edge_k13 {G : SimpleGraph (Fin 7)} [DecidableRel G.Adj]
    (hG : AvoidsF21 G) :
    G.edgeFinset.card = 3 ↔ Nonempty (G ≃g survivor21Graph .K13) := by
  constructor
  · intro hc
    obtain ⟨id, ⟨e⟩⟩ := p2_turan21_classification hG
    have hid : (survivor21Graph id).edgeFinset.card = 3 := by
      rw [← edgeFinset_card_eq_of_iso21 e, hc]
    rw [survivor21Graph_edge_card id] at hid
    cases id with
    | K13 => exact ⟨e⟩
    | empty | K2 | P3 | twoK2 => simp at hid
  · rintro ⟨e⟩
    rw [edgeFinset_card_eq_of_iso21 e, survivor21Graph_edge_card .K13]

/-! ### Section 3: Minimality (Pairwise Incomparability) of `ℱ_min^(21)` -/

/-- **Minimality of `ℱ_min^(21)`:** the `5` forbidden graphs `{3 K₂, P₃ ∪ K₂, P₄, K_{1,4}, K₃}`
are pairwise incomparable under non-induced subgraph containment (all `20` ordered pairs). -/
theorem f21_pairwise_incomparable :
    ¬ ContainsSubgraph graph3K2 graphP3K2 ∧
    ¬ ContainsSubgraph graph3K2 graphP4 ∧
    ¬ ContainsSubgraph graph3K2 graphK14 ∧
    ¬ ContainsSubgraph graph3K2 graphK3 ∧
    ¬ ContainsSubgraph graphP3K2 graph3K2 ∧
    ¬ ContainsSubgraph graphP3K2 graphP4 ∧
    ¬ ContainsSubgraph graphP3K2 graphK14 ∧
    ¬ ContainsSubgraph graphP3K2 graphK3 ∧
    ¬ ContainsSubgraph graphP4 graph3K2 ∧
    ¬ ContainsSubgraph graphP4 graphP3K2 ∧
    ¬ ContainsSubgraph graphP4 graphK14 ∧
    ¬ ContainsSubgraph graphP4 graphK3 ∧
    ¬ ContainsSubgraph graphK14 graph3K2 ∧
    ¬ ContainsSubgraph graphK14 graphP3K2 ∧
    ¬ ContainsSubgraph graphK14 graphP4 ∧
    ¬ ContainsSubgraph graphK14 graphK3 ∧
    ¬ ContainsSubgraph graphK3 graph3K2 ∧
    ¬ ContainsSubgraph graphK3 graphP3K2 ∧
    ¬ ContainsSubgraph graphK3 graphP4 ∧
    ¬ ContainsSubgraph graphK3 graphK14 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := f20_pairwise_incomparable
  refine ⟨h1, h2, h3, ?_, h4, h5, h6, ?_, h7, h8, h9, ?_, h10, h11, h12, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨f, _, hfa⟩
    exact (by decide : ∀ a b c : Fin 6, ¬ (graph3K2.Adj a b ∧ graph3K2.Adj a c ∧ graph3K2.Adj b c))
      (f 0) (f 1) (f 2) ⟨hfa 0 1 (by decide), hfa 0 2 (by decide), hfa 1 2 (by decide)⟩
  · rintro ⟨f, _, hfa⟩
    exact (by decide : ∀ a b c : Fin 5, ¬ (graphP3K2.Adj a b ∧ graphP3K2.Adj a c ∧ graphP3K2.Adj b c))
      (f 0) (f 1) (f 2) ⟨hfa 0 1 (by decide), hfa 0 2 (by decide), hfa 1 2 (by decide)⟩
  · rintro ⟨f, _, hfa⟩
    exact (by decide : ∀ a b c : Fin 4, ¬ (graphP4.Adj a b ∧ graphP4.Adj a c ∧ graphP4.Adj b c))
      (f 0) (f 1) (f 2) ⟨hfa 0 1 (by decide), hfa 0 2 (by decide), hfa 1 2 (by decide)⟩
  · rintro ⟨f, _, hfa⟩
    exact (by decide : ∀ a b c : Fin 5, ¬ (graphK14.Adj a b ∧ graphK14.Adj a c ∧ graphK14.Adj b c))
      (f 0) (f 1) (f 2) ⟨hfa 0 1 (by decide), hfa 0 2 (by decide), hfa 1 2 (by decide)⟩
  · rintro ⟨f, hfi, _⟩
    have := Fintype.card_le_of_injective f hfi; simp at this
  · rintro ⟨f, hfi, _⟩
    have := Fintype.card_le_of_injective f hfi; simp at this
  · rintro ⟨f, hfi, _⟩
    have := Fintype.card_le_of_injective f hfi; simp at this
  · rintro ⟨f, hfi, _⟩
    have := Fintype.card_le_of_injective f hfi; simp at this

/-! ### Section 4: Direct Wave-21 Reduction on `G_{L₂(3)}` (`l23PairGraph F`) -/

section L23PairGraphBridge21

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- **Combined Wave-21 Reduction on `G_{L₂(3)}`:**
If `l23PairGraph F` avoids `ℱ_min^(20)` and avoids `K₃`, then it avoids `ℱ_min^(21)`. -/
theorem l23PairGraph_avoidsF21_of_avoidsF20_and_k3 (F : InvolutionFrame G t)
    (h20 : AvoidsF20 (l23PairGraph F))
    (hnoK3 : ¬ ContainsSubgraph (l23PairGraph F) graphK3) :
    AvoidsF21 (l23PairGraph F) :=
  ⟨h20.1, h20.2.1, h20.2.2.1, h20.2.2.2, hnoK3⟩

/-- **Complete Wave-21 Triangle-Free Forest Bounds on `G_{L₂(3)}`:**
If `l23PairGraph F` avoids `ℱ_min^(18)`, avoids `K_{1,4}`, and avoids `K₃`, then it is a
triangle-free forest isomorphic to one of the `5` survivors `{∅, K₂, P₃, 2 K₂, K_{1,3}}`,
has at most `3` edges (so `t` stabilizes at most `3` induced `L₂(3)` subgraphs, with `3`
achieved uniquely by `K_{1,3}`), and has maximum degree at most `3`. -/
theorem l23PairGraph_bounds_of_avoidsF18_k14_k3 (F : InvolutionFrame G t)
    [DecidableRel (l23PairGraph F).Adj]
    (h18 : AvoidsF18 (l23PairGraph F))
    (hno14 : ¬ ContainsSubgraph (l23PairGraph F) graphK14)
    (hnoK3 : ¬ ContainsSubgraph (l23PairGraph F) graphK3) :
    (∃ id : Survivor21Id, Nonempty (l23PairGraph F ≃g survivor21Graph id)) ∧
    (∀ k : ℕ, ¬ HasCycle (l23PairGraph F) k) ∧
    (l23PairGraph F).edgeFinset.card ≤ 3 ∧
    (∀ v : Fin 7, (l23PairGraph F).degree v ≤ 3) := by
  have h21 := l23PairGraph_avoidsF21_of_avoidsF20_and_k3 F
    (l23PairGraph_avoidsF20_of_avoidsF18_and_k14 F h18 hno14) hnoK3
  exact ⟨p2_turan21_classification h21,
         (p2_turan21_triangle_free_forest h21).2.1,
         (p2_turan21_edge_le_three h21).1,
         p2_turan21_maxDeg_le_three h21⟩

end L23PairGraphBridge21

end P2Turan21

end Graphs.Conway99
