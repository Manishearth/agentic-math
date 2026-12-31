import Graphs.Conway99.G8915Profile

/-!
# Unconditional Impossibility of Induced `L₂(3) − e` (`g9[5309] = 0`) in Conway-99

This module formalizes the Wave-30 / `IDEAS.md` v3 zero-computer, zero-floating-point,
zero-symmetry theorem (`conway99_no_l23_minus_edge`):

**In ANY Conway-99 graph `G = srg(99, 14, 1, 2)` — with ZERO `#L₂(3) = 0` assumption and ZERO
automorphism-group assumption — NO `9`-vertex induced subgraph is isomorphic to `L₂(3) − e`
(the `3 × 3` rook's graph minus one edge, `g9[5309]`).**

Proof (`30 ≤ 29`, pure elementary `Finset` double-counting, standard axioms only):
1. Over `H ≅ l23MinusE = L₂(3) − {(0, 0), (0, 1)}`, every valid Conway-local `1`-vertex
   extension `S ⊆ Fin 9` satisfies both the pair codegree bound (`cn_H(u, v) + 1 ≤ λ/μ`) and
   the `λ = 1` triangle bound (`|N_H(u) ∩ S| ≤ 1` for all `u ∈ S`). The pair bound restricts
   `2`-element subsets to `P₇ = {{0,1},{0,2},{1,2},{1,3},{0,4},{1,6},{0,7}}`; the unique
   pair-valid triple `{0, 1, 2}` violates `λ = 1` at vertex `2` (`0, 1 ∈ N_H(2) ∩ {0, 1, 2}`),
   leaving exact `17` valid extensions (`1` empty, `9` singletons, `7` pairs, `0` of size `≥ 3`).
2. Each of the `7` pairs in `P₇` needs exact `1` outer common neighbor (`|P₇_set| = 7`),
   and summing `|S(w)| ∈ {0, 1, 2}` over all `90` outer vertices gives
   `92 + |W₀| = 90 + 7 ⇒ |W₀| = 5`.
3. For every `w ∈ W₀`, summing `μ = 2` over all `9` vertices of `H` yields
   `18 + |N(w) ∩ W₀| = 14 + |N(w) ∩ P₇_set| ⇒ |N(w) ∩ P₇_set| = 4 + |N(w) ∩ W₀| ≥ 4`.
4. Counting ordered distinct pairs `(p, q)` in `P₇_set` with common neighbor `w ∈ W₀`:
   - Lower bound: `∑_{w ∈ W₀} d(w)(d(w) − 1) ≥ 5 · (4 · 3) = 60` (`2 · 30`).
   - Upper bound: `∑_{p ≠ q ∈ P₇_set} |N(p) ∩ N(q) ∩ W₀| ≤ 42 · 2 − ∑_{p ≠ q} |S(p) ∩ S(q)| = 84 − 26 = 58` (`2 · 29`).
   Contradiction (`60 ≤ 58`)!

Immediate corollaries for `g8[915] = L₂(3) − v` (strengthening `G8915Profile.lean` without
requiring global `#L₂(3) = 0`):
- **`conway99_g8915_no_triple_attach`:** In ANY Conway-99 graph, NO outer vertex `w ∉ H` of an
  induced `H ≅ g8[915]` has `|N(w) ∩ H| = 3` (since a rim triple completes `insert w H ≅ L₂(3) − e`).
- **`conway99_g8915_unique_profile_of_no_local_l23`:** For EVERY induced `H ≅ g8[915]` that
  does not locally extend to an `L₂(3)` (`∀ w ∉ H, ¬ IsInducedL23 G (insert w H)` — even when
  `#L₂(3) > 0` elsewhere in `G`!), `|N(w) ∩ H| ≤ 2` for all `w ∉ H` and `G8915Profile1 H e`
  (`[40, 6, 32, 13]`) holds unconditionally.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: `l23MinusE = L₂(3) − {(0, 0), (0, 1)}` and Exact `17` Valid Extensions -/

section L23MinusEDefs

/-- Row-major coordinates of `Fin 9` in `Fin 3 × Fin 3`: `0=(0,0), 1=(0,1), ..., 8=(2,2)`. -/
def l23Pt (i : Fin 9) : Fin 3 × Fin 3 :=
  match i.val with
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (1, 0)
  | 4 => (1, 1)
  | 5 => (1, 2)
  | 6 => (2, 0)
  | 7 => (2, 1)
  | _ => (2, 2)

/-- The `9`-vertex, `17`-edge graph `L₂(3) − e` (`g9[5309]`), deleting edge `{(0, 0), (0, 1)}`
(`{0, 1}`) from the `3 × 3` rook's graph. -/
def l23MinusE : SimpleGraph (Fin 9) where
  Adj i j := i ≠ j ∧
    ((l23Pt i).1 = (l23Pt j).1 ∨ (l23Pt i).2 = (l23Pt j).2) ∧
    ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
  symm := ⟨fun _ _ ⟨hne, hrc, hnd⟩ =>
    ⟨hne.symm, hrc.imp Eq.symm Eq.symm,
      fun h => hnd (h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel l23MinusE.Adj := fun i j => by
  unfold l23MinusE; infer_instance

/-- The `7` valid `2`-vertex attachment pairs `P₇` of `l23MinusE`:
`{0,1}, {0,2}, {1,2}, {1,3}, {0,4}, {1,6}, {0,7}`. -/
def l23MinusEP7 (k : Fin 7) : Finset (Fin 9) :=
  match k.val with
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {1, 2}
  | 3 => {1, 3}
  | 4 => {0, 4}
  | 5 => {1, 6}
  | _ => {0, 7}

/-- Explicit endpoints of the `7` valid pairs in `P₇`. -/
private def l23MinusEP7Pair (k : Fin 7) : Fin 9 × Fin 9 :=
  match k.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (1, 2)
  | 3 => (1, 3)
  | 4 => (0, 4)
  | 5 => (1, 6)
  | _ => (0, 7)

/-- Strong Conway-local `1`-vertex extension validity for `S ⊆ Fin 9` on `l23MinusE`:
(1) every distinct pair `{u, v} ⊆ S` leaves room for an outer common neighbor (`cn_H + 1 ≤ λ/μ`),
and (2) every `u ∈ S` has at most `1` neighbor inside `S` (`λ = 1` on edge `(w, u)`). -/
def IsValidL23MinusEExt (S : Finset (Fin 9)) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
    (l23MinusE.neighborFinset u ∩ l23MinusE.neighborFinset v).card + 1 ≤
      if l23MinusE.Adj u v then 1 else 2) ∧
  (∀ u ∈ S, (l23MinusE.neighborFinset u ∩ S).card ≤ 1)

instance (S : Finset (Fin 9)) : Decidable (IsValidL23MinusEExt S) := by
  unfold IsValidL23MinusEExt; infer_instance

/-- All strong Conway-local `1`-vertex extensions of `l23MinusE` (`17` subsets of `Fin 9`). -/
def validL23MinusEExt17 : Finset (Finset (Fin 9)) :=
  Finset.univ.filter IsValidL23MinusEExt

private lemma l23MinusE_pair_valid_iff (u v : Fin 9) (huv : u ≠ v) :
    ((l23MinusE.neighborFinset u ∩ l23MinusE.neighborFinset v).card + 1 ≤
      if l23MinusE.Adj u v then 1 else 2) ↔
    ∃ k : Fin 7, ({u, v} : Finset (Fin 9)) = l23MinusEP7 k := by
  revert u v huv; decide

private lemma l23MinusE_no_pair_valid_triple (a b c : Fin 9)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (pab : ∃ k : Fin 7, ({a, b} : Finset (Fin 9)) = l23MinusEP7 k)
    (pac : ∃ k : Fin 7, ({a, c} : Finset (Fin 9)) = l23MinusEP7 k)
    (pbc : ∃ k : Fin 7, ({b, c} : Finset (Fin 9)) = l23MinusEP7 k) :
    ({a, b, c} : Finset (Fin 9)) = {0, 1, 2} := by
  revert a b c hab hac hbc pab pac pbc; decide

private lemma l23MinusE_isValid_iff (S : Finset (Fin 9)) :
    IsValidL23MinusEExt S ↔ S = ∅ ∨ (∃ u : Fin 9, S = {u}) ∨ (∃ k : Fin 7, S = l23MinusEP7 k) := by
  constructor
  · rintro ⟨hpair, hlam⟩
    by_cases h0 : S.card = 0
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    by_cases h1 : S.card = 1
    · exact Or.inr (Or.inl (Finset.card_eq_one.mp h1))
    by_cases h2 : S.card = 2
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
      have hv := (l23MinusE_pair_valid_iff u v huv).mp
        (hpair u (by simp) v (by simp) huv)
      exact Or.inr (Or.inr hv)
    · exfalso
      have hge3 : 2 < S.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hcard_er : 0 < ((S.erase a).erase b).card := by
        have h1' : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
        have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
        have h2' : ((S.erase a).erase b).card = (S.erase a).card - 1 := Finset.card_erase_of_mem hb'
        omega
      obtain ⟨c, hc_er⟩ := Finset.card_pos.mp hcard_er
      have hcb : c ≠ b := (Finset.mem_erase.mp hc_er).1
      have hc_er1 : c ∈ S.erase a := (Finset.mem_erase.mp hc_er).2
      have hca : c ≠ a := (Finset.mem_erase.mp hc_er1).1
      have hc : c ∈ S := (Finset.mem_erase.mp hc_er1).2
      have htri := l23MinusE_no_pair_valid_triple a b c hab hca.symm hcb.symm
        ((l23MinusE_pair_valid_iff a b hab).mp (hpair a ha b hb hab))
        ((l23MinusE_pair_valid_iff a c hca.symm).mp (hpair a ha c hc hca.symm))
        ((l23MinusE_pair_valid_iff b c hcb.symm).mp (hpair b hb c hc hcb.symm))
      have hsub012 : ({0, 1, 2} : Finset (Fin 9)) ⊆ S := by
        rw [← htri]; intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have h2S : (2 : Fin 9) ∈ S := hsub012 (by decide)
      have h01_sub : ({0, 1} : Finset (Fin 9)) ⊆ l23MinusE.neighborFinset 2 ∩ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨by decide, hsub012 (by decide)⟩
        · exact Finset.mem_inter.mpr ⟨by decide, hsub012 (by decide)⟩
      have hle := Finset.card_le_card h01_sub
      have h2le : (l23MinusE.neighborFinset 2 ∩ S).card ≤ 1 := hlam 2 h2S
      have hcard01 : ({0, 1} : Finset (Fin 9)).card = 2 := by decide
      omega
  · rintro (rfl | ⟨u, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
    · refine ⟨fun a ha b hb hab => ?_, fun a ha => ?_⟩
      · exfalso; exact hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)
      · calc (l23MinusE.neighborFinset a ∩ {u}).card
            ≤ ({u} : Finset (Fin 9)).card := Finset.card_le_card Finset.inter_subset_right
          _ = 1 := Finset.card_singleton u
    · revert k; decide

/-- **Exact `17` Strong Conway-Local `1`-Vertex Extensions of `L₂(3) − e`:**
`1` empty + `9` singletons + `7` pairs (`P₇`), and `0` extensions of cardinality `≥ 3`. -/
theorem l23MinusE_valid_ext_cards :
    validL23MinusEExt17.card = 17 ∧
    ∀ S ∈ validL23MinusEExt17, S.card ≤ 2 := by
  have heq : validL23MinusEExt17 =
      {∅} ∪ (Finset.univ.image (fun u : Fin 9 => ({u} : Finset (Fin 9)))) ∪
      (Finset.univ.image l23MinusEP7) := by
    ext S
    simp only [validL23MinusEExt17, Finset.mem_filter, Finset.mem_univ, true_and,
      l23MinusE_isValid_iff, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
    tauto
  have hcard_p7 : ∀ k : Fin 7, (l23MinusEP7 k).card = 2 := by decide
  have hinj_p7 : Function.Injective l23MinusEP7 := by intro a b h; revert a b h; decide
  have hd1 : Disjoint ({∅} : Finset (Finset (Fin 9)))
      (Finset.univ.image fun u : Fin 9 => ({u} : Finset (Fin 9))) := by
    refine Finset.disjoint_left.mpr fun S h1 h2 => ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
    exact (Finset.singleton_nonempty u).ne_empty (Finset.mem_singleton.mp h1)
  have hd2 : Disjoint ({∅} ∪ Finset.univ.image (fun u : Fin 9 => ({u} : Finset (Fin 9))))
      (Finset.univ.image l23MinusEP7) := by
    refine Finset.disjoint_left.mpr fun S h1 h2 => ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
    have h2c := hcard_p7 k
    rcases Finset.mem_union.mp h1 with h0 | h1'
    · rw [Finset.mem_singleton.mp h0] at h2c; simp at h2c
    · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h1'
      rw [← hu, Finset.card_singleton] at h2c; omega
  refine ⟨?_, ?_⟩
  · rw [heq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_singleton, Finset.card_image_of_injective _ Finset.singleton_injective,
      Finset.card_image_of_injective _ hinj_p7, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
  · intro S hS
    rcases (l23MinusE_isValid_iff S).mp (Finset.mem_filter.mp hS).2 with rfl | ⟨u, rfl⟩ | ⟨k, rfl⟩
    · simp
    · simp
    · rw [hcard_p7 k]

/-- Automorphisms of `g8[915]` mapping `{0, 1, 2}` to each of the `4` rim triples (local copy to
avoid modifying `G8915Profile.lean`). -/
private def g8915TripleAut (idx : Fin 4) : g8915 ≃g g8915 where
  toFun x := match idx.val, x.val with
    | 0, _ => x
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 5 | 1, 3 => 6 | 1, 4 => 7 | 1, 5 => 2 | 1, 6 => 3 | 1, _ => 4
    | 2, 0 => 2 | 2, 1 => 5 | 2, 2 => 0 | 2, 3 => 3 | 2, 4 => 6 | 2, 5 => 1 | 2, 6 => 4 | 2, _ => 7
    | _, 0 => 2 | _, 1 => 5 | _, 2 => 1 | _, 3 => 4 | _, 4 => 7 | _, 5 => 0 | _, 6 => 3 | _, _ => 6
  invFun x := match idx.val, x.val with
    | 0, _ => x
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 5 | 1, 3 => 6 | 1, 4 => 7 | 1, 5 => 2 | 1, 6 => 3 | 1, _ => 4
    | 2, 0 => 2 | 2, 1 => 5 | 2, 2 => 0 | 2, 3 => 3 | 2, 4 => 6 | 2, 5 => 1 | 2, 6 => 4 | 2, _ => 7
    | _, 0 => 5 | _, 1 => 2 | _, 2 => 0 | _, 3 => 6 | _, 4 => 3 | _, 5 => 1 | _, 6 => 7 | _, _ => 4
  left_inv x := by revert idx x; decide
  right_inv x := by revert idx x; decide
  map_rel_iff' := by intro a b; revert idx a b; decide

end L23MinusEDefs

/-! ### Section 2: Unconditional `30 ≤ 29` Refutation (`conway99_no_l23_minus_edge`) -/

section L23MinusETheory

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A `9`-vertex subset `H` of `V` induces `L₂(3) − e` (`g9[5309]`) in `G`. -/
def IsInducedL23MinusE (G : SimpleGraph V) (H : Finset V) : Prop :=
  Nonempty (l23MinusE ≃g G.induce (H : Set V))

/-- Pullback attachment subset `S(w) ⊆ Fin 9` of an outer vertex `w` onto `H ≅ l23MinusE`. -/
def attachSetL23E {H : Finset V} (e : l23MinusE ≃g G.induce (H : Set V)) (w : V) : Finset (Fin 9) :=
  Finset.univ.filter fun i : Fin 9 => G.Adj w (e i).1

/-- Outer vertices `w ∈ V \ H` with exact attachment subset `S ⊆ Fin 9` onto `H ≅ l23MinusE`. -/
def attachClassL23E (H : Finset V) (e : l23MinusE ≃g G.induce (H : Set V))
    (S : Finset (Fin 9)) : Finset V :=
  (Finset.univ \ H).filter fun w => attachSetL23E e w = S

/-- The `7`-vertex set `P₇(H)` of outer vertices with `|N(w) ∩ H| = 2`. -/
def l23MinusEP7Set (H : Finset V) (e : l23MinusE ≃g G.induce (H : Set V)) : Finset V :=
  (Finset.univ \ H).filter fun w => (attachSetL23E e w).card = 2

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma l23e_card_H {H : Finset V} (e : l23MinusE ≃g G.induce (H : Set V)) :
    H.card = 9 := by
  have h := Fintype.card_congr e.toEquiv
  rw [Fintype.card_fin] at h
  change 9 = Fintype.card H at h
  rw [Fintype.card_coe] at h
  exact h.symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma l23e_val_inj {H : Finset V} (e : l23MinusE ≃g G.induce (H : Set V)) :
    Function.Injective (fun i : Fin 9 => (e i).1) := fun _ _ h =>
  e.injective (Subtype.ext h)

private lemma l23e_card_attachSet {H : Finset V} (e : l23MinusE ≃g G.induce (H : Set V)) (w : V) :
    (attachSetL23E e w).card = (G.neighborFinset w ∩ H).card := by
  refine Finset.card_bij (fun i _ => (e i).1) ?_ (fun _ _ _ _ h => l23e_val_inj e h) ?_
  · intro i hi
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2, (e i).2⟩
  · intro x hx
    obtain ⟨hAdj, hxH⟩ := Finset.mem_inter.mp hx
    exact ⟨e.symm ⟨x, hxH⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hAdj⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨x, hxH⟩)⟩

private lemma l23e_card_H_nbhd {H : Finset V} (e : l23MinusE ≃g G.induce (H : Set V)) (i : Fin 9) :
    (G.neighborFinset (e i).1 ∩ H).card = (l23MinusE.neighborFinset i).card := by
  refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hadj, hxH⟩ := Finset.mem_inter.mp hx
    have h' : G.Adj (e i).1 (e (e.symm ⟨x, hxH⟩)).1 := by
      simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hadj
    exact (SimpleGraph.mem_neighborFinset l23MinusE _ _).mpr (e.map_rel_iff.mp h')
  · intro _ _ _ _ h; exact congrArg Subtype.val (e.symm.injective h)
  · intro j hj
    have hadj : G.Adj (e i).1 (e j).1 :=
      e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset l23MinusE _ _).mp hj)
    exact ⟨(e j).1, Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, (e j).2⟩, e.symm_apply_apply j⟩

private lemma l23e_card_H_cn {H : Finset V} (e : l23MinusE ≃g G.induce (H : Set V)) (i j : Fin 9) :
    (G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1 ∩ H).card =
      (l23MinusE.neighborFinset i ∩ l23MinusE.neighborFinset j).card := by
  refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
  · intro x hx
    obtain ⟨h12, hxH⟩ := Finset.mem_inter.mp hx
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h12
    have h1' : G.Adj (e i).1 (e (e.symm ⟨x, hxH⟩)).1 := by
      simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h1
    have h2' : G.Adj (e j).1 (e (e.symm ⟨x, hxH⟩)).1 := by
      simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h2
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset l23MinusE _ _).mpr (e.map_rel_iff.mp h1'),
       (SimpleGraph.mem_neighborFinset l23MinusE _ _).mpr (e.map_rel_iff.mp h2')⟩
  · intro _ _ _ _ h; exact congrArg Subtype.val (e.symm.injective h)
  · intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hk
    have h1' : G.Adj (e i).1 (e k).1 :=
      e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset l23MinusE _ _).mp h1)
    have h2' : G.Adj (e j).1 (e k).1 :=
      e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset l23MinusE _ _).mp h2)
    exact ⟨(e k).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h1',
       (SimpleGraph.mem_neighborFinset G _ _).mpr h2'⟩, (e k).2⟩, e.symm_apply_apply k⟩

/-- Every outer vertex `w ∉ H` of `H ≅ l23MinusE` in ANY Conway-99 graph has strong-valid
attachment set (`|S(w)| ≤ 2`, and `|S(w)| = 2 ⇒ S(w) ∈ P₇`). -/
theorem l23MinusE_attachSet_card_le_two (hG : IsConway99 G) {H : Finset V}
    (e : l23MinusE ≃g G.induce (H : Set V)) {w : V} (hw : w ∉ H) :
    attachSetL23E e w ∈ validL23MinusEExt17 ∧ (attachSetL23E e w).card ≤ 2 := by
  have hmem : attachSetL23E e w ∈ validL23MinusEExt17 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro u hu v hv huv
      have hwu : G.Adj w (e u).1 := (Finset.mem_filter.mp hu).2
      have hwv : G.Adj w (e v).1 := (Finset.mem_filter.mp hv).2
      have hne : (e u).1 ≠ (e v).1 := (l23e_val_inj e).ne huv
      have hsub : insert w (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1 ∩ H) ⊆
          G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxH
        · exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwu.symm,
             (SimpleGraph.mem_neighborFinset G _ _).mpr hwv.symm⟩
        · exact (Finset.mem_inter.mp hxH).1
      have hw_not : w ∉ G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1 ∩ H := fun h =>
        hw (Finset.mem_inter.mp h).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hw_not, l23e_card_H_cn e u v] at hle
      by_cases hadj : l23MinusE.Adj u v
      · simp only [hadj, ↓reduceIte]
        have hadjG : G.Adj (e u).1 (e v).1 := e.map_rel_iff.mpr hadj
        have h1 := hG.srg.adj_common hadjG
        omega
      · simp only [hadj, ↓reduceIte]
        have h2 := hG.srg.nonadj_common hne (mt e.map_rel_iff.mp hadj)
        omega
    · intro u hu
      have hwu : G.Adj w (e u).1 := (Finset.mem_filter.mp hu).2
      have hinj : (l23MinusE.neighborFinset u ∩ attachSetL23E e w).card ≤
          (G.neighborFinset w ∩ G.neighborFinset (e u).1).card := by
        refine Finset.card_le_card_of_injOn (fun i => (e i).1) ?_
          (fun _ _ _ _ h => l23e_val_inj e h)
        intro i hi
        obtain ⟨hni, hwi⟩ := Finset.mem_inter.mp hi
        exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hwi).2,
           (SimpleGraph.mem_neighborFinset G _ _).mpr
             (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset l23MinusE _ _).mp hni))⟩
      rw [hG.srg.adj_common hwu] at hinj
      exact hinj
  exact ⟨hmem, l23MinusE_valid_ext_cards.2 _ hmem⟩

/-- Exact outer counts around `H ≅ l23MinusE` in ANY Conway-99 graph:
`|P₇| = 7` (unique outer vertex per pair in `P₇`), `|W₀| = 5`, and every `w ∈ W₀` has
`|N(w) ∩ P₇| = 4 + |N(w) ∩ W₀| ≥ 4`. -/
theorem l23MinusE_outer_counts (hG : IsConway99 G) {H : Finset V}
    (e : l23MinusE ≃g G.induce (H : Set V)) :
    (∀ k : Fin 7, (attachClassL23E H e (l23MinusEP7 k)).card = 1) ∧
    (l23MinusEP7Set H e).card = 7 ∧
    (attachClassL23E H e ∅).card = 5 ∧
    ∀ w ∈ attachClassL23E H e ∅,
      (G.neighborFinset w ∩ l23MinusEP7Set H e).card =
        4 + (G.neighborFinset w ∩ attachClassL23E H e ∅).card := by
  -- 1. Each of the 7 pairs `l23MinusEP7 k` has exact cardinality `1`
  have hp7_card1 : ∀ k : Fin 7, (attachClassL23E H e (l23MinusEP7 k)).card = 1 := by
    intro k
    let u := (l23MinusEP7Pair k).1
    let v := (l23MinusEP7Pair k).2
    have hpair_eq : ({u, v} : Finset (Fin 9)) = l23MinusEP7 k := by revert k; decide
    have huv : u ≠ v := by revert k; decide
    have hcn_rem : (l23MinusE.neighborFinset u ∩ l23MinusE.neighborFinset v).card + 1 =
        if l23MinusE.Adj u v then 1 else 2 := by revert k; decide
    have hset_eq : attachClassL23E H e (l23MinusEP7 k) =
        (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) \ H := by
      ext w
      simp only [attachClassL23E, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm]
      constructor
      · rintro ⟨hwH, hS⟩
        have hu : u ∈ attachSetL23E e w := by rw [hS, ← hpair_eq]; simp
        have hv : v ∈ attachSetL23E e w := by rw [hS, ← hpair_eq]; simp
        exact ⟨⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩, hwH⟩
      · rintro ⟨⟨hwu, hwv⟩, hwH⟩
        refine ⟨hwH, ?_⟩
        have hle2 := (l23MinusE_attachSet_card_le_two hG e hwH).2
        have hsub : l23MinusEP7 k ⊆ attachSetL23E e w := by
          rw [← hpair_eq]; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩
        have hc2 : (l23MinusEP7 k).card = 2 := (by decide : ∀ j : Fin 7, (l23MinusEP7 j).card = 2) k
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    rw [hset_eq]
    have hsplit := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left : G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1 ∩ H ⊆
        G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1)
    have hsdiff : (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) \
        (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1 ∩ H) =
        (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) \ H := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hsdiff, l23e_card_H_cn e u v] at hsplit
    by_cases hadj : l23MinusE.Adj u v
    · simp only [hadj, ↓reduceIte] at hcn_rem
      have hadjG : G.Adj (e u).1 (e v).1 := e.map_rel_iff.mpr hadj
      rw [hG.srg.adj_common hadjG] at hsplit; omega
    · simp only [hadj, ↓reduceIte] at hcn_rem
      rw [hG.srg.nonadj_common ((l23e_val_inj e).ne huv) (mt e.map_rel_iff.mp hadj)] at hsplit
      omega
  -- 2. `l23MinusEP7Set H e` is the disjoint union of the `7` singleton pair classes, so `card = 7`
  have hp7_biUnion : l23MinusEP7Set H e =
      Finset.univ.biUnion fun k : Fin 7 => attachClassL23E H e (l23MinusEP7 k) := by
    ext w
    simp only [l23MinusEP7Set, attachClassL23E, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hwOut, hc2⟩
      have h17 := (l23MinusE_attachSet_card_le_two hG e (Finset.mem_sdiff.mp hwOut).2).1
      rcases (l23MinusE_isValid_iff _).mp (Finset.mem_filter.mp h17).2 with h0 | ⟨u, hu⟩ | ⟨k, hk⟩
      · rw [h0] at hc2; simp at hc2
      · rw [hu] at hc2; simp at hc2
      · exact ⟨k, hwOut, hk⟩
    · rintro ⟨k, hwOut, hk⟩
      have hc2 : (l23MinusEP7 k).card = 2 := (by decide : ∀ j : Fin 7, (l23MinusEP7 j).card = 2) k
      exact ⟨hwOut, hk ▸ hc2⟩
  have hp7_card7 : (l23MinusEP7Set H e).card = 7 := by
    rw [hp7_biUnion, Finset.card_biUnion]
    · simp [hp7_card1]
    · intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
      have heq : l23MinusEP7 k₁ = l23MinusEP7 k₂ :=
        (Finset.mem_filter.mp hw1).2.symm.trans (Finset.mem_filter.mp hw2).2
      exact hne ((by intro a b h; revert a b h; decide : Function.Injective l23MinusEP7) heq)
  -- 3. Double-count `∑_{w ∈ univ \ H} |S(w)| = 92` to obtain `|W₀| = 5`
  have houter90 : (Finset.univ \ H).card = 90 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
    rw [Finset.card_univ, hG.card_eq, l23e_card_H e] at h; omega
  have hsum_out : ∑ w ∈ Finset.univ \ H, (attachSetL23E e w).card = 92 := by
    have hswap : ∑ w ∈ Finset.univ \ H, (attachSetL23E e w).card =
        ∑ u : Fin 9, (G.neighborFinset (e u).1 \ H).card := by
      have h1 : ∀ w ∈ Finset.univ \ H,
          (attachSetL23E e w).card = ∑ u : Fin 9, if G.Adj w (e u).1 then 1 else 0 := fun w _ => by
        rw [← Finset.card_filter]; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset, G.adj_comm]
      exact and_comm
    rw [hswap]
    have hdeg : ∀ u : Fin 9, (G.neighborFinset (e u).1 \ H).card =
        14 - (l23MinusE.neighborFinset u).card := fun u => by
      have h := Finset.card_sdiff_add_card_eq_card
        (Finset.inter_subset_left : G.neighborFinset (e u).1 ∩ H ⊆ G.neighborFinset (e u).1)
      have hs : G.neighborFinset (e u).1 \ (G.neighborFinset (e u).1 ∩ H) =
          G.neighborFinset (e u).1 \ H := by ext x; simp
      rw [hs, l23e_card_H_nbhd e u, hG.srg.deg (e u).1] at h; omega
    rw [Finset.sum_congr rfl fun u _ => hdeg u]
    decide
  have hW0_card5 : (attachClassL23E H e ∅).card = 5 := by
    have hpt : ∀ w ∈ Finset.univ \ H,
        (attachSetL23E e w).card + (if (attachSetL23E e w).card = 0 then 1 else 0) =
          1 + (if (attachSetL23E e w).card = 2 then 1 else 0) := by
      intro w hw
      have h2 := (l23MinusE_attachSet_card_le_two hG e (Finset.mem_sdiff.mp hw).2).2
      interval_cases (attachSetL23E e w).card <;> simp
    have hsum := Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      ← Finset.card_filter] at hsum
    have hW0_flt : (Finset.univ \ H).filter (fun w => (attachSetL23E e w).card = 0) =
        attachClassL23E H e ∅ := by
      ext w; simp [attachClassL23E, Finset.card_eq_zero]
    rw [hsum_out, hW0_flt, houter90] at hsum
    change 92 + (attachClassL23E H e ∅).card = 90 + (l23MinusEP7Set H e).card at hsum
    omega
  -- 4. Pointwise `|N(w) ∩ P₇| = 4 + |N(w) ∩ W₀|` for every `w ∈ W₀`
  have hW0_pdeg : ∀ w ∈ attachClassL23E H e ∅,
      (G.neighborFinset w ∩ l23MinusEP7Set H e).card =
        4 + (G.neighborFinset w ∩ attachClassL23E H e ∅).card := by
    intro w hw
    have hwH : w ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
    have hwS : attachSetL23E e w = ∅ := (Finset.mem_filter.mp hw).2
    have hN_disj : ∀ v ∈ G.neighborFinset w, v ∉ H := by
      intro v hv hvH
      have hv_adj : G.Adj w v := (SimpleGraph.mem_neighborFinset G _ _).mp hv
      have hu : e.symm ⟨v, hvH⟩ ∈ attachSetL23E e w :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv_adj⟩
      rw [hwS] at hu; exact Finset.notMem_empty _ hu
    have hsum18 : ∑ v ∈ G.neighborFinset w, (attachSetL23E e v).card = 18 := by
      have h1 : ∀ v ∈ G.neighborFinset w,
          (attachSetL23E e v).card = ∑ u : Fin 9, if G.Adj v (e u).1 then 1 else 0 := fun v _ => by
        rw [← Finset.card_filter]; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have hu2 : ∀ u : Fin 9, (∑ v ∈ G.neighborFinset w, if G.Adj v (e u).1 then 1 else 0) = 2 := by
        intro u
        rw [← Finset.card_filter]
        have hflt : (G.neighborFinset w).filter (fun v => G.Adj v (e u).1) =
            G.neighborFinset w ∩ G.neighborFinset (e u).1 := by
          ext v; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
        rw [hflt]
        have hne : w ≠ (e u).1 := fun h => hwH (h ▸ (e u).2)
        have hnadj : ¬ G.Adj w (e u).1 := fun h => by
          have hm : u ∈ attachSetL23E e w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [hwS] at hm; exact Finset.notMem_empty _ hm
        exact hG.srg.nonadj_common hne hnadj
      rw [Finset.sum_congr rfl fun u _ => hu2 u]
      simp
    have hpt : ∀ v ∈ G.neighborFinset w,
        (attachSetL23E e v).card + (if (attachSetL23E e v).card = 0 then 1 else 0) =
          1 + (if (attachSetL23E e v).card = 2 then 1 else 0) := by
      intro v hv
      have h2 := (l23MinusE_attachSet_card_le_two hG e (hN_disj v hv)).2
      interval_cases (attachSetL23E e v).card <;> simp
    have hsum := Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      ← Finset.card_filter] at hsum
    have hW0_eq : (G.neighborFinset w).filter (fun v => (attachSetL23E e v).card = 0) =
        G.neighborFinset w ∩ attachClassL23E H e ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_inter, attachClassL23E, Finset.mem_sdiff,
        Finset.mem_univ, true_and, Finset.card_eq_zero]
      exact ⟨fun ⟨hv, h0⟩ => ⟨hv, hN_disj v hv, h0⟩, fun ⟨hv, _, h0⟩ => ⟨hv, h0⟩⟩
    have hP7_eq : (G.neighborFinset w).filter (fun v => (attachSetL23E e v).card = 2) =
        G.neighborFinset w ∩ l23MinusEP7Set H e := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_inter, l23MinusEP7Set, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨hv, h2⟩ => ⟨hv, hN_disj v hv, h2⟩, fun ⟨hv, _, h2⟩ => ⟨hv, h2⟩⟩
    rw [hsum18, hW0_eq, hP7_eq, hG.srg.deg w] at hsum
    omega
  exact ⟨hp7_card1, hp7_card7, hW0_card5, hW0_pdeg⟩

/-- **Landmark Theorem (`conway99_no_l23_minus_edge` — Unconditional `30 ≤ 29` Refutation):**
NO Conway-99 graph `srg(99, 14, 1, 2)` contains an induced subgraph isomorphic to `L₂(3) − e`
(`g9[5309]`). Requires ZERO `#L₂(3) = 0` assumption and ZERO automorphism-group assumption. -/
theorem conway99_no_l23_minus_edge (hG : IsConway99 G) :
    ∀ H : Finset V, ¬ IsInducedL23MinusE G H := by
  intro H ⟨e⟩
  obtain ⟨hp7_card1, hp7_card7, hW0_card5, hW0_pdeg⟩ := l23MinusE_outer_counts hG e
  let W0 := attachClassL23E H e ∅
  let P7 := l23MinusEP7Set H e
  -- 1. Lower bound: `∑_{w ∈ W0} d(w) * (d(w) - 1) ≥ 5 * 12 = 60`
  have hLB : 60 ≤ ∑ w ∈ W0,
      (G.neighborFinset w ∩ P7).card * ((G.neighborFinset w ∩ P7).card - 1) := by
    have h12 : ∀ w ∈ W0,
        12 ≤ (G.neighborFinset w ∩ P7).card * ((G.neighborFinset w ∩ P7).card - 1) := by
      intro w hw
      have hd : 4 ≤ (G.neighborFinset w ∩ P7).card := by
        change 4 ≤ (G.neighborFinset w ∩ l23MinusEP7Set H e).card
        have := hW0_pdeg w hw; omega
      have h1 : 3 ≤ (G.neighborFinset w ∩ P7).card - 1 := by omega
      exact Nat.mul_le_mul hd h1
    calc 60 = 5 * 12 := by norm_num
      _ = ∑ _w ∈ W0, 12 := by simp [W0, hW0_card5]
      _ ≤ ∑ w ∈ W0, (G.neighborFinset w ∩ P7).card * ((G.neighborFinset w ∩ P7).card - 1) :=
        Finset.sum_le_sum h12
  -- 2. Double-count swap: `∑_{w ∈ W0} d(w)(d(w) - 1) = ∑_{p ∈ P7} ∑_{q ∈ P7.erase p} |N(p) ∩ N(q) ∩ W0|`
  have hswap : ∑ w ∈ W0,
      (G.neighborFinset w ∩ P7).card * ((G.neighborFinset w ∩ P7).card - 1) =
      ∑ p ∈ P7, ∑ q ∈ P7.erase p, (G.neighborFinset p ∩ G.neighborFinset q ∩ W0).card := by
    have hLHS : ∀ w ∈ W0,
        (G.neighborFinset w ∩ P7).card * ((G.neighborFinset w ∩ P7).card - 1) =
        ∑ p ∈ P7, ∑ q ∈ P7.erase p, if G.Adj p w ∧ G.Adj q w then 1 else 0 := by
      intro w _
      have hinner : ∀ p ∈ P7,
          (∑ q ∈ P7.erase p, if G.Adj p w ∧ G.Adj q w then 1 else 0) =
          if p ∈ G.neighborFinset w ∩ P7 then ((G.neighborFinset w ∩ P7).card - 1) else 0 := by
        intro p hp
        by_cases hpw : G.Adj p w
        · have hpN : p ∈ G.neighborFinset w ∩ P7 :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hpw.symm, hp⟩
          simp only [hpw, hpN, true_and, ↓reduceIte, ← Finset.card_filter]
          have hflt : (P7.erase p).filter (fun q => G.Adj q w) =
              (G.neighborFinset w ∩ P7).erase p := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter,
              SimpleGraph.mem_neighborFinset, G.adj_comm]
            tauto
          rw [hflt, Finset.card_erase_of_mem hpN]
        · have hpN : p ∉ G.neighborFinset w ∩ P7 := fun h =>
            hpw ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp h).1).symm
          simp [hpw, hpN]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hflt : P7.filter (fun p => p ∈ G.neighborFinset w ∩ P7) = G.neighborFinset w ∩ P7 := by
        ext p; simp
      rw [hflt]
    rw [Finset.sum_congr rfl hLHS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    tauto
  -- 3. Upper bound: `∑_{p ≠ q ∈ P7} |N(p) ∩ N(q) ∩ W0| ≤ 84 - 26 = 58`
  have hcn_H_bij : ∀ p q : V,
      (G.neighborFinset p ∩ G.neighborFinset q ∩ H).card =
        (attachSetL23E e p ∩ attachSetL23E e q).card := fun p q => by
    refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_
      (fun _ _ _ _ h => congrArg Subtype.val (e.symm.injective h)) ?_
    · intro x hx
      obtain ⟨h12, hxH⟩ := Finset.mem_inter.mp hx
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h12
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h2⟩⟩
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hi
      exact ⟨(e i).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp h1).2,
         (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp h2).2⟩,
        (e i).2⟩, e.symm_apply_apply i⟩
  have hpair_le : ∀ p ∈ P7, ∀ q ∈ P7.erase p,
      (G.neighborFinset p ∩ G.neighborFinset q ∩ W0).card +
        (attachSetL23E e p ∩ attachSetL23E e q).card ≤ 2 := by
    intro p _ q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hdisj : Disjoint (G.neighborFinset p ∩ G.neighborFinset q ∩ W0)
        (G.neighborFinset p ∩ G.neighborFinset q ∩ H) := by
      refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hw1).2).1).2
        (Finset.mem_inter.mp hw2).2
    have hsub : (G.neighborFinset p ∩ G.neighborFinset q ∩ W0) ∪
        (G.neighborFinset p ∩ G.neighborFinset q ∩ H) ⊆
        G.neighborFinset p ∩ G.neighborFinset q :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcn_H_bij p q] at hle
    by_cases hadj : G.Adj p q
    · rw [hG.srg.adj_common hadj] at hle; omega
    · rw [hG.srg.nonadj_common hqp.symm hadj] at hle; omega
  have hsum_le84 :
      (∑ p ∈ P7, ∑ q ∈ P7.erase p, (G.neighborFinset p ∩ G.neighborFinset q ∩ W0).card) +
      (∑ p ∈ P7, ∑ q ∈ P7.erase p, (attachSetL23E e p ∩ attachSetL23E e q).card) ≤ 84 := by
    have h1 : ∑ p ∈ P7, ∑ q ∈ P7.erase p,
        ((G.neighborFinset p ∩ G.neighborFinset q ∩ W0).card +
          (attachSetL23E e p ∩ attachSetL23E e q).card) ≤
        ∑ p ∈ P7, ∑ _q ∈ P7.erase p, 2 :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair_le p hp q hq
    simp only [Finset.sum_add_distrib] at h1
    have h84 : ∑ p ∈ P7, ∑ _q ∈ P7.erase p, 2 = 84 := by
      have hrow' : ∀ p ∈ P7, ∑ _q ∈ P7.erase p, 2 = 12 := fun p hp => by
        rw [Finset.sum_const, Finset.card_erase_of_mem hp, smul_eq_mul]
        have : P7.card = 7 := hp7_card7
        omega
      rw [Finset.sum_congr rfl hrow', Finset.sum_const, smul_eq_mul]
      have : P7.card = 7 := hp7_card7
      omega
    omega
  -- Compute exact `∑_{p ≠ q ∈ P7} |S(p) ∩ S(q)| = 26` by bijection with `Fin 7`
  have hsum_H26 : ∑ p ∈ P7, ∑ q ∈ P7.erase p, (attachSetL23E e p ∩ attachSetL23E e q).card = 26 := by
    let rep : Fin 7 → V := fun k => (Finset.card_eq_one.mp (hp7_card1 k)).choose
    have hrep_eq : ∀ k : Fin 7, attachClassL23E H e (l23MinusEP7 k) = {rep k} := fun k =>
      (Finset.card_eq_one.mp (hp7_card1 k)).choose_spec
    have hrep_mem : ∀ k : Fin 7, rep k ∈ P7 := fun k => by
      have hm : rep k ∈ attachClassL23E H e (l23MinusEP7 k) := by rw [hrep_eq k]; simp
      have hc2 : (l23MinusEP7 k).card = 2 := (by decide : ∀ j : Fin 7, (l23MinusEP7 j).card = 2) k
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.symm ▸ hc2⟩
    have hrep_att : ∀ k : Fin 7, attachSetL23E e (rep k) = l23MinusEP7 k := fun k =>
      (Finset.mem_filter.mp (by rw [hrep_eq k]; simp : rep k ∈ attachClassL23E H e (l23MinusEP7 k))).2
    have hrep_inj : Function.Injective rep := by
      intro k₁ k₂ h
      have hS : l23MinusEP7 k₁ = l23MinusEP7 k₂ := by rw [← hrep_att k₁, ← hrep_att k₂, h]
      exact (by intro a b h; revert a b h; decide : Function.Injective l23MinusEP7) hS
    have hP7_img : P7 = Finset.univ.image rep := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact hrep_mem k
      · rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_fin]
        exact hp7_card7.le
    rw [hP7_img, Finset.sum_image (fun _ _ _ _ h => hrep_inj h)]
    have hrow : ∀ k : Fin 7,
        ∑ q ∈ (Finset.univ.image rep).erase (rep k),
          (attachSetL23E e (rep k) ∩ attachSetL23E e q).card =
        ∑ j ∈ (Finset.univ : Finset (Fin 7)).erase k,
          (l23MinusEP7 k ∩ l23MinusEP7 j).card := by
      intro k
      have her : (Finset.univ.image rep).erase (rep k) = ((Finset.univ : Finset (Fin 7)).erase k).image rep := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
        constructor
        · rintro ⟨hne, j, rfl⟩; exact ⟨j, fun hjk => hne (by rw [hjk]), rfl⟩
        · rintro ⟨j, hjk, rfl⟩; exact ⟨hrep_inj.ne hjk, j, rfl⟩
      rw [her, Finset.sum_image (fun _ _ _ _ h => hrep_inj h)]
      refine Finset.sum_congr rfl fun j _ => by rw [hrep_att k, hrep_att j]
    rw [Finset.sum_congr rfl fun k _ => hrow k]
    decide
  omega

/-! ### Section 3: Immediate Corollaries for `g8[915] = L₂(3) − v` (No Global `#L₂(3) = 0` Needed!) -/

omit [Fintype V] in
/-- Any outer vertex `w ∉ H` attached to `{0, 1, 2}` on `H ≅ g8[915]` completes `insert w H`
to an induced `L₂(3) − e` (`l23MinusE`). -/
private lemma g8915_triple012_gives_inducedL23MinusE {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) {w : V} (hw : w ∉ H)
    (h012 : attachSet e w = {0, 1, 2}) :
    IsInducedL23MinusE G (insert w H) := by
  let mp : Fin 9 → Option (Fin 8) := fun k =>
    match k.val with
    | 0 => none | 1 => some 5 | 2 => some 2 | 3 => some 0 | 4 => some 6
    | 5 => some 3 | 6 => some 1 | 7 => some 7 | _ => some 4
  let invG8 : Fin 8 → Fin 9 := fun i =>
    match i.val with
    | 0 => 3 | 1 => 6 | 2 => 2 | 3 => 5 | 4 => 8 | 5 => 1 | 6 => 4 | _ => 7
  have hmp0 : mp 0 = none := rfl
  have hmp_inv : ∀ i : Fin 8, mp (invG8 i) = some i := by decide
  have hinv_mp : ∀ k : Fin 9, ∀ i : Fin 8, mp k = some i → invG8 i = k := by decide
  have hmp_none : ∀ k : Fin 9, mp k = none ↔ k = 0 := by decide
  have h0_adj : ∀ i : Fin 8, l23MinusE.Adj 0 (invG8 i) ↔ i ∈ ({0, 1, 2} : Finset (Fin 8)) := by decide
  have hij_adj : ∀ i j : Fin 8, l23MinusE.Adj (invG8 i) (invG8 j) ↔ g8915.Adj i j := by decide
  let toF : Fin 9 → ↥((insert w H : Finset V) : Set V) := fun k =>
    match mp k with
    | none => ⟨w, Finset.mem_insert_self w H⟩
    | some i => ⟨(e i).1, Finset.mem_insert_of_mem (e i).2⟩
  let invF : ↥((insert w H : Finset V) : Set V) → Fin 9 := fun x =>
    if hx : x.1 = w then 0
    else invG8 (e.symm ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩)
  have hto0 : toF 0 = ⟨w, Finset.mem_insert_self w H⟩ := by dsimp only [toF]; rw [hmp0]
  have hto_i : ∀ i : Fin 8, toF (invG8 i) = ⟨(e i).1, Finset.mem_insert_of_mem (e i).2⟩ := fun i => by
    dsimp only [toF]; rw [hmp_inv i]
  have hw_adj : ∀ i : Fin 8, G.Adj w (e i).1 ↔ i ∈ ({0, 1, 2} : Finset (Fin 8)) := fun i => by
    have h1 : i ∈ attachSet e w ↔ G.Adj w (e i).1 := by simp [attachSet]
    rw [← h1, h012]
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun k => by
      cases hk : mp k with
      | none =>
        have hk0 : k = 0 := (hmp_none k).mp hk
        subst hk0; rw [hto0]; simp [invF]
      | some i =>
        have hne : (e i).1 ≠ w := fun h => hw (h ▸ (e i).2)
        have h1 : toF k = ⟨(e i).1, Finset.mem_insert_of_mem (e i).2⟩ := by dsimp only [toF]; rw [hk]
        rw [h1]; dsimp only [invF]; simp only [hne, ↓reduceDIte]
        rw [e.symm_apply_apply]; exact hinv_mp k i hk
    right_inv := fun ⟨x, hx⟩ => by
      by_cases hxw : x = w
      · subst hxw
        have hi : invF ⟨x, hx⟩ = 0 := by dsimp only [invF]; simp
        rw [hi, hto0]
      · have hxH : x ∈ H := (Finset.mem_insert.mp hx).resolve_left hxw
        have hi : invF ⟨x, hx⟩ = invG8 (e.symm ⟨x, hxH⟩) := by
          dsimp only [invF]; simp only [hxw, ↓reduceDIte]
        rw [hi, hto_i]
        exact Subtype.ext (congrArg (Subtype.val : ↥(H : Set V) → V) (e.apply_symm_apply ⟨x, hxH⟩))
    map_rel_iff' := by
      intro a b
      cases ha : mp a with
      | none =>
        have ha0 : a = 0 := (hmp_none a).mp ha; subst ha0
        cases hb : mp b with
        | none =>
          have hb0 : b = 0 := (hmp_none b).mp hb; subst hb0; simp
        | some j =>
          have hbj : invG8 j = b := hinv_mp b j hb; subst hbj
          change G.Adj (toF 0).1 (toF (invG8 j)).1 ↔ l23MinusE.Adj 0 (invG8 j)
          rw [hto0, hto_i j, hw_adj j, h0_adj j]
      | some i =>
        have hai : invG8 i = a := hinv_mp a i ha; subst hai
        cases hb : mp b with
        | none =>
          have hb0 : b = 0 := (hmp_none b).mp hb; subst hb0
          change G.Adj (toF (invG8 i)).1 (toF 0).1 ↔ l23MinusE.Adj (invG8 i) 0
          rw [hto_i i, hto0, G.adj_comm, hw_adj i, l23MinusE.adj_comm, h0_adj i]
        | some j =>
          have hbj : invG8 j = b := hinv_mp b j hb; subst hbj
          change G.Adj (toF (invG8 i)).1 (toF (invG8 j)).1 ↔ l23MinusE.Adj (invG8 i) (invG8 j)
          rw [hto_i i, hto_i j]
          have heij : G.Adj (e i).1 (e j).1 ↔ g8915.Adj i j := e.map_rel_iff
          change G.Adj (e i).1 (e j).1 ↔ l23MinusE.Adj (invG8 i) (invG8 j)
          rw [heij, hij_adj i j]
  }⟩

/-- **Unconditional No-Triple Corollary (`conway99_g8915_no_triple_attach`):**
In ANY Conway-99 graph (even when `#L₂(3) > 0`!), NO outer vertex `w ∉ H` of an induced
`H ≅ g8[915]` has `|N(w) ∩ H| = 3`. -/
theorem conway99_g8915_no_triple_attach (hG : IsConway99 G) {H : Finset V}
    (hH : IsInducedG8915 G H) :
    ∀ w : V, w ∉ H → (G.neighborFinset w ∩ H).card ≠ 3 := by
  obtain ⟨e⟩ := hH
  intro w hw h3
  have h20 := g8915_attachSet_mem_valid20 hG e hw
  have hcard_att : (attachSet e w).card = 3 := by
    have hbij : (attachSet e w).card = (G.neighborFinset w ∩ H).card := by
      refine Finset.card_bij (fun i _ => (e i).1) ?_
        (fun _ _ _ _ h => e.injective (Subtype.ext h)) ?_
      · intro i hi
        exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2, (e i).2⟩
      · intro x hx
        obtain ⟨hadj, hxH⟩ := Finset.mem_inter.mp hx
        exact ⟨e.symm ⟨x, hxH⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hadj⟩,
          congrArg Subtype.val (e.apply_symm_apply ⟨x, hxH⟩)⟩
    rw [hbij, h3]
  have hsub_rim : attachSet e w ⊆ g8915Rim := by
    have hvalid := (Finset.mem_filter.mp h20).2
    have hpair : ∀ a b : Fin 8, a ≠ b →
        ((g8915.neighborFinset a ∩ g8915.neighborFinset b).card + 1 ≤
          if g8915.Adj a b then 1 else 2) → a ∈ g8915Rim ∧ b ∈ g8915Rim := by decide
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (attachSet e w).card)
    intro x hx
    by_cases hxa : x = a
    · subst hxa; exact (hpair x b hab (hvalid x hx b hb hab)).1
    · exact (hpair x a hxa (hvalid x hx a ha hxa)).1
  have htri : attachSet e w = {0, 1, 2} ∨ attachSet e w = {0, 1, 5} ∨
      attachSet e w = {0, 2, 5} ∨ attachSet e w = {1, 2, 5} := by
    have hrem : (g8915Rim \ attachSet e w).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card hsub_rim
      have h4 : g8915Rim.card = 4 := by decide
      omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hrem
    have hxRim : x ∈ g8915Rim := (Finset.mem_sdiff.mp (by rw [hx_eq]; simp : x ∈ g8915Rim \ attachSet e w)).1
    have hAtt_eq : attachSet e w = g8915Rim.erase x := by
      ext y
      simp only [Finset.mem_erase]
      constructor
      · intro hy
        refine ⟨fun hyx => ?_, hsub_rim hy⟩
        have hm : y ∈ g8915Rim \ attachSet e w := by rw [hx_eq, hyx]; simp
        exact (Finset.mem_sdiff.mp hm).2 hy
      · rintro ⟨hyx, hyR⟩
        by_contra hny
        have hm : y ∈ g8915Rim \ attachSet e w := Finset.mem_sdiff.mpr ⟨hyR, hny⟩
        rw [hx_eq, Finset.mem_singleton] at hm
        exact hyx hm
    rw [hAtt_eq]
    have hx_cases : x = 5 ∨ x = 2 ∨ x = 1 ∨ x = 0 := by
      simp only [g8915Rim, Finset.mem_insert, Finset.mem_singleton] at hxRim; tauto
    rcases hx_cases with rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inr (Or.inl (by decide)))
    · exact Or.inr (Or.inr (Or.inr (by decide)))
  have hatt_comp : ∀ (idx : Fin 4) (S : Finset (Fin 8)),
      attachSet e w = S.image (g8915TripleAut idx) →
      attachSet ((g8915TripleAut idx).trans e) w = S := fun idx S hS => by
    ext i
    simp only [attachSet, Finset.mem_filter, Finset.mem_univ, true_and]
    change G.Adj w (e (g8915TripleAut idx i)).1 ↔ i ∈ S
    have h1 : g8915TripleAut idx i ∈ attachSet e w ↔ G.Adj w (e (g8915TripleAut idx i)).1 := by
      simp [attachSet]
    rw [← h1, hS, Finset.mem_image]
    exact ⟨fun ⟨j, hj, hij⟩ => (g8915TripleAut idx).injective hij ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  rcases htri with h | h | h | h
  · exact conway99_no_l23_minus_edge hG (insert w H)
      (g8915_triple012_gives_inducedL23MinusE e hw h)
  · exact conway99_no_l23_minus_edge hG (insert w H)
      (g8915_triple012_gives_inducedL23MinusE ((g8915TripleAut 1).trans e) hw
        (hatt_comp 1 {0, 1, 2} (h.trans (by decide))))
  · exact conway99_no_l23_minus_edge hG (insert w H)
      (g8915_triple012_gives_inducedL23MinusE ((g8915TripleAut 2).trans e) hw
        (hatt_comp 2 {0, 1, 2} (h.trans (by decide))))
  · exact conway99_no_l23_minus_edge hG (insert w H)
      (g8915_triple012_gives_inducedL23MinusE ((g8915TripleAut 3).trans e) hw
        (hatt_comp 3 {0, 1, 2} (h.trans (by decide))))

/-- **Local-No-`L₂(3)` Unique Profile Corollary (`conway99_g8915_unique_profile_of_no_local_l23`):**
In ANY Conway-99 graph (even if `#L₂(3) > 0` elsewhere in `G`!), every induced `H ≅ g8[915]`
that does NOT locally extend to an `L₂(3)` (`∀ w ∉ H, ¬ IsInducedL23 G (insert w H)`) satisfies:
1. `|N(w) ∩ H| ≤ 2` for every outer vertex `w ∉ H`, and
2. Exact unique outer-vertex profile `G8915Profile1 H e` (`[40, 6, 32, 13]`). -/
theorem conway99_g8915_unique_profile_of_no_local_l23 (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H)) :
    (∀ w : V, w ∉ H → (G.neighborFinset w ∩ H).card ≤ 2) ∧ G8915Profile1 H e := by
  have hcard_att : ∀ w : V, (attachSet e w).card = (G.neighborFinset w ∩ H).card := fun w => by
    refine Finset.card_bij (fun i _ => (e i).1) ?_
      (fun _ _ _ _ h => e.injective (Subtype.ext h)) ?_
    · intro i hi
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2, (e i).2⟩
    · intro x hx
      obtain ⟨hadj, hxH⟩ := Finset.mem_inter.mp hx
      exact ⟨e.symm ⟨x, hxH⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hadj⟩,
        congrArg Subtype.val (e.apply_symm_apply ⟨x, hxH⟩)⟩
  have hsub_rim : ∀ {w : V}, w ∉ H → 2 ≤ (attachSet e w).card → attachSet e w ⊆ g8915Rim := by
    intro w hw hge2
    have hvalid := (Finset.mem_filter.mp (g8915_attachSet_mem_valid20 hG e hw)).2
    have hpair : ∀ a b : Fin 8, a ≠ b →
        ((g8915.neighborFinset a ∩ g8915.neighborFinset b).card + 1 ≤
          if g8915.Adj a b then 1 else 2) → a ∈ g8915Rim ∧ b ∈ g8915Rim := by decide
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (attachSet e w).card)
    intro x hx
    by_cases hxa : x = a
    · subst hxa; exact (hpair x b hab (hvalid x hx b hb hab)).1
    · exact (hpair x a hxa (hvalid x hx a ha hxa)).1
  have hle2_att : ∀ w : V, w ∉ H → (attachSet e w).card ≤ 2 := by
    intro w hw
    by_contra hgt
    have hne3 : (attachSet e w).card ≠ 3 := by
      rw [hcard_att w]; exact conway99_g8915_no_triple_attach hG ⟨e⟩ w hw
    have hsub := hsub_rim hw (by omega)
    have hle4 : (attachSet e w).card ≤ 4 :=
      (Finset.card_le_card hsub).trans (by decide : g8915Rim.card ≤ 4)
    have h4 : (attachSet e w).card = 4 := by omega
    have hRim : attachSet e w = g8915Rim :=
      Finset.eq_of_subset_of_card_le hsub (by rw [h4]; decide)
    exact hNoLocalL23 w hw (g8915_rim_attach_gives_inducedL23 e hw hRim)
  have hle2 : ∀ w : V, w ∉ H → (G.neighborFinset w ∩ H).card ≤ 2 := fun w hw => by
    rw [← hcard_att w]; exact hle2_att w hw
  -- Now deduce all 19 class cardinalities of `G8915Profile1 H e` directly (zero triples!)
  have htri_zero : ∀ S : Finset (Fin 8), S.card = 3 → (attachClass H e S).card = 0 := fun S h3 => by
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
    have hle := hle2_att w (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
    rw [(Finset.mem_filter.mp hw).2, h3] at hle; omega
  have hH_card : H.card = 8 := by
    have h := Fintype.card_congr e.toEquiv
    rw [Fintype.card_fin] at h; change 8 = Fintype.card H at h
    rw [Fintype.card_coe] at h; exact h.symm
  have hH_nbhd : ∀ i : Fin 8, (G.neighborFinset (e i).1 ∩ H).card = (g8915.neighborFinset i).card := by
    intro i
    refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_
      (fun _ _ _ _ h => congrArg Subtype.val (e.symm.injective h)) ?_
    · intro x hx
      obtain ⟨hadj, hxH⟩ := Finset.mem_inter.mp hx
      exact (SimpleGraph.mem_neighborFinset g8915 _ _).mpr
        (e.map_rel_iff.mp (by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hadj))
    · intro j hj
      exact ⟨(e j).1, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
          (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g8915 _ _).mp hj)),
         (e j).2⟩, e.symm_apply_apply j⟩
  have hH_cn : ∀ i j : Fin 8, (G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1 ∩ H).card =
      (g8915.neighborFinset i ∩ g8915.neighborFinset j).card := by
    intro i j
    refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_
      (fun _ _ _ _ h => congrArg Subtype.val (e.symm.injective h)) ?_
    · intro x hx
      obtain ⟨h12, hxH⟩ := Finset.mem_inter.mp hx
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h12
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset g8915 _ _).mpr
           (e.map_rel_iff.mp (by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h1)),
         (SimpleGraph.mem_neighborFinset g8915 _ _).mpr
           (e.map_rel_iff.mp (by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h2))⟩
    · intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hk
      exact ⟨(e k).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
           (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g8915 _ _).mp h1)),
         (SimpleGraph.mem_neighborFinset G _ _).mpr
           (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g8915 _ _).mp h2))⟩,
        (e k).2⟩, e.symm_apply_apply k⟩
  have hpair_card1 : ∀ u v : Fin 8, u ∈ g8915Rim → v ∈ g8915Rim → u ≠ v →
      (attachClass H e {u, v}).card = 1 := by
    intro u v hu hv huv
    have hEq : attachClass H e {u, v} =
        (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) \ H := by
      ext w
      simp only [attachClass, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm]
      constructor
      · rintro ⟨hwH, hS⟩
        have h1 : u ∈ attachSet e w := by rw [hS]; simp
        have h2 : v ∈ attachSet e w := by rw [hS]; simp
        exact ⟨⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩, hwH⟩
      · rintro ⟨⟨hwu, hwv⟩, hwH⟩
        refine ⟨hwH, ?_⟩
        have hle := hle2_att w hwH
        have hsub : ({u, v} : Finset (Fin 8)) ⊆ attachSet e w := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv]; exact hle)).symm
    rw [hEq]
    have hsplit := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left : G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1 ∩ H ⊆
        G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1)
    have hs : (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) \
        (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1 ∩ H) =
        (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) \ H := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hs, hH_cn u v] at hsplit
    have hcn : ∀ a b : Fin 8, a ∈ g8915Rim → b ∈ g8915Rim → a ≠ b →
        (g8915.neighborFinset a ∩ g8915.neighborFinset b).card + 1 =
          if g8915.Adj a b then 1 else 2 := by decide
    have hcr := hcn u v hu hv huv
    by_cases hadj : g8915.Adj u v
    · simp only [hadj, ↓reduceIte] at hcr
      have hadjG : G.Adj (e u).1 (e v).1 := e.map_rel_iff.mpr hadj
      rw [hG.srg.adj_common hadjG] at hsplit; omega
    · simp only [hadj, ↓reduceIte] at hcr
      have hne : (e u).1 ≠ (e v).1 := fun h => huv (e.injective (Subtype.ext h))
      rw [hG.srg.nonadj_common hne (mt e.map_rel_iff.mp hadj)] at hsplit; omega
  have hout_nbhd : ∀ i : Fin 8,
      (G.neighborFinset (e i).1 \ H).card = 14 - (g8915.neighborFinset i).card := fun i => by
    have h := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left : G.neighborFinset (e i).1 ∩ H ⊆ G.neighborFinset (e i).1)
    have hs : G.neighborFinset (e i).1 \ (G.neighborFinset (e i).1 ∩ H) =
        G.neighborFinset (e i).1 \ H := by ext x; simp
    rw [hs, hH_nbhd i, hG.srg.deg (e i).1] at h; omega
  have hcore_card10 : ∀ c : Fin 8, c ∈ g8915Core → (attachClass H e {c}).card = 10 := by
    intro c hc
    have hnotRim : c ∉ g8915Rim :=
      (by decide : ∀ x : Fin 8, x ∈ g8915Core → x ∉ g8915Rim) c hc
    have hEq : attachClass H e {c} = G.neighborFinset (e c).1 \ H := by
      ext w
      simp only [attachClass, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset, G.adj_comm]
      constructor
      · rintro ⟨hwH, hS⟩
        have hm : c ∈ attachSet e w := by rw [hS]; simp
        exact ⟨(Finset.mem_filter.mp hm).2, hwH⟩
      · rintro ⟨hwc, hwH⟩
        refine ⟨hwH, ?_⟩
        have hm : c ∈ attachSet e w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc⟩
        have hle1 : (attachSet e w).card ≤ 1 := by
          by_contra hgt
          exact hnotRim (hsub_rim hwH (by omega) hm)
        exact (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr hm) (by rw [Finset.card_singleton]; exact hle1)).symm
    rw [hEq, hout_nbhd c]
    have hd4 : (g8915.neighborFinset c).card = 4 :=
      (by decide : ∀ x : Fin 8, x ∈ g8915Core → (g8915.neighborFinset x).card = 4) c hc
    omega
  have hrim_card8 : ∀ u a b c : Fin 8, g8915Rim = {u, a, b, c} →
      a ≠ b → a ≠ c → b ≠ c → u ≠ a → u ≠ b → u ≠ c → (attachClass H e {u}).card = 8 := by
    intro u a b c hR hab hac hbc hua hub huc
    have huR : u ∈ g8915Rim := by rw [hR]; simp
    have haR : a ∈ g8915Rim := by rw [hR]; simp
    have hbR : b ∈ g8915Rim := by rw [hR]; simp
    have hcR : c ∈ g8915Rim := by rw [hR]; simp
    have hunion : G.neighborFinset (e u).1 \ H =
        attachClass H e {u} ∪ attachClass H e {u, a} ∪
        attachClass H e {u, b} ∪ attachClass H e {u, c} := by
      ext w
      simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_union,
        attachClass, Finset.mem_filter, Finset.mem_univ, true_and, G.adj_comm]
      constructor
      · rintro ⟨hwu, hwH⟩
        have hm : u ∈ attachSet e w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩
        have hle := hle2_att w hwH
        by_cases h1 : (attachSet e w).card = 1
        · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
          rw [hx, Finset.mem_singleton] at hm; subst hm
          exact Or.inl (Or.inl (Or.inl ⟨hwH, hx⟩))
        · have hpos : 1 ≤ (attachSet e w).card := Finset.card_pos.mpr ⟨u, hm⟩
          have h2 : (attachSet e w).card = 2 := by omega
          obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp h2
          have hsub := hsub_rim hwH (by omega)
          rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hm
          have hother : ∃ z : Fin 8, z ≠ u ∧ attachSet e w = {u, z} ∧ z ∈ g8915Rim := by
            rcases hm with hm1 | hm2
            · subst hm1; exact ⟨y, hxy.symm, hEq, hsub (by rw [hEq]; simp)⟩
            · subst hm2; exact ⟨x, hxy, hEq.trans (Finset.pair_comm x u), hsub (by rw [hEq]; simp)⟩
          obtain ⟨z, hzu, hSz, hzR⟩ := hother
          rw [hR] at hzR; simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
          rcases hzR with rfl | rfl | rfl | rfl
          · exact (hzu rfl).elim
          · exact Or.inl (Or.inl (Or.inr ⟨hwH, hSz⟩))
          · exact Or.inl (Or.inr ⟨hwH, hSz⟩)
          · exact Or.inr ⟨hwH, hSz⟩
      · rintro (((⟨hwH, hS⟩ | ⟨hwH, hS⟩) | ⟨hwH, hS⟩) | ⟨hwH, hS⟩)
        all_goals exact ⟨(Finset.mem_filter.mp (by rw [hS]; simp : u ∈ attachSet e w)).2, hwH⟩
    have hdisj : ∀ S₁ S₂ : Finset (Fin 8), S₁ ≠ S₂ →
        Disjoint (attachClass H e S₁) (attachClass H e S₂) := fun S₁ S₂ hne =>
      Finset.disjoint_left.mpr fun w h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hne_ua : ({u} : Finset (Fin 8)) ≠ {u, a} := fun h =>
      hua.symm (Finset.mem_singleton.mp (h ▸ by simp : a ∈ ({u} : Finset (Fin 8))))
    have hne_ub : ({u} : Finset (Fin 8)) ≠ {u, b} := fun h =>
      hub.symm (Finset.mem_singleton.mp (h ▸ by simp : b ∈ ({u} : Finset (Fin 8))))
    have hne_uc : ({u} : Finset (Fin 8)) ≠ {u, c} := fun h =>
      huc.symm (Finset.mem_singleton.mp (h ▸ by simp : c ∈ ({u} : Finset (Fin 8))))
    have hne_ab : ({u, a} : Finset (Fin 8)) ≠ {u, b} := fun h => by
      have hm : b ∈ ({u, a} : Finset (Fin 8)) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact hub rfl; exact hab rfl
    have hne_ac : ({u, a} : Finset (Fin 8)) ≠ {u, c} := fun h => by
      have hm : c ∈ ({u, a} : Finset (Fin 8)) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact huc rfl; exact hac rfl
    have hne_bc : ({u, b} : Finset (Fin 8)) ≠ {u, c} := fun h => by
      have hm : c ∈ ({u, b} : Finset (Fin 8)) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact huc rfl; exact hbc rfl
    have hcard := congrArg Finset.card hunion
    rw [hout_nbhd u,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdisj _ _ hne_uc, hdisj _ _ hne_ac⟩, hdisj _ _ hne_bc⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hdisj _ _ hne_ub, hdisj _ _ hne_ab⟩),
      Finset.card_union_of_disjoint (hdisj _ _ hne_ua),
      hpair_card1 u a huR haR hua, hpair_card1 u b huR hbR hub, hpair_card1 u c huR hcR huc] at hcard
    have hd3 : (g8915.neighborFinset u).card = 3 :=
      (by decide : ∀ x : Fin 8, x ∈ g8915Rim → (g8915.neighborFinset x).card = 3) u huR
    omega
  have hW0_card13 : (attachClass H e ∅).card = 13 := by
    have hout91 : (Finset.univ \ H).card = 91 := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
      rw [Finset.card_univ, hG.card_eq, hH_card] at h; omega
    have hsum84 : ∑ w ∈ Finset.univ \ H, (attachSet e w).card = 84 := by
      have h1 : ∀ w ∈ Finset.univ \ H,
          (attachSet e w).card = ∑ u : Fin 8, if G.Adj w (e u).1 then 1 else 0 := fun w _ => by
        rw [← Finset.card_filter]; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have hu : ∀ u : Fin 8, (∑ w ∈ Finset.univ \ H, if G.Adj w (e u).1 then 1 else 0) =
          14 - (g8915.neighborFinset u).card := fun u => by
        rw [← Finset.card_filter, ← hout_nbhd u]
        congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          SimpleGraph.mem_neighborFinset, G.adj_comm]
        exact and_comm
      rw [Finset.sum_congr rfl fun u _ => hu u]; decide
    have hP6 : ((Finset.univ \ H).filter fun w => (attachSet e w).card = 2).card = 6 := by
      let pSet : Fin 6 → Finset (Fin 8) := fun k => match k.val with
        | 0 => {0, 1} | 1 => {2, 5} | 2 => {0, 2} | 3 => {1, 2} | 4 => {0, 5} | _ => {1, 5}
      have hunion : ((Finset.univ \ H).filter fun w => (attachSet e w).card = 2) =
          Finset.univ.biUnion fun k : Fin 6 => attachClass H e (pSet k) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, attachClass]
        constructor
        · rintro ⟨hwOut, h2⟩
          obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp h2
          have hsub := hsub_rim (Finset.mem_sdiff.mp hwOut).2 (by omega)
          have haR : a ∈ g8915Rim := hsub (by rw [hEq]; simp)
          have hbR : b ∈ g8915Rim := hsub (by rw [hEq]; simp)
          have hex : ∃ k : Fin 6, ({a, b} : Finset (Fin 8)) = pSet k :=
            (by decide : ∀ x y : Fin 8, x ∈ g8915Rim → y ∈ g8915Rim → x ≠ y →
              ∃ k : Fin 6, ({x, y} : Finset (Fin 8)) = pSet k) a b haR hbR hab
          obtain ⟨k, hk⟩ := hex
          exact ⟨k, hwOut, hEq.trans hk⟩
        · rintro ⟨k, hwOut, hk⟩
          have hc2 : (pSet k).card = 2 := (by decide : ∀ j : Fin 6, (pSet j).card = 2) k
          exact ⟨hwOut, hk ▸ hc2⟩
      rw [hunion, Finset.card_biUnion]
      · have hc1 : ∀ k : Fin 6, (attachClass H e (pSet k)).card = 1 := fun k => by
          fin_cases k
          · exact hpair_card1 0 1 (by decide) (by decide) (by decide)
          · exact hpair_card1 2 5 (by decide) (by decide) (by decide)
          · exact hpair_card1 0 2 (by decide) (by decide) (by decide)
          · exact hpair_card1 1 2 (by decide) (by decide) (by decide)
          · exact hpair_card1 0 5 (by decide) (by decide) (by decide)
          · exact hpair_card1 1 5 (by decide) (by decide) (by decide)
        simp [hc1]
      · intro k₁ _ k₂ _ hne
        refine Finset.disjoint_left.mpr fun w h1 h2 => hne ?_
        have hS : pSet k₁ = pSet k₂ := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
        exact (by intro x y h; revert x y h; decide : Function.Injective pSet) hS
    have hpt : ∀ w ∈ Finset.univ \ H,
        (attachSet e w).card + (if (attachSet e w).card = 0 then 1 else 0) =
          1 + (if (attachSet e w).card = 2 then 1 else 0) := by
      intro w hw
      have h2 := hle2_att w (Finset.mem_sdiff.mp hw).2
      interval_cases (attachSet e w).card <;> simp
    have hsum := Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      ← Finset.card_filter] at hsum
    have hW0_flt : (Finset.univ \ H).filter (fun w => (attachSet e w).card = 0) =
        attachClass H e ∅ := by ext w; simp [attachClass, Finset.card_eq_zero]
    rw [hsum84, hW0_flt, hout91, hP6] at hsum; omega
  refine ⟨hle2, hW0_card13,
    hrim_card8 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hrim_card8 1 0 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hrim_card8 2 0 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hrim_card8 5 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hcore_card10 3 (by decide), hcore_card10 4 (by decide),
    hcore_card10 6 (by decide), hcore_card10 7 (by decide),
    hpair_card1 0 1 (by decide) (by decide) (by decide),
    hpair_card1 0 2 (by decide) (by decide) (by decide),
    hpair_card1 1 2 (by decide) (by decide) (by decide),
    hpair_card1 0 5 (by decide) (by decide) (by decide),
    hpair_card1 1 5 (by decide) (by decide) (by decide),
    hpair_card1 2 5 (by decide) (by decide) (by decide),
    htri_zero {0, 1, 2} (by decide), htri_zero {0, 1, 5} (by decide),
    htri_zero {0, 2, 5} (by decide), htri_zero {1, 2, 5} (by decide)⟩

end L23MinusETheory

end Graphs.Conway99
