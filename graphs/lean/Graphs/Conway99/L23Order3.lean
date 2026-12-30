import Graphs.Conway99.Basic
import Graphs.Conway99.Involution
import Graphs.Conway99.L23Structure

/-!
# Order-3 Automorphisms Stabilizing an Induced `L_2(3)` Subgraph

This module proves:
1. Uniqueness of `srg(9, 4, 1, 2)`: every induced `L_2(3)` subgraph `H` is isomorphic to the
   `3 × 3` rook's graph `rook3` on `Fin 3 × Fin 3` (`inducedL23_iso_rook3`).
2. Complete classification of nontrivial order-3 automorphisms of `L_2(3)`
   (`rook3_order3_classification`): every nontrivial order-3 automorphism is fixed-point-free
   and falls into Class `3A` (`∀ x, x ~ g x`) or Class `3B` (`∀ x, ¬ (x ~ g x)`).
3. Pointwise-fixing rigidity (`conway99_order3_fixing_L23_pointwise_eq_refl`): any order-3
   automorphism of Conway-99 fixing an induced `L_2(3)` subgraph pointwise is the identity
   (eliminating `a_0 = 45, a_1 = 0` via `7 ∤ 162`).
4. **Headline Theorem** (`conway99_order3_stabilizing_L23_fixed_point_free`): any nontrivial
   order-3 automorphism of Conway-99 stabilizing an induced `L_2(3)` subgraph is
   fixed-point-free on the entire 99-vertex graph (`∀ v, g v ≠ v`, `a_0(g) = 0`),
   unconditionally eliminating all of `p = 3` Case 2 (`Fix(g) ≅ K_3`) stabilizing an `L_2(3)`.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### The `3 × 3` Rook's Graph `L_2(3)` and Uniqueness -/

/-- The `3 × 3` rook's graph `L_2(3)` on `Fin 3 × Fin 3`: two distinct cells are adjacent
iff they share a row or a column. -/
def rook3 : SimpleGraph (Fin 3 × Fin 3) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)
  symm := ⟨by
    rintro p q ⟨hne, hrc⟩
    exact ⟨hne.symm, hrc.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel rook3.Adj := fun p q => by
  unfold rook3; infer_instance

lemma card_rook3_neighbor (p : Fin 3 × Fin 3) : (rook3.neighborFinset p).card = 4 := by
  revert p; decide

section UniquenessOfL23

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Uniqueness of `srg(9, 4, 1, 2)`**: every induced `L_2(3)` subgraph `H` is graph-isomorphic
to the `3 × 3` rook's graph `rook3`. -/
theorem inducedL23_iso_rook3 {H : Finset V} (hH : IsInducedL23 G H) :
    Nonempty (rook3 ≃g G.induce (H : Set V)) := by
  have hH_ne : H.Nonempty := Finset.card_pos.mp (by rw [hH.card_eq]; omega)
  obtain ⟨x₀, hx₀⟩ := hH_ne
  -- Pick `a ∈ N(x₀) ∩ H` and its unique mate `a'` in `N(x₀) ∩ N(a) ∩ H`
  have hNx₀_card : (G.neighborFinset x₀ ∩ H).card = 4 := hH.deg x₀ hx₀
  obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x₀ ∩ H).card)
  have ha : G.Adj x₀ a ∧ a ∈ H := by
    simpa [Finset.mem_inter, SimpleGraph.mem_neighborFinset] using ha_mem
  obtain ⟨a', ha'_eq⟩ := Finset.card_eq_one.mp (hH.adj_common x₀ hx₀ a ha.2 ha.1)
  have ha' : G.Adj x₀ a' ∧ G.Adj a a' ∧ a' ∈ H := by
    have hm : a' ∈ G.neighborFinset x₀ ∩ G.neighborFinset a ∩ H := by rw [ha'_eq]; simp
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2⟩
  -- Pick `b ∈ (N(x₀) ∩ H) \ {a, a'}` and its unique mate `b'` in `N(x₀) ∩ N(b) ∩ H`
  have haa'_ne : a ≠ a' := G.ne_of_adj ha'.2.1
  have hpair_sub : ({a, a'} : Finset V) ⊆ G.neighborFinset x₀ ∩ H := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ha_mem
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x₀ _).mpr ha'.1, ha'.2.2⟩
  have hrem_card : ((G.neighborFinset x₀ ∩ H) \ {a, a'}).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card hpair_sub
    rw [Finset.card_pair haa'_ne, hNx₀_card] at this
    omega
  obtain ⟨b, hb_rem⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset x₀ ∩ H) \ {a, a'}).card)
  simp only [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
    Finset.mem_insert, Finset.mem_singleton] at hb_rem
  push Not at hb_rem
  have hb : G.Adj x₀ b ∧ b ∈ H := hb_rem.1
  have hba : b ≠ a := hb_rem.2.1
  have hba' : b ≠ a' := hb_rem.2.2
  obtain ⟨b', hb'_eq⟩ := Finset.card_eq_one.mp (hH.adj_common x₀ hx₀ b hb.2 hb.1)
  have hb' : G.Adj x₀ b' ∧ G.Adj b b' ∧ b' ∈ H := by
    have hm : b' ∈ G.neighborFinset x₀ ∩ G.neighborFinset b ∩ H := by rw [hb'_eq]; simp
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2⟩
  have hbb'_ne : b ≠ b' := G.ne_of_adj hb'.2.1
  -- Non-adjacencies between `{a, a'}` and `{b, b'}`
  have h_nadj_ab : ¬ G.Adj a b := by
    intro h
    have hm : b ∈ G.neighborFinset x₀ ∩ G.neighborFinset a ∩ H := by
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hb.1, h, hb.2]
    rw [ha'_eq] at hm
    exact hba' (Finset.mem_singleton.mp hm)
  have h_nadj_a'b : ¬ G.Adj a' b := by
    intro h
    have h1 := hH.adj_common x₀ hx₀ a' ha'.2.2 ha'.1
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    have ha_in : a ∈ G.neighborFinset x₀ ∩ G.neighborFinset a' ∩ H := by
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, ha.1, G.adj_symm ha'.2.1, ha.2]
    have hb_in : b ∈ G.neighborFinset x₀ ∩ G.neighborFinset a' ∩ H := by
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hb.1, h, hb.2]
    rw [hw] at ha_in hb_in
    exact hba ((Finset.mem_singleton.mp hb_in).trans (Finset.mem_singleton.mp ha_in).symm)
  have hb'a : b' ≠ a := fun h => h_nadj_ab (G.adj_symm (h ▸ hb'.2.1))
  have hb'a' : b' ≠ a' := fun h => h_nadj_a'b (G.adj_symm (h ▸ hb'.2.1))
  have h_nadj_ab' : ¬ G.Adj a b' := by
    intro h
    have hm : b' ∈ G.neighborFinset x₀ ∩ G.neighborFinset a ∩ H := by
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hb'.1, h, hb'.2.2]
    rw [ha'_eq] at hm
    exact hb'a' (Finset.mem_singleton.mp hm)
  have h_nadj_a'b' : ¬ G.Adj a' b' := by
    intro h
    have h1 := hH.adj_common x₀ hx₀ a' ha'.2.2 ha'.1
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    have ha_in : a ∈ G.neighborFinset x₀ ∩ G.neighborFinset a' ∩ H := by
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, ha.1, G.adj_symm ha'.2.1, ha.2]
    have hb'_in : b' ∈ G.neighborFinset x₀ ∩ G.neighborFinset a' ∩ H := by
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hb'.1, h, hb'.2.2]
    rw [hw] at ha_in hb'_in
    exact hb'a ((Finset.mem_singleton.mp hb'_in).trans (Finset.mem_singleton.mp ha_in).symm)
  -- Helper: unique second common neighbor in `H` of non-adjacent `u, v ∈ N(x₀) ∩ H`
  have hex_z : ∀ u v : V, u ∈ H → v ∈ H → u ≠ v → ¬ G.Adj u v → G.Adj x₀ u → G.Adj x₀ v →
      ∃! z : V, z ≠ x₀ ∧ G.Adj u z ∧ G.Adj v z ∧ z ∈ H := by
    intro u v hu hv huv hnadj hxu hxv
    have hx₀_in : x₀ ∈ G.neighborFinset u ∩ G.neighborFinset v ∩ H := by
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_symm hxu, G.adj_symm hxv, hx₀]
    have hcard1 : ((G.neighborFinset u ∩ G.neighborFinset v ∩ H).erase x₀).card = 1 := by
      have h1 := Finset.card_erase_add_one hx₀_in
      have h2 := hH.nonadj_common u hu v hv huv hnadj
      omega
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨z, ?_, ?_⟩
    · have hm : z ∈ (G.neighborFinset u ∩ G.neighborFinset v ∩ H).erase x₀ := by rw [hz]; simp
      simp only [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hm
      exact ⟨hm.1, hm.2.1.1, hm.2.1.2, hm.2.2⟩
    · intro w hw
      have hm : w ∈ (G.neighborFinset u ∩ G.neighborFinset v ∩ H).erase x₀ := by
        simp [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset, hw]
      rw [hz] at hm
      exact Finset.mem_singleton.mp hm
  -- Construct the 4 interior grid vertices `z11, z12, z21, z22`
  obtain ⟨z11, hz11, _⟩ := hex_z b a hb.2 ha.2 hba (fun h => h_nadj_ab (G.adj_symm h)) hb.1 ha.1
  obtain ⟨z12, hz12, _⟩ := hex_z b a' hb.2 ha'.2.2 hba' (fun h => h_nadj_a'b (G.adj_symm h)) hb.1 ha'.1
  obtain ⟨z21, hz21, _⟩ := hex_z b' a hb'.2.2 ha.2 hb'a (fun h => h_nadj_ab' (G.adj_symm h)) hb'.1 ha.1
  obtain ⟨z22, hz22, _⟩ := hex_z b' a' hb'.2.2 ha'.2.2 hb'a' (fun h => h_nadj_a'b' (G.adj_symm h)) hb'.1 ha'.1
  -- Helper: unique common neighbor of `a` and `a'` in `H` is `x₀`; same for `b` and `b'`
  have haa'_uniq : ∀ w ∈ H, G.Adj a w → G.Adj a' w → w = x₀ := by
    intro w hw haw ha'w
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hH.adj_common a ha.2 a' ha'.2.2 ha'.2.1)
    have h1 : w ∈ G.neighborFinset a ∩ G.neighborFinset a' ∩ H := by
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, haw, ha'w, hw]
    have h2 : x₀ ∈ G.neighborFinset a ∩ G.neighborFinset a' ∩ H := by
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_symm ha.1, G.adj_symm ha'.1, hx₀]
    rw [hu] at h1 h2
    exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
  have hbb'_uniq : ∀ w ∈ H, G.Adj b w → G.Adj b' w → w = x₀ := by
    intro w hw hbw hb'w
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hH.adj_common b hb.2 b' hb'.2.2 hb'.2.1)
    have h1 : w ∈ G.neighborFinset b ∩ G.neighborFinset b' ∩ H := by
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hbw, hb'w, hw]
    have h2 : x₀ ∈ G.neighborFinset b ∩ G.neighborFinset b' ∩ H := by
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_symm hb.1, G.adj_symm hb'.1, hx₀]
    rw [hu] at h1 h2
    exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
  -- Helper: if `{p, q, r, s} ⊆ N(v) ∩ H` are 4 distinct vertices and `p ~ q`, then `r ~ s`
  have h2K2 : ∀ {v p q r s : V}, v ∈ H → p ∈ H → q ∈ H → r ∈ H → s ∈ H →
      G.Adj v p → G.Adj v q → G.Adj v r → G.Adj v s →
      G.Adj p q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s → G.Adj r s := by
    intro v p q r s hv hp hq hr hs hvp hvq hvr hvs hpq hpr hps hqr hqs hrs
    have h4 : ({p, q, r, s} : Finset V) = G.neighborFinset v ∩ H := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v _).mpr hvp, hp⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v _).mpr hvq, hq⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v _).mpr hvr, hr⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v _).mpr hvs, hs⟩
      · rw [hH.deg v hv, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hrs]
        · simp [hqr, hqs]
        · simp [G.ne_of_adj hpq, hpr, hps]
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp (hH.adj_common v hv r hr hvr)
    have hm_in : m ∈ G.neighborFinset v ∩ G.neighborFinset r ∩ H := by rw [hm]; simp
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hm_in
    have hm_mem : m ∈ ({p, q, r, s} : Finset V) := by
      rw [h4]; exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v m).mpr hm_in.1.1, hm_in.2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
    rcases hm_mem with hmp | hmq | hmr | hms
    · exfalso
      rw [hmp] at hm_in
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hH.adj_common v hv p hp hvp)
      have h1 : q ∈ G.neighborFinset v ∩ G.neighborFinset p ∩ H := by
        simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hvq, hpq, hq]
      have h2 : r ∈ G.neighborFinset v ∩ G.neighborFinset p ∩ H := by
        simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hvr, G.adj_symm hm_in.1.2, hr]
      rw [hw] at h1 h2
      exact hqr ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
    · exfalso
      rw [hmq] at hm_in
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hH.adj_common v hv q hq hvq)
      have h1 : p ∈ G.neighborFinset v ∩ G.neighborFinset q ∩ H := by
        simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hvp, G.adj_symm hpq, hp]
      have h2 : r ∈ G.neighborFinset v ∩ G.neighborFinset q ∩ H := by
        simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hvr, G.adj_symm hm_in.1.2, hr]
      rw [hw] at h1 h2
      exact hpr ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
    · rw [hmr] at hm_in
      exact (G.loopless.irrefl r hm_in.1.2).elim
    · rw [hms] at hm_in
      exact hm_in.1.2
  -- Distinctness of interior vertices from `{x₀, a, a', b, b'}` and from each other
  have hz11_12 : z11 ≠ z12 := fun h => hz11.1 (haa'_uniq z11 hz11.2.2.2 hz11.2.2.1 (h ▸ hz12.2.2.1))
  have hz21_22 : z21 ≠ z22 := fun h => hz21.1 (haa'_uniq z21 hz21.2.2.2 hz21.2.2.1 (h ▸ hz22.2.2.1))
  have hz11_21 : z11 ≠ z21 := fun h => hz11.1 (hbb'_uniq z11 hz11.2.2.2 hz11.2.1 (h ▸ hz21.2.1))
  have hz12_22 : z12 ≠ z22 := fun h => hz12.1 (hbb'_uniq z12 hz12.2.2.2 hz12.2.1 (h ▸ hz22.2.1))
  have hz11_22 : z11 ≠ z22 := fun h => hz11.1 (hbb'_uniq z11 hz11.2.2.2 hz11.2.1 (h ▸ hz22.2.1))
  have hz12_21 : z12 ≠ z21 := fun h => hz12.1 (hbb'_uniq z12 hz12.2.2.2 hz12.2.1 (h ▸ hz21.2.1))
  -- Distinctness from `{x₀, a, a', b, b'}`
  have hne_ax₀ : a ≠ x₀ := (G.ne_of_adj ha.1).symm
  have hne_a'x₀ : a' ≠ x₀ := (G.ne_of_adj ha'.1).symm
  have hne_bx₀ : b ≠ x₀ := (G.ne_of_adj hb.1).symm
  have hne_b'x₀ : b' ≠ x₀ := (G.ne_of_adj hb'.1).symm
  have hz11_ne_a : z11 ≠ a := (G.ne_of_adj hz11.2.2.1).symm
  have hz11_ne_a' : z11 ≠ a' := fun h => h_nadj_a'b (G.adj_symm (h ▸ hz11.2.1))
  have hz11_ne_b : z11 ≠ b := (G.ne_of_adj hz11.2.1).symm
  have hz11_ne_b' : z11 ≠ b' := fun h => h_nadj_ab' (h ▸ hz11.2.2.1)
  have hz12_ne_a : z12 ≠ a := fun h => h_nadj_ab (G.adj_symm (h ▸ hz12.2.1))
  have hz12_ne_a' : z12 ≠ a' := (G.ne_of_adj hz12.2.2.1).symm
  have hz12_ne_b : z12 ≠ b := (G.ne_of_adj hz12.2.1).symm
  have hz12_ne_b' : z12 ≠ b' := fun h => h_nadj_a'b' (h ▸ hz12.2.2.1)
  have hz21_ne_a : z21 ≠ a := (G.ne_of_adj hz21.2.2.1).symm
  have hz21_ne_a' : z21 ≠ a' := fun h => h_nadj_a'b' (G.adj_symm (h ▸ hz21.2.1))
  have hz21_ne_b : z21 ≠ b := fun h => h_nadj_ab (h ▸ hz21.2.2.1)
  have hz21_ne_b' : z21 ≠ b' := (G.ne_of_adj hz21.2.1).symm
  have hz22_ne_a : z22 ≠ a := fun h => h_nadj_ab' (G.adj_symm (h ▸ hz22.2.1))
  have hz22_ne_a' : z22 ≠ a' := (G.ne_of_adj hz22.2.2.1).symm
  have hz22_ne_b : z22 ≠ b := fun h => h_nadj_a'b (h ▸ hz22.2.2.1)
  have hz22_ne_b' : z22 ≠ b' := (G.ne_of_adj hz22.2.1).symm
  -- The 4 interior adjacencies via `h2K2`
  have hadj_11_12 : G.Adj z11 z12 :=
    h2K2 hb.2 hx₀ hb'.2.2 hz11.2.2.2 hz12.2.2.2
      (G.adj_symm hb.1) hb'.2.1 hz11.2.1 hz12.2.1
      hb'.1 hz11.1.symm hz12.1.symm hz11_ne_b'.symm hz12_ne_b'.symm hz11_12
  have hadj_21_22 : G.Adj z21 z22 :=
    h2K2 hb'.2.2 hx₀ hb.2 hz21.2.2.2 hz22.2.2.2
      (G.adj_symm hb'.1) (G.adj_symm hb'.2.1) hz21.2.1 hz22.2.1
      hb.1 hz21.1.symm hz22.1.symm hz21_ne_b.symm hz22_ne_b.symm hz21_22
  have hadj_11_21 : G.Adj z11 z21 :=
    h2K2 ha.2 hx₀ ha'.2.2 hz11.2.2.2 hz21.2.2.2
      (G.adj_symm ha.1) ha'.2.1 hz11.2.2.1 hz21.2.2.1
      ha'.1 hz11.1.symm hz21.1.symm hz11_ne_a'.symm hz21_ne_a'.symm hz11_21
  have hadj_12_22 : G.Adj z12 z22 :=
    h2K2 ha'.2.2 hx₀ ha.2 hz12.2.2.2 hz22.2.2.2
      (G.adj_symm ha'.1) (G.adj_symm ha'.2.1) hz12.2.2.1 hz22.2.2.1
      ha.1 hz12.1.symm hz22.1.symm hz12_ne_a.symm hz22_ne_a.symm hz12_22
  -- Define the bijection `f : Fin 3 × Fin 3 → {x : V // x ∈ H}`
  let fVal : Fin 3 × Fin 3 → V
    | (0, 0) => x₀
    | (0, 1) => a
    | (0, 2) => a'
    | (1, 0) => b
    | (1, 1) => z11
    | (1, 2) => z12
    | (2, 0) => b'
    | (2, 1) => z21
    | (2, 2) => z22
  have hf_mem : ∀ p : Fin 3 × Fin 3, fVal p ∈ H := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> dsimp [fVal]
    · exact hx₀
    · exact ha.2
    · exact ha'.2.2
    · exact hb.2
    · exact hz11.2.2.2
    · exact hz12.2.2.2
    · exact hb'.2.2
    · exact hz21.2.2.2
    · exact hz22.2.2.2
  let f : Fin 3 × Fin 3 → {x : V // x ∈ (H : Set V)} := fun p => ⟨fVal p, hf_mem p⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hv : fVal (i₁, j₁) = fVal (i₂, j₂) := congrArg Subtype.val h
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂
    all_goals first
      | rfl
      | (dsimp [fVal] at hv; exfalso;
         first
          | exact hne_ax₀ hv.symm | exact hne_ax₀ hv
          | exact hne_a'x₀ hv.symm | exact hne_a'x₀ hv
          | exact hne_bx₀ hv.symm | exact hne_bx₀ hv
          | exact hne_b'x₀ hv.symm | exact hne_b'x₀ hv
          | exact haa'_ne hv | exact haa'_ne hv.symm
          | exact hbb'_ne hv | exact hbb'_ne hv.symm
          | exact hba hv | exact hba hv.symm
          | exact hba' hv | exact hba' hv.symm
          | exact hb'a hv | exact hb'a hv.symm
          | exact hb'a' hv | exact hb'a' hv.symm
          | exact hz11.1 hv | exact hz11.1 hv.symm
          | exact hz12.1 hv | exact hz12.1 hv.symm
          | exact hz21.1 hv | exact hz21.1 hv.symm
          | exact hz22.1 hv | exact hz22.1 hv.symm
          | exact hz11_ne_a hv | exact hz11_ne_a hv.symm
          | exact hz11_ne_a' hv | exact hz11_ne_a' hv.symm
          | exact hz11_ne_b hv | exact hz11_ne_b hv.symm
          | exact hz11_ne_b' hv | exact hz11_ne_b' hv.symm
          | exact hz12_ne_a hv | exact hz12_ne_a hv.symm
          | exact hz12_ne_a' hv | exact hz12_ne_a' hv.symm
          | exact hz12_ne_b hv | exact hz12_ne_b hv.symm
          | exact hz12_ne_b' hv | exact hz12_ne_b' hv.symm
          | exact hz21_ne_a hv | exact hz21_ne_a hv.symm
          | exact hz21_ne_a' hv | exact hz21_ne_a' hv.symm
          | exact hz21_ne_b hv | exact hz21_ne_b hv.symm
          | exact hz21_ne_b' hv | exact hz21_ne_b' hv.symm
          | exact hz22_ne_a hv | exact hz22_ne_a hv.symm
          | exact hz22_ne_a' hv | exact hz22_ne_a' hv.symm
          | exact hz22_ne_b hv | exact hz22_ne_b hv.symm
          | exact hz22_ne_b' hv | exact hz22_ne_b' hv.symm
          | exact hz11_12 hv | exact hz11_12 hv.symm
          | exact hz21_22 hv | exact hz21_22 hv.symm
          | exact hz11_21 hv | exact hz11_21 hv.symm
          | exact hz12_22 hv | exact hz12_22 hv.symm
          | exact hz11_22 hv | exact hz11_22 hv.symm
          | exact hz12_21 hv | exact hz12_21 hv.symm)
  have hf_bij : Function.Bijective f := by
    refine ⟨hf_inj, ?_⟩
    have hcard_eq : Fintype.card (Fin 3 × Fin 3) = Fintype.card {x : V // x ∈ (H : Set V)} := by
      simp [Fintype.card_coe, hH.card_eq]
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩ |>.2
  -- `f` maps all `rook3` edges to `G` edges
  have hf_adj_fwd : ∀ p q : Fin 3 × Fin 3, rook3.Adj p q → G.Adj (fVal p) (fVal q) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hadj
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂
    all_goals first
      | exact absurd hadj (by decide)
      | (dsimp [fVal]; first
          | exact ha.1 | exact G.adj_symm ha.1
          | exact ha'.1 | exact G.adj_symm ha'.1
          | exact ha'.2.1 | exact G.adj_symm ha'.2.1
          | exact hb.1 | exact G.adj_symm hb.1
          | exact hb'.1 | exact G.adj_symm hb'.1
          | exact hb'.2.1 | exact G.adj_symm hb'.2.1
          | exact hz11.2.1 | exact G.adj_symm hz11.2.1
          | exact hz11.2.2.1 | exact G.adj_symm hz11.2.2.1
          | exact hz12.2.1 | exact G.adj_symm hz12.2.1
          | exact hz12.2.2.1 | exact G.adj_symm hz12.2.2.1
          | exact hz21.2.1 | exact G.adj_symm hz21.2.1
          | exact hz21.2.2.1 | exact G.adj_symm hz21.2.2.1
          | exact hz22.2.1 | exact G.adj_symm hz22.2.1
          | exact hz22.2.2.1 | exact G.adj_symm hz22.2.2.1
          | exact hadj_11_12 | exact G.adj_symm hadj_11_12
          | exact hadj_21_22 | exact G.adj_symm hadj_21_22
          | exact hadj_11_21 | exact G.adj_symm hadj_11_21
          | exact hadj_12_22 | exact G.adj_symm hadj_12_22)
  -- Since both `rook3` and `G[H]` are 4-regular, forward preservation implies `↔`
  have hf_adj_iff : ∀ p q : Fin 3 × Fin 3, G.Adj (fVal p) (fVal q) ↔ rook3.Adj p q := by
    intro p q
    constructor
    · intro hadj
      have hsub : (rook3.neighborFinset p).image fVal ⊆ G.neighborFinset (fVal p) ∩ H := by
        intro w hw
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G (fVal p) (fVal r)).mpr
          (hf_adj_fwd p r ((SimpleGraph.mem_neighborFinset rook3 p r).mp hr)), hf_mem r⟩
      have hcard_img : ((rook3.neighborFinset p).image fVal).card = 4 := by
        rw [Finset.card_image_of_injective _ (fun a b hab => hf_inj (Subtype.ext hab)),
          card_rook3_neighbor]
      have hEq : (rook3.neighborFinset p).image fVal = G.neighborFinset (fVal p) ∩ H :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img, hH.deg (fVal p) (hf_mem p)])
      have hq_in : fVal q ∈ (rook3.neighborFinset p).image fVal := by
        rw [hEq]
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G (fVal p) (fVal q)).mpr hadj, hf_mem q⟩
      obtain ⟨r, hr, hrq⟩ := Finset.mem_image.mp hq_in
      have hreq : r = q := hf_inj (Subtype.ext hrq)
      subst hreq
      exact (SimpleGraph.mem_neighborFinset rook3 p r).mp hr
    · exact hf_adj_fwd p q
  exact ⟨{ Equiv.ofBijective f hf_bij with
    map_rel_iff' := by
      intro p q
      exact hf_adj_iff p q }⟩

end UniquenessOfL23

/-! ### Classification of Order-3 Automorphisms of `L_2(3)` -/

section Rook3Order3

private lemma fin3_fun_order3 (f : Fin 3 → Fin 3) (h : ∀ i, f (f (f i)) = i) :
    (∀ i, f i = i) ∨ (∀ i, f i ≠ i) := by
  revert f h
  decide

private lemma perm_fin3_order3 (α : Equiv.Perm (Fin 3)) (h : ∀ i, α (α (α i)) = i) :
    (∀ i, α i = i) ∨ (∀ i, α i ≠ i) :=
  fin3_fun_order3 α h

private lemma rook3_triangle_line {p q r : Fin 3 × Fin 3}
    (hpq : rook3.Adj p q) (hqr : rook3.Adj q r) (hrp : rook3.Adj r p) :
    (p.1 = q.1 ∧ q.1 = r.1) ∨ (p.2 = q.2 ∧ q.2 = r.2) := by
  revert p q r
  decide

/-- Any automorphism of `rook3` either maps all rows to rows and columns to columns,
or swaps rows and columns. -/
private lemma rook3_iso_preserves_or_swaps (σ : rook3 ≃g rook3) :
    (∀ r c₁ c₂, (σ (r, c₁)).1 = (σ (r, c₂)).1) ∧ (∀ c r₁ r₂, (σ (r₁, c)).2 = (σ (r₂, c)).2) ∨
    (∀ r c₁ c₂, (σ (r, c₁)).2 = (σ (r, c₂)).2) ∧ (∀ c r₁ r₂, (σ (r₁, c)).1 = (σ (r₂, c)).1) := by
  have hrow_line : ∀ r : Fin 3,
      (∀ c₁ c₂, (σ (r, c₁)).1 = (σ (r, c₂)).1) ∨ (∀ c₁ c₂, (σ (r, c₁)).2 = (σ (r, c₂)).2) := by
    intro r
    have h01 : rook3.Adj (σ (r, 0)) (σ (r, 1)) := σ.map_rel_iff.mpr ⟨by simp, Or.inl rfl⟩
    have h12 : rook3.Adj (σ (r, 1)) (σ (r, 2)) := σ.map_rel_iff.mpr ⟨by simp, Or.inl rfl⟩
    have h20 : rook3.Adj (σ (r, 2)) (σ (r, 0)) := σ.map_rel_iff.mpr ⟨by simp, Or.inl rfl⟩
    rcases rook3_triangle_line h01 h12 h20 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; intro c₁ c₂; fin_cases c₁ <;> fin_cases c₂ <;> simp [h1, h2]
    · right; intro c₁ c₂; fin_cases c₁ <;> fin_cases c₂ <;> simp [h1, h2]
  have hcol_line : ∀ c : Fin 3,
      (∀ r₁ r₂, (σ (r₁, c)).1 = (σ (r₂, c)).1) ∨ (∀ r₁ r₂, (σ (r₁, c)).2 = (σ (r₂, c)).2) := by
    intro c
    have h01 : rook3.Adj (σ (0, c)) (σ (1, c)) := σ.map_rel_iff.mpr ⟨by simp, Or.inr rfl⟩
    have h12 : rook3.Adj (σ (1, c)) (σ (2, c)) := σ.map_rel_iff.mpr ⟨by simp, Or.inr rfl⟩
    have h20 : rook3.Adj (σ (2, c)) (σ (0, c)) := σ.map_rel_iff.mpr ⟨by simp, Or.inr rfl⟩
    rcases rook3_triangle_line h01 h12 h20 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; intro r₁ r₂; fin_cases r₁ <;> fin_cases r₂ <;> simp [h1, h2]
    · right; intro r₁ r₂; fin_cases r₁ <;> fin_cases r₂ <;> simp [h1, h2]
  -- Two distinct lines of the same orientation cannot map to perpendicular lines
  have hno_perp_row : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ →
      (∀ c₁ c₂, (σ (r₁, c₁)).1 = (σ (r₁, c₂)).1) →
      ¬ (∀ c₁ c₂, (σ (r₂, c₁)).2 = (σ (r₂, c₂)).2) := by
    intro r₁ r₂ hr h1 h2
    -- `σ(r₁, *)` fills row `(σ(r₁, 0)).1`; `σ(r₂, *)` fills col `(σ(r₂, 0)).2`; they meet!
    set R := (σ (r₁, 0)).1
    set C := (σ (r₂, 0)).2
    have hsurj1 : ∃ c₁ : Fin 3, (σ (r₁, c₁)).2 = C := by
      have hinj : Function.Injective (fun c : Fin 3 => (σ (r₁, c)).2) := by
        intro c₁ c₂ heq
        have hpair : σ (r₁, c₁) = σ (r₁, c₂) := Prod.ext (h1 c₁ c₂) heq
        exact (Prod.mk.inj (σ.injective hpair)).2
      exact (Finite.injective_iff_surjective.mp hinj) C
    have hsurj2 : ∃ c₂ : Fin 3, (σ (r₂, c₂)).1 = R := by
      have hinj : Function.Injective (fun c : Fin 3 => (σ (r₂, c)).1) := by
        intro c₁ c₂ heq
        have hpair : σ (r₂, c₁) = σ (r₂, c₂) := Prod.ext heq (h2 c₁ c₂)
        exact (Prod.mk.inj (σ.injective hpair)).2
      exact (Finite.injective_iff_surjective.mp hinj) R
    obtain ⟨c₁, hc₁⟩ := hsurj1
    obtain ⟨c₂, hc₂⟩ := hsurj2
    have hmeet : σ (r₁, c₁) = σ (r₂, c₂) :=
      Prod.ext ((h1 c₁ 0).trans hc₂.symm) (hc₁.trans (h2 0 c₂))
    exact hr (Prod.mk.inj (σ.injective hmeet)).1
  have hno_same_row_col : ∀ r c : Fin 3,
      (∀ c₁ c₂, (σ (r, c₁)).1 = (σ (r, c₂)).1) →
      ¬ (∀ r₁ r₂, (σ (r₁, c)).1 = (σ (r₂, c)).1) := by
    intro r c hrow hcol
    -- Both row `r` and col `c` would lie inside the same 3-element row `(σ(r, c)).1`, impossible
    have h4 : (σ (r, 0)).1 = (σ (r, c)).1 ∧ (σ (r, 1)).1 = (σ (r, c)).1 ∧
        (σ (r, 2)).1 = (σ (r, c)).1 := ⟨hrow 0 c, hrow 1 c, hrow 2 c⟩
    -- Pick `r' ≠ r`, then `σ(r', c)` has `.1 = (σ(r, c)).1`, so `σ(r', c) = σ(r, c')` for some `c'`
    have hsurj : ∃ c' : Fin 3, (σ (r, c')).2 = (σ (r + 1, c)).2 := by
      have hinj : Function.Injective (fun c' : Fin 3 => (σ (r, c')).2) := by
        intro c₁ c₂ heq
        exact (Prod.mk.inj (σ.injective (Prod.ext (hrow c₁ c₂) heq))).2
      exact (Finite.injective_iff_surjective.mp hinj) _
    obtain ⟨c', hc'⟩ := hsurj
    have heq : σ (r, c') = σ (r + 1, c) :=
      Prod.ext ((hrow c' c).trans (hcol r (r + 1))) hc'
    have hrr : r = r + 1 := (Prod.mk.inj (σ.injective heq)).1
    fin_cases r <;> simp at hrr
  have hno_same_row_col2 : ∀ r c : Fin 3,
      (∀ c₁ c₂, (σ (r, c₁)).2 = (σ (r, c₂)).2) →
      ¬ (∀ r₁ r₂, (σ (r₁, c)).2 = (σ (r₂, c)).2) := by
    intro r c hrow hcol
    have hsurj : ∃ c' : Fin 3, (σ (r, c')).1 = (σ (r + 1, c)).1 := by
      have hinj : Function.Injective (fun c' : Fin 3 => (σ (r, c')).1) := by
        intro c₁ c₂ heq
        exact (Prod.mk.inj (σ.injective (Prod.ext heq (hrow c₁ c₂)))).2
      exact (Finite.injective_iff_surjective.mp hinj) _
    obtain ⟨c', hc'⟩ := hsurj
    have heq : σ (r, c') = σ (r + 1, c) :=
      Prod.ext hc' ((hrow c' c).trans (hcol r (r + 1)))
    have hrr : r = r + 1 := (Prod.mk.inj (σ.injective heq)).1
    fin_cases r <;> simp at hrr
  rcases hrow_line 0 with h0_row | h0_col
  · left
    have hall_row : ∀ r c₁ c₂, (σ (r, c₁)).1 = (σ (r, c₂)).1 := by
      intro r
      by_cases hr : r = 0
      · subst hr; exact h0_row
      · exact (hrow_line r).resolve_right (hno_perp_row 0 r (Ne.symm hr) h0_row)
    refine ⟨hall_row, ?_⟩
    intro c
    exact (hcol_line c).resolve_left (hno_same_row_col 0 c h0_row)
  · right
    have hall_col : ∀ r c₁ c₂, (σ (r, c₁)).2 = (σ (r, c₂)).2 := by
      intro r
      by_cases hr : r = 0
      · subst hr; exact h0_col
      · rcases hrow_line r with hrow_r | hcol_r
        · exact (hno_perp_row r 0 hr hrow_r h0_col).elim
        · exact hcol_r
    refine ⟨hall_col, ?_⟩
    intro c
    exact (hcol_line c).resolve_right (hno_same_row_col2 0 c h0_col)

/-- **Classification of Order-3 Automorphisms of `L_2(3)`**:
Every nontrivial order-3 automorphism `σ` of `rook3` is fixed-point-free (`∀ p, σ p ≠ p`)
and lies in either Class `3A` (`∀ p, rook3.Adj p (σ p)`) or Class `3B`
(`∀ p, ¬ rook3.Adj p (σ p)`). -/
theorem rook3_order3_classification (σ : rook3 ≃g rook3)
    (hσ3 : ∀ p, σ (σ (σ p)) = p) (hσ_ne : σ ≠ Iso.refl) :
    (∀ p, σ p ≠ p) ∧ ((∀ p, rook3.Adj p (σ p)) ∨ (∀ p, ¬ rook3.Adj p (σ p))) := by
  -- Eliminate the row/col-swapping case using `σ^3 = id`
  have hpres : (∀ r c₁ c₂, (σ (r, c₁)).1 = (σ (r, c₂)).1) ∧
      (∀ c r₁ r₂, (σ (r₁, c)).2 = (σ (r₂, c)).2) := by
    rcases rook3_iso_preserves_or_swaps σ with h | ⟨hswap_r, hswap_c⟩
    · exact h
    · exfalso
      -- Under a swap, `σ` maps row `0` to a column, `σ^2` maps row `0` to a row, `σ^3` maps row `0` to a column
      have h1 : (σ (0, 0)).2 = (σ (0, 1)).2 := hswap_r 0 0 1
      have h2 : (σ (σ (0, 0))).1 = (σ (σ (0, 1))).1 := by
        have hp0 : ((σ (0, 0)).1, (σ (0, 0)).2) = σ (0, 0) := rfl
        have hp1 : ((σ (0, 1)).1, (σ (0, 0)).2) = σ (0, 1) := Prod.ext rfl h1
        have h := hswap_c (σ (0, 0)).2 (σ (0, 0)).1 (σ (0, 1)).1
        rwa [hp0, hp1] at h
      have h3 : (σ (σ (σ (0, 0)))).2 = (σ (σ (σ (0, 1)))).2 := by
        have hp0 : ((σ (σ (0, 0))).1, (σ (σ (0, 0))).2) = σ (σ (0, 0)) := rfl
        have hp1 : ((σ (σ (0, 0))).1, (σ (σ (0, 1))).2) = σ (σ (0, 1)) := Prod.ext h2 rfl
        have h := hswap_r (σ (σ (0, 0))).1 (σ (σ (0, 0))).2 (σ (σ (0, 1))).2
        rwa [hp0, hp1] at h
      rw [hσ3 (0, 0), hσ3 (0, 1)] at h3
      exact absurd h3 (by decide)
  -- Extract permutations `α, β : Equiv.Perm (Fin 3)` with `σ (r, c) = (α r, β c)`
  let αf : Fin 3 → Fin 3 := fun r => (σ (r, 0)).1
  let βf : Fin 3 → Fin 3 := fun c => (σ (0, c)).2
  have hσ_eq : ∀ p : Fin 3 × Fin 3, σ p = (αf p.1, βf p.2) := by
    rintro ⟨r, c⟩
    exact Prod.ext (hpres.1 r c 0) (hpres.2 c r 0)
  have hα3 : ∀ r, αf (αf (αf r)) = r := by
    intro r
    have h := congrArg Prod.fst (hσ3 (r, 0))
    simpa [hσ_eq] using h
  have hβ3 : ∀ c, βf (βf (βf c)) = c := by
    intro c
    have h := congrArg Prod.snd (hσ3 (0, c))
    simpa [hσ_eq] using h
  let α : Equiv.Perm (Fin 3) :=
    ⟨αf, fun r => αf (αf r), fun r => hα3 r, fun r => hα3 r⟩
  let β : Equiv.Perm (Fin 3) :=
    ⟨βf, fun c => βf (βf c), fun c => hβ3 c, fun c => hβ3 c⟩
  rcases perm_fin3_order3 α hα3 with hα_id | hα_fpf <;>
    rcases perm_fin3_order3 β hβ3 with hβ_id | hβ_fpf
  · exfalso
    apply hσ_ne
    apply RelIso.ext
    rintro ⟨r, c⟩
    exact Prod.ext
      ((congrArg Prod.fst (hσ_eq (r, c))).trans (hα_id r))
      ((congrArg Prod.snd (hσ_eq (r, c))).trans (hβ_id c))
  · refine ⟨?_, Or.inl ?_⟩
    · rintro ⟨r, c⟩ h
      rw [hσ_eq] at h
      exact hβ_fpf c (Prod.mk.inj h).2
    · rintro ⟨r, c⟩
      rw [hσ_eq]
      refine ⟨fun h => hβ_fpf c (Prod.mk.inj h).2.symm, Or.inl (hα_id r).symm⟩
  · refine ⟨?_, Or.inl ?_⟩
    · rintro ⟨r, c⟩ h
      rw [hσ_eq] at h
      exact hα_fpf r (Prod.mk.inj h).1
    · rintro ⟨r, c⟩
      rw [hσ_eq]
      refine ⟨fun h => hα_fpf r (Prod.mk.inj h).1.symm, Or.inr (hβ_id c).symm⟩
  · refine ⟨?_, Or.inr ?_⟩
    · rintro ⟨r, c⟩ h
      rw [hσ_eq] at h
      exact hα_fpf r (Prod.mk.inj h).1
    · rintro ⟨r, c⟩ hadj
      rw [hσ_eq] at hadj
      rcases hadj.2 with hr | hc
      · exact hα_fpf r hr.symm
      · exact hβ_fpf c hc.symm

end Rook3Order3

/-! ### Pointwise-Fixing Rigidity and Headline Order-3 Elimination Theorem -/

section Conway99Order3

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Any order-3 automorphism of Conway-99 that fixes an induced `L_2(3)` subgraph `H`
pointwise must be the identity (ruling out `a_0 = 45, a_1 = 0` via `7 ∤ 162`). -/
theorem conway99_order3_fixing_L23_pointwise_eq_refl (hG : IsConway99 G)
    {H : Finset V} (hH : IsInducedL23 G H) (g : G ≃g G)
    (hg3 : ∀ v : V, g (g (g v)) = v) (hfix : ∀ x ∈ H, g x = x) :
    g = Iso.refl := by
  -- Step 1: `g` stabilizes every cell `C_x`
  have hg_cell : ∀ x ∈ H, ∀ u ∈ cell G H x, g u ∈ cell G H x := by
    intro x hx u hu
    simp only [cell, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hu ⊢
    refine ⟨by rw [← hfix x hx]; exact g.map_rel_iff.mpr hu.1, ?_⟩
    intro hguH
    have : g u = u := by
      have h1 : g (g u) = g u := hfix (g u) hguH
      have h2 : g (g (g u)) = g (g u) := hfix (g (g u)) (by rw [h1]; exact hguH)
      have h3 : g (g (g u)) = u := hg3 u
      exact h1.symm.trans (h2.symm.trans h3)
    exact hu.2 (this ▸ hguH)
  -- Step 2: `a_1(g) = 0` (no vertex is mapped to a neighbor)
  have ha1_zero : a1 g = 0 := by
    rw [a1, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    by_cases huH : u ∈ H
    · rw [hfix u huH] at hu
      exact G.loopless.irrefl u hu
    · let x := cellAnchor hG hH u
      have hxH : x ∈ H := cellAnchor_mem hG hH huH
      have hu_cell : u ∈ cell G H x := (mem_cell_iff_cellAnchor hG hH hxH).mpr ⟨huH, rfl⟩
      have hgu_cell : g u ∈ cell G H x := hg_cell x hxH u hu_cell
      -- In the 1-regular cell `C_x`, `g u` is the unique neighbor of `u`, so `g (g u) = u`
      have h1 := card_neighbor_cell_self hG hH hxH hu_cell
      have h2 := card_neighbor_cell_self hG hH hxH hgu_cell
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h2
      have hu_in : u ∈ G.neighborFinset (g u) ∩ cell G H x :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G (g u) u).mpr (G.adj_symm hu), hu_cell⟩
      have hggu_in : g (g u) ∈ G.neighborFinset (g u) ∩ cell G H x :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G (g u) (g (g u))).mpr (g.map_rel_iff.mpr hu),
          hg_cell x hxH (g u) hgu_cell⟩
      rw [hw] at hu_in hggu_in
      have hggu : g (g u) = u :=
        (Finset.mem_singleton.mp hggu_in).trans (Finset.mem_singleton.mp hu_in).symm
      have hgu : g u = u := by
        calc g u = g (g (g u)) := by rw [hggu]
          _ = u := hg3 u
      rw [hgu] at hu
      exact G.loopless.irrefl u hu
  -- Step 3: Within each cell `C_x` (5 disjoint edges), `|C_x ∩ Fix(g)| ∈ {4, 10}`
  have hcell_fix_vals : ∀ x ∈ H,
      (cell G H x ∩ fixedFinset g).card = 4 ∨ (cell G H x ∩ fixedFinset g).card = 10 := by
    intro x hx
    let Fx := cell G H x ∩ fixedFinset g
    let Mx := cell G H x \ fixedFinset g
    have hsplit : Fx.card + Mx.card = 10 := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := cell G H x) (s₂ := fixedFinset g))
      have hsdiff : cell G H x \ Fx = Mx := by ext u; simp [Fx, Mx]
      change (cell G H x \ Fx).card + Fx.card = (cell G H x).card at h
      rw [hsdiff, card_cell hG hH hx] at h
      omega
    -- `Fx` has even cardinality (each fixed vertex has its cell-mate also fixed)
    have hFx_even : 2 ∣ Fx.card := by
      refine two_dvd_card_of_fpf_invol Fx.card Fx (triMate hG.srg x) rfl ?_ ?_ ?_
      · intro u hu
        simp only [Fx, cell, fixedFinset, Finset.mem_inter, Finset.mem_sdiff,
          SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have hm_adj : G.Adj x (triMate hG.srg x u) := triMate_adj_left hG.srg hu.1.1
        have hm_notH : triMate hG.srg x u ∉ H := by
          intro hmH
          have h1 := cellAnchor_eq_of_adj hG hH hu.1.2 hx (G.adj_symm hu.1.1)
          have h2 := cellAnchor_eq_of_adj hG hH hu.1.2 hmH (triMate_adj_right hG.srg hu.1.1)
          have hmx : triMate hG.srg x u = x := h2.symm.trans h1
          rw [hmx] at hm_adj
          exact G.loopless.irrefl x hm_adj
        refine ⟨⟨hm_adj, hm_notH⟩, ?_⟩
        rw [triMate_map hG.srg g hu.1.1, hfix x hx, hu.2]
      · intro u hu
        simp only [Fx, cell, Finset.mem_inter, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hu
        exact triMate_invol hG.srg hu.1.1
      · intro u hu
        simp only [Fx, cell, Finset.mem_inter, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hu
        exact triMate_ne_right hG.srg hu.1.1
    -- `Mx` has cardinality divisible by `3` (free order-3 action by `g`)
    have hMx_3 : 3 ∣ Mx.card := by
      refine three_dvd_card_of_fpf_order3 Mx.card Mx g rfl ?_ ?_ ?_
      · intro u hu
        simp only [Mx, fixedFinset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        refine ⟨hg_cell x hx u hu.1, ?_⟩
        intro h1
        have h3 := congrArg g h1
        rw [hg3 u] at h3
        exact hu.2 (h1.symm.trans h3.symm)
      · intro u _; exact hg3 u
      · intro u hu
        simp only [Mx, fixedFinset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact hu.2
    change Fx.card = 4 ∨ Fx.card = 10
    omega
  -- Step 4: Adjacent cells have equal numbers of fixed vertices (via the 1-regular matching)
  have hcell_fix_adj_eq : ∀ x ∈ H, ∀ y ∈ H, G.Adj x y →
      (cell G H x ∩ fixedFinset g).card = (cell G H y ∩ fixedFinset g).card := by
    intro x hx y hy hxy
    have hle : ∀ a ∈ H, ∀ b ∈ H, G.Adj a b →
        (cell G H a ∩ fixedFinset g).card ≤ (cell G H b ∩ fixedFinset g).card := by
      intro a ha b hb hab
      let match_ab : V → V := fun u =>
        if h : u ∈ cell G H a then
          (Finset.card_eq_one.mp (card_neighbor_cell_adj hG hH ha hb hab h)).choose
        else u
      have hmatch_prop : ∀ u ∈ cell G H a,
          match_ab u ∈ G.neighborFinset u ∩ cell G H b ∧
          ∀ w ∈ G.neighborFinset u ∩ cell G H b, w = match_ab u := by
        intro u hu
        have hspec := (Finset.card_eq_one.mp (card_neighbor_cell_adj hG hH ha hb hab hu)).choose_spec
        dsimp only [match_ab]
        rw [dite_cond_eq_true (eq_true hu)]
        set m := (Finset.card_eq_one.mp (card_neighbor_cell_adj hG hH ha hb hab hu)).choose
        refine ⟨by rw [hspec]; simp, fun w hw => by rw [hspec] at hw; exact Finset.mem_singleton.mp hw⟩
      -- `match_ab` maps `C_a ∩ Fix(g)` injectively into `C_b ∩ Fix(g)`
      have hmaps : ∀ u ∈ cell G H a ∩ fixedFinset g, match_ab u ∈ cell G H b ∩ fixedFinset g := by
        intro u hu
        rcases Finset.mem_inter.mp hu with ⟨hu_cell, hu_fix⟩
        have hgu : g u = u := by simpa [fixedFinset] using hu_fix
        obtain ⟨hm_in, hm_uniq⟩ := hmatch_prop u hu_cell
        rcases Finset.mem_inter.mp hm_in with ⟨hm_adj, hm_cell⟩
        refine Finset.mem_inter.mpr ⟨hm_cell, ?_⟩
        simp only [fixedFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        apply hm_uniq (g (match_ab u))
        refine Finset.mem_inter.mpr ⟨?_, hg_cell b hb _ hm_cell⟩
        rw [SimpleGraph.mem_neighborFinset] at hm_adj ⊢
        have hg_adj : G.Adj (g u) (g (match_ab u)) := g.map_rel_iff.mpr hm_adj
        rwa [hgu] at hg_adj
      have hinj : Set.InjOn match_ab ↑(cell G H a ∩ fixedFinset g) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have hu₁_c : u₁ ∈ cell G H a := (Finset.mem_inter.mp (Finset.mem_coe.mp hu₁)).1
        have hu₂_c : u₂ ∈ cell G H a := (Finset.mem_inter.mp (Finset.mem_coe.mp hu₂)).1
        obtain ⟨hm₁, _⟩ := hmatch_prop u₁ hu₁_c
        obtain ⟨hm₂, _⟩ := hmatch_prop u₂ hu₂_c
        rcases Finset.mem_inter.mp hm₁ with ⟨h1_adj, hm_b⟩
        rcases Finset.mem_inter.mp hm₂ with ⟨h2_adj, _⟩
        rw [← heq] at h2_adj
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (card_neighbor_cell_adj hG hH hb ha (G.adj_symm hab) hm_b)
        have h1_in : u₁ ∈ G.neighborFinset (match_ab u₁) ∩ cell G H a :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G (match_ab u₁) u₁).mpr
            (G.adj_symm ((SimpleGraph.mem_neighborFinset G u₁ (match_ab u₁)).mp h1_adj)), hu₁_c⟩
        have h2_in : u₂ ∈ G.neighborFinset (match_ab u₁) ∩ cell G H a :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G (match_ab u₁) u₂).mpr
            (G.adj_symm ((SimpleGraph.mem_neighborFinset G u₂ (match_ab u₁)).mp h2_adj)), hu₂_c⟩
        rw [hw] at h1_in h2_in
        exact (Finset.mem_singleton.mp h1_in).trans (Finset.mem_singleton.mp h2_in).symm
      exact Finset.card_le_card_of_injOn match_ab hmaps hinj
    exact le_antisymm (hle x hx y hy hxy) (hle y hy x hx (G.adj_symm hxy))
  -- Since `H` has diameter 2 (any non-adjacent pair has a common neighbor in `H`), ALL cells share the same fixed count
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hH.card_eq]; omega : 0 < H.card)
  have hcell_const : ∀ x ∈ H,
      (cell G H x ∩ fixedFinset g).card = (cell G H x₀ ∩ fixedFinset g).card := by
    intro x hx
    by_cases hxeq : x = x₀
    · subst hxeq; rfl
    by_cases hadj : G.Adj x x₀
    · exact hcell_fix_adj_eq x hx x₀ hx₀ hadj
    · obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
        rw [hH.nonadj_common x hx x₀ hx₀ hxeq hadj]; omega :
        0 < (G.neighborFinset x ∩ G.neighborFinset x₀ ∩ H).card)
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
      exact (hcell_fix_adj_eq x hx y hy.2 hy.1.1).trans
        (hcell_fix_adj_eq y hy.2 x₀ hx₀ (G.adj_symm hy.1.2))
  -- Compute `a_0(g) = 9 + 9 * m` where `m = |C_{x₀} ∩ Fix(g)| ∈ {4, 10}`
  have ha0_eq : a0 g = 9 + 9 * (cell G H x₀ ∩ fixedFinset g).card := by
    have hdisj : Disjoint H (fixedFinset g \ H) := Finset.disjoint_sdiff
    have hunion : H ∪ (fixedFinset g \ H) = fixedFinset g := by
      ext v
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (hvH | ⟨hvF, _⟩)
        · simp [fixedFinset, hfix v hvH]
        · exact hvF
      · intro hvF
        by_cases hvH : v ∈ H
        · exact Or.inl hvH
        · exact Or.inr ⟨hvF, hvH⟩
    have hcard_split : a0 g = 9 + (fixedFinset g \ H).card := by
      conv_lhs => rw [← card_fixedFinset, ← hunion]
      rw [Finset.card_union_of_disjoint hdisj, hH.card_eq]
    -- Partition `fixedFinset g \ H` by `cellAnchor` into `cell G H x ∩ fixedFinset g`
    have hpart : (fixedFinset g \ H).card = ∑ x ∈ H, (cell G H x ∩ fixedFinset g).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := cellAnchor hG hH) (t := H) (fun u hu =>
        cellAnchor_mem hG hH (Finset.mem_sdiff.mp hu).2)]
      apply Finset.sum_congr rfl
      intro x hx
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter,
        mem_cell_iff_cellAnchor hG hH hx]
      tauto
    rw [hcard_split, hpart, Finset.sum_congr rfl hcell_const, Finset.sum_const,
      smul_eq_mul, hH.card_eq]
  rcases hcell_fix_vals x₀ hx₀ with hm4 | hm10
  · -- `a0 g = 45`, `a1 g = 0` contradicts `7 ∣ (4 * a0 + a1 - 18) = 162`
    exfalso
    have hdvd7 := dvd_seven_of_order_three hG g hg3
    rw [ha0_eq, hm4, ha1_zero] at hdvd7
    omega
  · -- `a0 g = 99`, hence `g = Iso.refl`
    have h99 : a0 g = 99 := by omega
    have hall : fixedFinset g = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [card_fixedFinset, h99, hG.card_eq])
    ext v
    have hv : v ∈ fixedFinset g := by rw [hall]; exact Finset.mem_univ v
    simpa [fixedFinset] using hv

/-- **Headline Theorem**: Any nontrivial order-3 automorphism `g` of Conway-99 stabilizing
an induced `L_2(3)` subgraph `H` is fixed-point-free on the entire 99-vertex graph
(`∀ v, g v ≠ v`, and hence `a_0(g) = 0`). -/
theorem conway99_order3_stabilizing_L23_fixed_point_free (hG : IsConway99 G)
    {H : Finset V} (hH : IsInducedL23 G H) (g : G ≃g G)
    (hg3 : ∀ v : V, g (g (g v)) = v) (hg_ne : g ≠ Iso.refl)
    (hstab : ∀ x ∈ H, g x ∈ H) :
    (∀ v : V, g v ≠ v) ∧ a0 g = 0 := by
  -- Restrict `g` to an order-3 automorphism `gH` of `G.induce H`
  have hstab_inv : ∀ x ∈ H, g.symm x ∈ H := by
    intro x hx
    have h2 : g (g x) ∈ H := hstab (g x) (hstab x hx)
    have heq : g.symm x = g (g x) := by
      apply g.injective
      rw [g.apply_symm_apply, hg3 x]
    rwa [heq]
  let gH : G.induce (H : Set V) ≃g G.induce (H : Set V) :=
    { toFun := fun x => ⟨g x.1, hstab x.1 x.2⟩
      invFun := fun x => ⟨g.symm x.1, hstab_inv x.1 x.2⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (g.apply_symm_apply x.1)
      map_rel_iff' := fun {x y} => g.map_rel_iff }
  have hgH_ne : gH ≠ Iso.refl := by
    intro h
    apply hg_ne
    apply conway99_order3_fixing_L23_pointwise_eq_refl hG hH g hg3
    intro x hx
    have hx' : gH ⟨x, hx⟩ = ⟨x, hx⟩ := by rw [h]; rfl
    exact congrArg Subtype.val hx'
  -- Conjugate `gH` to an order-3 automorphism `σ` of `rook3`
  obtain ⟨e⟩ := inducedL23_iso_rook3 hH
  let σ : rook3 ≃g rook3 := (e.trans gH).trans e.symm
  have hσ3 : ∀ p, σ (σ (σ p)) = p := by
    intro p
    simp only [σ, RelIso.trans_apply, e.apply_symm_apply]
    have hgH3 : ∀ y : {x : V // x ∈ (H : Set V)}, gH (gH (gH y)) = y := fun y =>
      Subtype.ext (hg3 y.1)
    rw [hgH3, e.symm_apply_apply]
  have hσ_ne : σ ≠ Iso.refl := by
    intro h
    apply hgH_ne
    ext x
    have h1 := congrArg (fun φ => e (φ (e.symm x))) h
    simpa [σ, RelIso.trans_apply] using h1
  have hσ_fpf : ∀ p, σ p ≠ p := (rook3_order3_classification σ hσ3 hσ_ne).1
  -- Therefore `g` has no fixed points in `H`
  have hg_fpf_H : ∀ x ∈ H, g x ≠ x := by
    intro x hx hgx
    have hp := hσ_fpf (e.symm ⟨x, hx⟩)
    apply hp
    simp only [σ, RelIso.trans_apply, e.apply_symm_apply]
    have : gH ⟨x, hx⟩ = ⟨x, hx⟩ := Subtype.ext hgx
    rw [this]
  -- Extend fixed-point-freeness to all of `V` via the unique `cellAnchor` in `H`
  have hg_fpf_V : ∀ v : V, g v ≠ v := by
    intro v hgv
    by_cases hvH : v ∈ H
    · exact hg_fpf_H v hvH hgv
    · let x := cellAnchor hG hH v
      have hxH : x ∈ H := cellAnchor_mem hG hH hvH
      have hvx : G.Adj v x := cellAnchor_adj hG hH hvH
      have hvgx : G.Adj v (g x) := by rw [← hgv]; exact g.map_rel_iff.mpr hvx
      have hgx_eq : g x = x := (cellAnchor_eq_of_adj hG hH hvH (hstab x hxH) hvgx).symm
      exact hg_fpf_H x hxH hgx_eq
  refine ⟨hg_fpf_V, ?_⟩
  rw [a0, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact hg_fpf_V v hv

end Conway99Order3

end Graphs.Conway99
