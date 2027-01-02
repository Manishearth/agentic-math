import Graphs.Conway99.P2V0Kernel50
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Conway-99 `p = 2` Index-Sharing `q₂`-Pair Zero-Cross Lemma

Formalizes the zero-computer `p = 2` (`InvolutionFrame`) Index-Sharing Zero-Cross Lemma in pure
integer/combinatorial arithmetic (**zero floating point, zero `ℝ`, zero `native_decide`, zero
`sorry`, zero extra axioms**):

For **ANY** involution frame `F : InvolutionFrame G t` of **ANY** Conway-99 graph `G`, **ANY**
`N(v₀)`-edge index `a : Fin 7`, and **ANY** `q₂`-pair `(u, v)` of `Γ₂(v₀)` `t`-orbits that both
touch `a` (`orbitTouch a u = true`, `orbitTouch a v = true`, `IsOrbitQ2 F u v` — covering **both**
`|pair(u) ∩ pair(v)| = 1` and `|pair(u) ∩ pair(v)| = 2`, regardless of representative orientation):

1. `u ≠ v`, and there are **exactly `10`** other `a`-touching orbits `w : Fin 42`
   (`p2_other_touching_orbit_card`).
2. Because `orbitQ_sum_cn F a u` fixes `∑_{w : touch(a, w)} Q(u, w) = 2` and `Q(u, v) = 2`
   already saturates the sum (with `Q(u, w) ≥ 0`), **every** `a`-touching orbit `w ∉ {u, v}`
   satisfies `Q(w, u) = Q(w, v) = 0`, `s(w, u) = o(w, u) = s(w, v) = o(w, v) = 0` (`40` zero
   literals per pair), and zero edges between `orbitSet F w` and `orbitSet F u ∪ orbitSet F v`
   (`p2_indexSharing_q2_zero_other_touching`).
3. Consequently, **any** two distinct `q₂`-pairs `(u₁, v₁)` and `(u₂, v₂)` both sharing index `a`
   are pairwise disjoint (`4` distinct orbits) and have **zero** cross-edges across all `4`
   cross-pairs (`p2_two_indexSharing_q2_pairs_zero_cross`).
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section P2IndexSharingZeroCross

/-- Every `N(v₀)`-edge index `a : Fin 7` touches exactly `12` `Γ₂(v₀)` `t`-orbits. -/
private lemma p2_orbitTouch_card (a : Fin 7) :
    ((Finset.univ : Finset (Fin 42)).filter fun w => orbitTouch a w = true).card = 12 :=
  (by decide : ∀ i : Fin 7,
    ((Finset.univ : Finset (Fin 42)).filter fun w => orbitTouch i w = true).card = 12) a

/-- For any `a : Fin 7` and any two distinct `a`-touching orbits `u ≠ v : Fin 42`, exactly `10`
other orbits `w : Fin 42` touch `a`. -/
theorem p2_other_touching_orbit_card (a : Fin 7) {u v : Fin 42} (huv : u ≠ v)
    (hu : orbitTouch a u = true) (hv : orbitTouch a v = true) :
    ((Finset.univ : Finset (Fin 42)).filter fun w =>
      orbitTouch a w = true ∧ w ≠ u ∧ w ≠ v).card = 10 := by
  let S : Finset (Fin 42) := Finset.univ.filter fun w => orbitTouch a w = true
  have hS : S.card = 12 := p2_orbitTouch_card a
  have hsub : ({u, v} : Finset (Fin 42)) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  have heq : (Finset.univ.filter fun w => orbitTouch a w = true ∧ w ≠ u ∧ w ≠ v) =
      S \ {u, v} := by
    ext w
    simp [S]
  rw [heq, Finset.card_sdiff_of_subset hsub, hS, Finset.card_pair huv]

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- Vanishing `orbitQNat F u v = 0` eliminates every edge between `orbitSet F u` and
`orbitSet F v`, and in particular forces `orbitSame F u v = 0` and `orbitOpp F u v = 0`. -/
lemma p2_no_edges_of_orbitQNat_eq_zero (F : InvolutionFrame G t) {u v : Fin 42}
    (h0 : orbitQNat F u v = 0) :
    (∀ x ∈ orbitSet F u, ∀ y ∈ orbitSet F v, ¬ G.Adj x y) ∧
    orbitSame F u v = 0 ∧ orbitOpp F u v = 0 := by
  have hrep : ∀ y ∈ orbitSet F v, ¬ G.Adj (orbitRep F u) y := by
    intro y hy hadj
    have hmem : y ∈ G.neighborFinset (orbitRep F u) ∩ orbitSet F v :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hy⟩
    exact (Finset.card_eq_zero.mp h0 ▸ Finset.notMem_empty y) hmem
  have hall : ∀ x ∈ orbitSet F u, ∀ y ∈ orbitSet F v, ¬ G.Adj x y := by
    intro x hx y hy hadj
    simp only [orbitSet, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hrep y hy hadj
    · have hadj' : G.Adj (orbitRep F u) (t y) := by
        have h := t.map_rel_iff.mpr hadj
        rwa [F.ht2] at h
      exact hrep (t y) ((orbitSet_t_mem F v).mpr hy) hadj'
  refine ⟨hall, ?_, ?_⟩
  · have hna : ¬ G.Adj (orbitRep F u) (orbitRep F v) :=
      hrep (orbitRep F v) (by simp [orbitSet])
    simp [orbitSame, hna]
  · have hna : ¬ G.Adj (orbitRep F u) (t (orbitRep F v)) :=
      hrep (t (orbitRep F v)) (by simp [orbitSet])
    simp [orbitOpp, hna]

/-- Core one-sided saturation: if `(u, v)` is a `q₂`-pair both touching `a`, then `Q(u, w) = 0`
for every `a`-touching orbit `w ≠ v` (including `w = u`). -/
lemma p2_orbitQNat_eq_zero_of_indexSharing_q2 (F : InvolutionFrame G t) {a : Fin 7}
    {u v w : Fin 42} (hu : orbitTouch a u = true) (hv : orbitTouch a v = true)
    (hq : IsOrbitQ2 F u v) (hw : orbitTouch a w = true) (hwv : w ≠ v) :
    orbitQNat F u w = 0 := by
  have hsum := orbitQ_sum_cn F a u
  rw [ite_eq_left hu] at hsum
  have hqv : orbitQ F u v = 2 := by
    rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u v).mp hq]
    norm_num
  let g : Fin 42 → ℤ := fun x => if orbitTouch a x then orbitQ F u x else 0
  have hgnn : ∀ x : Fin 42, 0 ≤ g x := fun x => by
    dsimp only [g]
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  have hv_mem : v ∈ (Finset.univ : Finset (Fin 42)) := Finset.mem_univ v
  have hw_mem : w ∈ (Finset.univ : Finset (Fin 42)).erase v :=
    Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩
  have hgv : g v = 2 := by simp [g, hv, hqv]
  have hsplit : g v + (g w + ∑ x ∈ ((Finset.univ : Finset (Fin 42)).erase v).erase w, g x) = 2 := by
    rw [Finset.add_sum_erase _ _ hw_mem, Finset.add_sum_erase _ _ hv_mem]
    exact hsum
  have hrest : 0 ≤ ∑ x ∈ ((Finset.univ : Finset (Fin 42)).erase v).erase w, g x :=
    Finset.sum_nonneg fun x _ => hgnn x
  have hgw0 : g w = 0 := by linarith [hgnn w]
  simp only [g, hw, ↓reduceIte, orbitQ] at hgw0
  exact_mod_cast hgw0

/-- **Index-Sharing Zero-Cross Lemma:**
For any `q₂`-pair `(u, v)` sharing `N(v₀)`-edge index `a : Fin 7` (both `|∩| = 1` and `|∩| = 2`):
1. `u ≠ v`;
2. Every other `a`-touching orbit `w ∉ {u, v}` (all `10` of them, cf. `p2_other_touching_orbit_card`)
   has `orbitQNat F w u = orbitQNat F w v = 0`, `orbitSame F w u = orbitOpp F w u = 0`,
   `orbitSame F w v = orbitOpp F w v = 0`, and zero graph edges to `orbitSet F u ∪ orbitSet F v`. -/
theorem p2_indexSharing_q2_zero_other_touching (F : InvolutionFrame G t) {a : Fin 7}
    {u v : Fin 42} (hu : orbitTouch a u = true) (hv : orbitTouch a v = true)
    (hq : IsOrbitQ2 F u v) :
    u ≠ v ∧
    (∀ w : Fin 42, orbitTouch a w = true → w ≠ u → w ≠ v →
      orbitQNat F w u = 0 ∧ orbitQNat F w v = 0 ∧
      orbitSame F w u = 0 ∧ orbitOpp F w u = 0 ∧
      orbitSame F w v = 0 ∧ orbitOpp F w v = 0 ∧
      (∀ x ∈ orbitSet F w, ∀ y ∈ orbitSet F u, ¬ G.Adj x y) ∧
      (∀ x ∈ orbitSet F w, ∀ y ∈ orbitSet F v, ¬ G.Adj x y)) := by
  have huv : u ≠ v := by
    intro h; subst h
    have h2 := (isOrbitQ2_iff_orbitQNat_eq_two F u u).mp hq
    rw [orbitQNat_self_eq_zero] at h2
    omega
  refine ⟨huv, fun w hw hwu hwv => ?_⟩
  have hwu0 : orbitQNat F w u = 0 := by
    rw [orbitQNat_symm]
    exact p2_orbitQNat_eq_zero_of_indexSharing_q2 F hu hv hq hw hwv
  have hwv0 : orbitQNat F w v = 0 := by
    rw [orbitQNat_symm]
    exact p2_orbitQNat_eq_zero_of_indexSharing_q2 F hv hu (isOrbitQ2_symm F hq) hw hwu
  obtain ⟨heu, hsu, hou⟩ := p2_no_edges_of_orbitQNat_eq_zero F hwu0
  obtain ⟨hev, hsv, hov⟩ := p2_no_edges_of_orbitQNat_eq_zero F hwv0
  exact ⟨hwu0, hwv0, hsu, hou, hsv, hov, heu, hev⟩

/-- **Zero Cross-Edges Between Any Two `q₂`-Pairs Sharing Index `a`:**
Any two distinct `q₂`-pairs `(u₁, v₁)` and `(u₂, v₂)` whose four orbits all touch `a : Fin 7`
consist of four pairwise-distinct orbits and have zero cross-edges across all four cross-pairs
(`orbitQNat = 0`, `orbitSame = 0`, `orbitOpp = 0`, and no edges between their orbit sets). -/
theorem p2_two_indexSharing_q2_pairs_zero_cross (F : InvolutionFrame G t) {a : Fin 7}
    {u₁ v₁ u₂ v₂ : Fin 42}
    (hu₁ : orbitTouch a u₁ = true) (hv₁ : orbitTouch a v₁ = true)
    (hu₂ : orbitTouch a u₂ = true) (hv₂ : orbitTouch a v₂ = true)
    (hq₁ : IsOrbitQ2 F u₁ v₁) (hq₂ : IsOrbitQ2 F u₂ v₂)
    (hu₂_ne_u₁ : u₂ ≠ u₁) (hu₂_ne_v₁ : u₂ ≠ v₁) :
    (u₁ ≠ v₁ ∧ u₂ ≠ v₂ ∧ u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂) ∧
    (∀ p ∈ ({u₁, v₁} : Finset (Fin 42)), ∀ q ∈ ({u₂, v₂} : Finset (Fin 42)),
      orbitQNat F p q = 0 ∧ orbitSame F p q = 0 ∧ orbitOpp F p q = 0 ∧
      (∀ x ∈ orbitSet F p, ∀ y ∈ orbitSet F q, ¬ G.Adj x y)) := by
  have h1 := p2_indexSharing_q2_zero_other_touching F hu₁ hv₁ hq₁
  have h2 := p2_indexSharing_q2_zero_other_touching F hu₂ hv₂ hq₂
  have hq₂_nat : orbitQNat F u₂ v₂ = 2 := (isOrbitQ2_iff_orbitQNat_eq_two F u₂ v₂).mp hq₂
  have hv₂_ne_u₁ : v₂ ≠ u₁ := by
    intro h; subst h
    have h0 := (h1.2 u₂ hu₂ h2.1 hu₂_ne_v₁).1
    omega
  have hv₂_ne_v₁ : v₂ ≠ v₁ := by
    intro h; subst h
    have h0 := (h1.2 u₂ hu₂ hu₂_ne_u₁ h2.1).2.1
    omega
  have h11 : orbitQNat F u₁ u₂ = 0 := by rw [orbitQNat_symm]; exact (h1.2 u₂ hu₂ hu₂_ne_u₁ hu₂_ne_v₁).1
  have h12 : orbitQNat F u₁ v₂ = 0 := by rw [orbitQNat_symm]; exact (h1.2 v₂ hv₂ hv₂_ne_u₁ hv₂_ne_v₁).1
  have h21 : orbitQNat F v₁ u₂ = 0 := by rw [orbitQNat_symm]; exact (h1.2 u₂ hu₂ hu₂_ne_u₁ hu₂_ne_v₁).2.1
  have h22 : orbitQNat F v₁ v₂ = 0 := by rw [orbitQNat_symm]; exact (h1.2 v₂ hv₂ hv₂_ne_u₁ hv₂_ne_v₁).2.1
  refine ⟨⟨h1.1, h2.1, hu₂_ne_u₁.symm, hv₂_ne_u₁.symm, hu₂_ne_v₁.symm, hv₂_ne_v₁.symm⟩, ?_⟩
  intro p hp q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  have hpq0 : orbitQNat F p q = 0 := by
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> assumption
  obtain ⟨he, hs, ho⟩ := p2_no_edges_of_orbitQNat_eq_zero F hpq0
  exact ⟨hpq0, hs, ho, he⟩

end P2IndexSharingZeroCross

end Graphs.Conway99
