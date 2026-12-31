import Mathlib.Algebra.Order.Group.End
import Graphs.Conway99.L23Order3

/-!
# `p = 3` Case-1 Orbit Frames, Class-`3A`/`3B` `L_2(3)` Bijections, and `H#52`/`H#122`/`H#121`

Building on `Graphs.Conway99.L23Order3` (`rook3`, `rook3_order3_classification`,
`conway99_order3_fixing_L23_pointwise_eq_refl`), this module formalizes the complete orbit-level
classification of `g`-stabilized induced `L_2(3)` subgraphs for a `p = 3` Case-1 automorphism
`g ∈ Aut(G)` (`g^3 = 1`, `Fix(g) = ∅`, `a_1(g) = 18`):

1. **Abstract `Q = 2` Triangle Graph & `9 / 27` Holonomy Dichotomy**
   (`q2TriGraph`, `q2TriGraph_violates_lambda1`, `q2TriGraph_holonomy_counts`,
   `q2TriGraph_iso_l23_iff`): `q2TriGraph m₀₁ m₁₂ m₀₂ ≃g rook3 ↔ m₀₁ + m₁₂ = m₀₂`.
2. **`p = 3` Case-1 Coordinate Frame** (`P3Case1Frame`, `exists_p3Case1Frame`): decomposes all
   `99` vertices into `6` triangle orbits `T` and `27` independent orbits `I`.
3. **Class `3A` ↔ Triangle in `H_6`** (`h6_triangle_holonomy_zero`, `class3A_iff_h6_triangle`):
   a `g`-stabilized Class-`3A` induced `L_2(3)` exists iff the `6`-vertex `T`-quotient `H_6`
   contains a triangle (whose edge-shift holonomy is automatically `0`).
4. **Class `3B` ↔ `Q = 2` Triangle in `I`** (`class3B_iff_q2_triangle`,
   `q2_triangle_x_row_sum_eq_one`, `no_stabilized_l23_of_k3_free`): a `g`-stabilized Class-`3B`
   induced `L_2(3)` exists iff the `27`-vertex `Q = 2` quotient `q2IGraph` contains a triangle
   (forcing missing-shift holonomy `0` and `X`-row-sum `= 1` across every `T`-orbit).
5. **Concrete `H#52` (`C_6`), `H#122` (`K_{3,3}`), and `H#121` (`K_3 □ K_2`)**
   (`h52_no_class3A`, `h122_no_class3A`, `h121Graph_two_disjoint_triangles`): proves `H#52` and
   `H#122` host zero Class-`3A` `g`-stabilized `L_2(3)`s while `H#121` hosts two disjoint
   triangles.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section L23Class3B

/-! ### Helper Bridges on `rook3` and `IsInducedL23` -/

private lemma rook3_adj_common (p q : Fin 3 × Fin 3) (h : rook3.Adj p q) :
    (rook3.neighborFinset p ∩ rook3.neighborFinset q).card = 1 := by
  revert p q h; decide

private lemma rook3_nonadj_common (p q : Fin 3 × Fin 3) (hne : p ≠ q) (h : ¬ rook3.Adj p q) :
    (rook3.neighborFinset p ∩ rook3.neighborFinset q).card = 2 := by
  revert p q hne h; decide

lemma isInducedL23_iff_iso_rook3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    IsInducedL23 G H ↔ Nonempty (G.induce (H : Set V) ≃g rook3) := by
  constructor
  · exact fun hH => (inducedL23_iso_rook3 hH).map RelIso.symm
  · rintro ⟨e⟩
    have hcard : H.card = 9 := by
      have := Fintype.card_congr e.toEquiv
      simpa using this
    have hdeg_bij : ∀ x : ↥(H : Set V),
        (G.neighborFinset x.1 ∩ H).card = (rook3.neighborFinset (e x)).card := by
      intro x
      refine Finset.card_bij (fun y hy => e ⟨y, (Finset.mem_inter.mp hy).2⟩) ?_ ?_ ?_
      · intro y hy
        rcases Finset.mem_inter.mp hy with ⟨hxy, hyH⟩
        exact (SimpleGraph.mem_neighborFinset rook3 _ _).mpr
          (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset G _ _).mp hxy))
      · intro y₁ hy₁ y₂ hy₂ heq
        exact congrArg Subtype.val (e.injective heq)
      · intro q hq
        refine ⟨(e.symm q).1, Finset.mem_inter.mpr ⟨?_, (e.symm q).2⟩, by simp⟩
        have hrel : rook3.Adj (e x) (e (e.symm q)) := by
          simpa using (SimpleGraph.mem_neighborFinset rook3 _ _).mp hq
        exact (SimpleGraph.mem_neighborFinset G _ _).mpr (e.map_rel_iff.mp hrel)
    have hcn_bij : ∀ x y : ↥(H : Set V),
        (G.neighborFinset x.1 ∩ G.neighborFinset y.1 ∩ H).card =
          (rook3.neighborFinset (e x) ∩ rook3.neighborFinset (e y)).card := by
      intro x y
      refine Finset.card_bij (fun z hz => e ⟨z, (Finset.mem_inter.mp hz).2⟩) ?_ ?_ ?_
      · intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hxy, hzH⟩
        rcases Finset.mem_inter.mp hxy with ⟨hxz, hyz⟩
        exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset rook3 _ _).mpr
              (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset G _ _).mp hxz)),
           (SimpleGraph.mem_neighborFinset rook3 _ _).mpr
              (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset G _ _).mp hyz))⟩
      · intro z₁ _ z₂ _ heq
        exact congrArg Subtype.val (e.injective heq)
      · intro q hq
        rcases Finset.mem_inter.mp hq with ⟨hqx, hqy⟩
        refine ⟨(e.symm q).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, (e.symm q).2⟩,
          by simp⟩
        · have hrel : rook3.Adj (e x) (e (e.symm q)) := by
            simpa using (SimpleGraph.mem_neighborFinset rook3 _ _).mp hqx
          exact (SimpleGraph.mem_neighborFinset G _ _).mpr (e.map_rel_iff.mp hrel)
        · have hrel : rook3.Adj (e y) (e (e.symm q)) := by
            simpa using (SimpleGraph.mem_neighborFinset rook3 _ _).mp hqy
          exact (SimpleGraph.mem_neighborFinset G _ _).mpr (e.map_rel_iff.mp hrel)
    refine ⟨hcard, ?_, ?_, ?_⟩
    · intro x hx
      rw [hdeg_bij ⟨x, hx⟩, card_rook3_neighbor]
    · intro x hx y hy hadj
      rw [hcn_bij ⟨x, hx⟩ ⟨y, hy⟩]
      exact rook3_adj_common _ _ (e.map_rel_iff.mpr hadj)
    · intro x hx y hy hne hna
      rw [hcn_bij ⟨x, hx⟩ ⟨y, hy⟩]
      refine rook3_nonadj_common _ _ (fun h => hne (congrArg Subtype.val (e.injective h))) ?_
      intro hadj; exact hna (e.map_rel_iff.mp hadj)

/-- For a Class-`3A` order-`3` automorphism `σ` of `rook3`, either all orbits are rows (giving a
column triangle transversal) or all orbits are columns (giving a row triangle transversal). -/
private lemma rook3_class3A_transversal (σ : rook3 ≃g rook3)
    (hσ3 : ∀ p, σ (σ (σ p)) = p) (h3A : ∀ p, rook3.Adj p (σ p)) :
    ∃ p₀ p₁ p₂ : Fin 3 × Fin 3,
      rook3.Adj p₀ p₁ ∧ rook3.Adj p₁ p₂ ∧ rook3.Adj p₀ p₂ ∧
      ∀ p : Fin 3 × Fin 3, ∃ r k : Fin 3, p = (σ ^ k.val) (![p₀, p₁, p₂] r) := by
  have hpow : ∀ k : ℕ, ∀ p : Fin 3 × Fin 3, (σ ^ k) p = (σ^[k]) p := by
    intro k p; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Function.iterate_succ_apply']; exact congrArg σ ih
  have hrow_orb : ∀ p : Fin 3 × Fin 3, (σ p).1 = p.1 →
      ∀ x : Fin 3 × Fin 3, x.1 = p.1 →
        (σ x).1 = p.1 ∧ ∃ k : Fin 3, x = (σ ^ k.val) p := by
    intro p hp
    have hp1 : p ≠ σ p := (h3A p).1
    have hp2_adj0 : rook3.Adj (σ (σ p)) p := by
      have := h3A (σ (σ p)); rwa [hσ3 p] at this
    have hp2_adj1 : rook3.Adj (σ (σ p)) (σ p) := (h3A (σ p)).symm
    have hrow2 : (σ (σ p)).1 = p.1 := by
      have h0 := hp2_adj0.2
      have h1 := hp2_adj1.2
      rcases h0 with hr | hc
      · exact hr
      · rcases h1 with hr' | hc'
        · exact hr'.trans hp
        · exfalso
          exact hp1 (Prod.ext hp.symm (hc.symm.trans hc'))
    have hne02 : p ≠ σ (σ p) := hp2_adj0.1.symm
    have hne12 : σ p ≠ σ (σ p) := (h3A (σ p)).1
    have hcov : ∀ x : Fin 3 × Fin 3, x.1 = p.1 → x = p ∨ x = σ p ∨ x = σ (σ p) := by
      intro x hx
      have hc1 : (σ p).2 ≠ p.2 := fun h => hp1 (Prod.ext hp.symm h.symm)
      have hc2 : (σ (σ p)).2 ≠ p.2 := fun h => hne02 (Prod.ext hrow2.symm h.symm)
      have hc12 : (σ p).2 ≠ (σ (σ p)).2 := fun h => hne12 (Prod.ext (hp.trans hrow2.symm) h)
      have h3c : x.2 = p.2 ∨ x.2 = (σ p).2 ∨ x.2 = (σ (σ p)).2 := by
        omega
      rcases h3c with h | h | h
      · exact Or.inl (Prod.ext hx h)
      · exact Or.inr (Or.inl (Prod.ext (hx.trans hp.symm) h))
      · exact Or.inr (Or.inr (Prod.ext (hx.trans hrow2.symm) h))
    intro x hx
    rcases hcov x hx with rfl | rfl | rfl
    · exact ⟨hp, 0, by simp⟩
    · exact ⟨hrow2, 1, by simp⟩
    · exact ⟨by rw [hσ3 p], 2, by rw [hpow]; rfl⟩
  have hcol_orb : ∀ q : Fin 3 × Fin 3, (σ q).2 = q.2 →
      ∀ x : Fin 3 × Fin 3, x.2 = q.2 →
        (σ x).2 = q.2 ∧ ∃ k : Fin 3, x = (σ ^ k.val) q := by
    intro q hq
    have hq1 : q ≠ σ q := (h3A q).1
    have hq2_adj0 : rook3.Adj (σ (σ q)) q := by
      have := h3A (σ (σ q)); rwa [hσ3 q] at this
    have hq2_adj1 : rook3.Adj (σ (σ q)) (σ q) := (h3A (σ q)).symm
    have hcol2 : (σ (σ q)).2 = q.2 := by
      have h0 := hq2_adj0.2
      have h1 := hq2_adj1.2
      rcases h0 with hr | hc
      · rcases h1 with hr' | hc'
        · exfalso; exact hq1 (Prod.ext (hr.symm.trans hr') hq.symm)
        · exact hc'.trans hq
      · exact hc
    have hne02 : q ≠ σ (σ q) := hq2_adj0.1.symm
    have hne12 : σ q ≠ σ (σ q) := (h3A (σ q)).1
    have hcov : ∀ x : Fin 3 × Fin 3, x.2 = q.2 → x = q ∨ x = σ q ∨ x = σ (σ q) := by
      intro x hx
      have hr1 : (σ q).1 ≠ q.1 := fun h => hq1 (Prod.ext h.symm hq.symm)
      have hr2 : (σ (σ q)).1 ≠ q.1 := fun h => hne02 (Prod.ext h.symm hcol2.symm)
      have hr12 : (σ q).1 ≠ (σ (σ q)).1 := fun h => hne12 (Prod.ext h (hq.trans hcol2.symm))
      have h3r : x.1 = q.1 ∨ x.1 = (σ q).1 ∨ x.1 = (σ (σ q)).1 := by
        omega
      rcases h3r with h | h | h
      · exact Or.inl (Prod.ext h hx)
      · exact Or.inr (Or.inl (Prod.ext h (hx.trans hq.symm)))
      · exact Or.inr (Or.inr (Prod.ext h (hx.trans hcol2.symm)))
    intro x hx
    rcases hcov x hx with rfl | rfl | rfl
    · exact ⟨hq, 0, by simp⟩
    · exact ⟨hcol2, 1, by simp⟩
    · exact ⟨by rw [hσ3 q], 2, by rw [hpow]; rfl⟩
  have hno_mix : ∀ p q : Fin 3 × Fin 3, (σ p).1 = p.1 → (σ q).2 = q.2 → False := by
    intro p q hp hq
    let x : Fin 3 × Fin 3 := (p.1, q.2)
    have h1 : (σ x).1 = p.1 := (hrow_orb p hp x rfl).1
    have h2 : (σ x).2 = q.2 := (hcol_orb q hq x rfl).1
    exact (h3A x).1 (Prod.ext h1.symm h2.symm)
  rcases (h3A (0, 0)).2 with h0r | h0c
  · refine ⟨(0, 0), (1, 0), (2, 0), by decide, by decide, by decide, ?_⟩
    rintro ⟨r, c⟩
    have hrow_r : (σ (r, 0)).1 = r := by
      rcases (h3A (r, 0)).2 with hr | hc
      · exact hr.symm
      · exact (hno_mix (0, 0) (r, 0) h0r.symm hc.symm).elim
    obtain ⟨_, k, hk⟩ := hrow_orb (r, 0) hrow_r (r, c) rfl
    refine ⟨r, k, ?_⟩
    fin_cases r <;> simpa using hk
  · refine ⟨(0, 0), (0, 1), (0, 2), by decide, by decide, by decide, ?_⟩
    rintro ⟨r, c⟩
    have hcol_c : (σ (0, c)).2 = c := by
      rcases (h3A (0, c)).2 with hr | hc
      · exact (hno_mix (0, c) (0, 0) hr.symm h0c.symm).elim
      · exact hc.symm
    obtain ⟨_, k, hk⟩ := hcol_orb (0, c) hcol_c (r, c) rfl
    refine ⟨c, k, ?_⟩
    fin_cases c <;> simpa using hk

/-- **Class `3A` vs. Class `3B` Orbit Dichotomy (with zero-holonomy `K_3` transversal for `3A`):**
A nontrivial order-`3` automorphism `g` stabilizing `H ≅ L_2(3)` is either Class `3A` (with a
zero-holonomy triangle transversal) or Class `3B`. -/
theorem conway99_l23_order3_class3A_or_3B {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (g : G ≃g G) (hg1 : g ≠ 1) (hg3 : g ^ 3 = 1)
    (H : Finset V) (hH : Nonempty (G.induce (H : Set V) ≃g rook3))
    (hstab : ∀ x ∈ H, g x ∈ H) :
    ((∀ x ∈ H, G.Adj x (g x)) ∧
      ∃ x₀ x₁ x₂ : V, x₀ ∈ H ∧ x₁ ∈ H ∧ x₂ ∈ H ∧
        G.Adj x₀ x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₀ x₂ ∧
        ∀ x ∈ H, ∃ r : Fin 3, ∃ k : Fin 3, x = (g ^ k.val) (![x₀, x₁, x₂] r)) ∨
    (∀ x ∈ H, ¬ G.Adj x (g x)) := by
  have hH_ind : IsInducedL23 G H := (isInducedL23_iff_iso_rook3 G H).mpr hH
  obtain ⟨e⟩ := hH
  have h3v : ∀ v : V, g (g (g v)) = v := fun v => by
    have := congrArg (fun φ : G ≃g G => φ v) hg3
    simpa [pow_succ'] using this
  let gH : G.induce (H : Set V) ≃g G.induce (H : Set V) :=
    { toFun := fun x => ⟨g x.1, hstab x.1 x.2⟩
      invFun := fun x => ⟨g (g x.1), hstab _ (hstab x.1 x.2)⟩
      left_inv := fun x => Subtype.ext (h3v x.1)
      right_inv := fun x => Subtype.ext (h3v x.1)
      map_rel_iff' := fun {_ _} => g.map_rel_iff }
  have hgH_ne : gH ≠ Iso.refl := fun h => hg1 <|
    conway99_order3_fixing_L23_pointwise_eq_refl hG hH_ind g h3v fun x hx =>
      congrArg Subtype.val (congrArg (fun φ : G.induce (H : Set V) ≃g G.induce (H : Set V) =>
        φ ⟨x, hx⟩) h)
  let σ : rook3 ≃g rook3 := (e.symm.trans gH).trans e
  have hσ_ne : σ ≠ Iso.refl := fun h => hgH_ne (RelIso.ext fun x => e.injective (by
    have := congrArg (fun ψ : rook3 ≃g rook3 => ψ (e x)) h
    simpa [σ] using this))
  have hσ_apply : ∀ p, σ p = e (gH (e.symm p)) := fun _ => rfl
  have hσ3 : ∀ p, σ (σ (σ p)) = p := fun p => by
    simp only [hσ_apply, RelIso.symm_apply_apply]
    change e ⟨g (g (g (e.symm p).1)), _⟩ = p
    have : (⟨g (g (g (e.symm p).1)), hstab _ (hstab _ (hstab _ (e.symm p).2))⟩ : ↥(H : Set V)) =
        e.symm p := Subtype.ext (h3v (e.symm p).1)
    rw [this, RelIso.apply_symm_apply]
  have hσ_pow : ∀ k : ℕ, ∀ p : Fin 3 × Fin 3,
      (e.symm ((σ ^ k) p)).1 = (g ^ k) (e.symm p).1 := by
    intro k p; induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change (e.symm (σ ((σ ^ k) p))).1 = g ((g ^ k) (e.symm p).1)
      rw [hσ_apply, RelIso.symm_apply_apply]
      exact congrArg g ih
  have hadj_iff : ∀ x : ↥(H : Set V), G.Adj x.1 (g x.1) ↔ rook3.Adj (e x) (σ (e x)) := fun x => by
    have h1 : σ (e x) = e (gH x) := by simp [σ]
    rw [h1]; exact (e.map_rel_iff (a := x) (b := gH x)).symm
  rcases (rook3_order3_classification σ hσ3 hσ_ne).2 with h3A | h3B
  · left
    refine ⟨fun x hx => (hadj_iff ⟨x, hx⟩).mpr (h3A _), ?_⟩
    obtain ⟨p₀, p₁, p₂, h01, h12, h02, hcov⟩ := rook3_class3A_transversal σ hσ3 h3A
    refine ⟨(e.symm p₀).1, (e.symm p₁).1, (e.symm p₂).1,
      (e.symm p₀).2, (e.symm p₁).2, (e.symm p₂).2,
      e.symm.map_rel_iff.mpr h01, e.symm.map_rel_iff.mpr h12, e.symm.map_rel_iff.mpr h02, ?_⟩
    intro x hx
    obtain ⟨r, k, hrk⟩ := hcov (e ⟨x, hx⟩)
    refine ⟨r, k, ?_⟩
    have hx' : x = (e.symm ((σ ^ k.val) (![p₀, p₁, p₂] r))).1 := by
      rw [← hrk, RelIso.symm_apply_apply]
    rw [hx', hσ_pow]
    fin_cases r <;> rfl
  · right
    exact fun x hx => fun hadj => h3B (e ⟨x, hx⟩) ((hadj_iff ⟨x, hx⟩).mp hadj)

/-! ### Section 1: Abstract `Q = 2` Triangle Graph & Exact `9 / 27` Holonomy Dichotomy -/

/-- The `9`-vertex `ℤ/3`-equivariant graph on `Fin 3 × Fin 3` (`3` independent orbits `r : Fin 3`,
shift `s : Fin 3`) determined by missing shifts `(m₀₁, m₁₂, m₀₂) : Fin 3 × Fin 3 × Fin 3`:
for distinct orbits `r₁ < r₂`, `(r₁, s₁) ~ (r₂, s₂)` iff `s₂ ≠ s₁ + m_{r₁, r₂}`. -/
def q2TriGraph (m₀₁ m₁₂ m₀₂ : Fin 3) : SimpleGraph (Fin 3 × Fin 3) where
  Adj p q :=
    (p.1 = 0 ∧ q.1 = 1 ∧ q.2 ≠ p.2 + m₀₁) ∨ (p.1 = 1 ∧ q.1 = 0 ∧ p.2 ≠ q.2 + m₀₁) ∨
    (p.1 = 1 ∧ q.1 = 2 ∧ q.2 ≠ p.2 + m₁₂) ∨ (p.1 = 2 ∧ q.1 = 1 ∧ p.2 ≠ q.2 + m₁₂) ∨
    (p.1 = 0 ∧ q.1 = 2 ∧ q.2 ≠ p.2 + m₀₂) ∨ (p.1 = 2 ∧ q.1 = 0 ∧ p.2 ≠ q.2 + m₀₂)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
      ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp_all⟩

instance (m₀₁ m₁₂ m₀₂ : Fin 3) : DecidableRel (q2TriGraph m₀₁ m₁₂ m₀₂).Adj := fun p q =>
  inferInstanceAs (Decidable (
    (p.1 = 0 ∧ q.1 = 1 ∧ q.2 ≠ p.2 + m₀₁) ∨ (p.1 = 1 ∧ q.1 = 0 ∧ p.2 ≠ q.2 + m₀₁) ∨
    (p.1 = 1 ∧ q.1 = 2 ∧ q.2 ≠ p.2 + m₁₂) ∨ (p.1 = 2 ∧ q.1 = 1 ∧ p.2 ≠ q.2 + m₁₂) ∨
    (p.1 = 0 ∧ q.1 = 2 ∧ q.2 ≠ p.2 + m₀₂) ∨ (p.1 = 2 ∧ q.1 = 0 ∧ p.2 ≠ q.2 + m₀₂)))

/-- When `m₀₁ + m₁₂ = m₀₂`, `q2TriGraph m₀₁ m₁₂ m₀₂` is explicitly isomorphic to `rook3` via
`(r, s) ↦ ((s - off r) - r, (s - off r) + r)` where `off = ![0, m₀₁, m₀₂]`. -/
def q2TriGraphIsoL23 {m₀₁ m₁₂ m₀₂ : Fin 3} (hhol : m₀₁ + m₁₂ = m₀₂) :
    q2TriGraph m₀₁ m₁₂ m₀₂ ≃g rook3 := by
  let off : Fin 3 → Fin 3 := ![0, m₀₁, m₀₂]
  let toF : Fin 3 × Fin 3 → Fin 3 × Fin 3 := fun p => (p.2 - off p.1 - p.1, p.2 - off p.1 + p.1)
  let invF : Fin 3 × Fin 3 → Fin 3 × Fin 3 := fun q =>
    let r := (2 : Fin 3) * (q.2 - q.1)
    let s' := (2 : Fin 3) * (q.1 + q.2)
    (r, s' + off r)
  have hli : ∀ r s : Fin 3, (2 : Fin 3) * ((s + r) - (s - r)) = r ∧
      (2 : Fin 3) * ((s - r) + (s + r)) = s := by
    intro r s; fin_cases r <;> fin_cases s <;> decide
  have hri : ∀ a b : Fin 3,
      (2 : Fin 3) * (a + b) - (2 : Fin 3) * (b - a) = a ∧
      (2 : Fin 3) * (a + b) + (2 : Fin 3) * (b - a) = b := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hadj0 : ∀ r₁ r₂ s₁ s₂ : Fin 3,
      rook3.Adj (s₁ - r₁, s₁ + r₁) (s₂ - r₂, s₂ + r₂) ↔ r₁ ≠ r₂ ∧ s₁ ≠ s₂ := by
    intro r₁ r₂ s₁ s₂; fin_cases r₁ <;> fin_cases r₂ <;> fin_cases s₁ <;> fin_cases s₂ <;> decide
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨r, s⟩ => by
        dsimp only [toF, invF]
        have h := hli r (s - off r)
        rw [h.1, h.2, sub_add_cancel]
      right_inv := fun ⟨a, b⟩ => by
        dsimp only [toF, invF]
        rw [add_sub_cancel_right]
        have h := hri a b
        exact Prod.ext h.1 h.2
      map_rel_iff' := by
        rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
        change rook3.Adj (s₁ - off r₁ - r₁, s₁ - off r₁ + r₁)
          (s₂ - off r₂ - r₂, s₂ - off r₂ + r₂) ↔ (q2TriGraph m₀₁ m₁₂ m₀₂).Adj (r₁, s₁) (r₂, s₂)
        rw [hadj0]
        subst hhol
        have hs : ∀ a b c d e : Fin 3, c + e = d → (a - c ≠ b - d ↔ b ≠ a + e) := by
          rintro a b c d e rfl
          exact ⟨fun h he => h (by rw [he]; abel), fun h he => h (by
            have h1 : a - c + (c + e) = b - (c + e) + (c + e) := congrArg (· + (c + e)) he
            rw [sub_add_cancel] at h1; rw [← h1]; abel)⟩
        match r₁, r₂ with
        | 0, 0 | 1, 1 | 2, 2 => simp [q2TriGraph]
        | 0, 1 => simpa [off, q2TriGraph] using hs s₁ s₂ 0 m₀₁ m₀₁ (zero_add m₀₁)
        | 1, 0 => simpa [off, q2TriGraph] using
            Iff.trans ⟨Ne.symm, Ne.symm⟩ (hs s₂ s₁ 0 m₀₁ m₀₁ (zero_add m₀₁))
        | 1, 2 => simpa [off, q2TriGraph] using hs s₁ s₂ m₀₁ (m₀₁ + m₁₂) m₁₂ rfl
        | 2, 1 => simpa [off, q2TriGraph] using
            Iff.trans ⟨Ne.symm, Ne.symm⟩ (hs s₂ s₁ m₀₁ (m₀₁ + m₁₂) m₁₂ rfl)
        | 0, 2 => simpa [off, q2TriGraph] using hs s₁ s₂ 0 (m₀₁ + m₁₂) (m₀₁ + m₁₂) (zero_add _)
        | 2, 0 => simpa [off, q2TriGraph] using
            Iff.trans ⟨Ne.symm, Ne.symm⟩ (hs s₂ s₁ 0 (m₀₁ + m₁₂) (m₀₁ + m₁₂) (zero_add _)) }

/-- Whenever `m₀₁ + m₁₂ ≠ m₀₂`, `q2TriGraph m₀₁ m₁₂ m₀₂` violates `λ = 1`: there exist an adjacent
pair `p ~ q` and two distinct common neighbors `w₁ ≠ w₂` of `p` and `q`. -/
theorem q2TriGraph_violates_lambda1 {m₀₁ m₁₂ m₀₂ : Fin 3} (hne : m₀₁ + m₁₂ ≠ m₀₂) :
    ∃ p q w₁ w₂ : Fin 3 × Fin 3,
      w₁ ≠ w₂ ∧
      (q2TriGraph m₀₁ m₁₂ m₀₂).Adj p q ∧
      (q2TriGraph m₀₁ m₁₂ m₀₂).Adj p w₁ ∧ (q2TriGraph m₀₁ m₁₂ m₀₂).Adj q w₁ ∧
      (q2TriGraph m₀₁ m₁₂ m₀₂).Adj p w₂ ∧ (q2TriGraph m₀₁ m₁₂ m₀₂).Adj q w₂ := by
  have hcases : m₀₂ = m₀₁ + m₁₂ + 1 ∨ m₀₂ = m₀₁ + m₁₂ + 2 := by
    fin_cases m₀₁ <;> fin_cases m₁₂ <;> fin_cases m₀₂ <;> simp_all
  rcases hcases with rfl | rfl
  · refine ⟨(0, 0), (1, m₀₁ + 1), (2, m₀₁ + m₁₂), (2, m₀₁ + m₁₂ + 2),
      by intro h; have := (Prod.mk.inj h).2; fin_cases m₀₁ <;> fin_cases m₁₂ <;> simp_all,
      ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [q2TriGraph, zero_add] <;>
      fin_cases m₀₁ <;> fin_cases m₁₂ <;> decide
  · refine ⟨(0, 0), (1, m₀₁ + 2), (2, m₀₁ + m₁₂), (2, m₀₁ + m₁₂ + 1),
      by intro h; have := (Prod.mk.inj h).2; fin_cases m₀₁ <;> fin_cases m₁₂ <;> simp_all,
      ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [q2TriGraph, zero_add] <;>
      fin_cases m₀₁ <;> fin_cases m₁₂ <;> decide

/-- Exact `9 / 27` vs `18 / 27` holonomy split over all missing-shift triples `(ℤ/3)³`. -/
theorem q2TriGraph_holonomy_counts :
    (Finset.univ.filter fun m : Fin 3 × Fin 3 × Fin 3 => m.1 + m.2.1 = m.2.2).card = 9 ∧
    (Finset.univ.filter fun m : Fin 3 × Fin 3 × Fin 3 => m.1 + m.2.1 ≠ m.2.2).card = 18 ∧
    Fintype.card (Fin 3 × Fin 3 × Fin 3) = 27 := by
  decide

/-- Equivalence `q2TriGraph m₀₁ m₁₂ m₀₂ ≃g rook3 ↔ m₀₁ + m₁₂ = m₀₂`. -/
theorem q2TriGraph_iso_l23_iff (m₀₁ m₁₂ m₀₂ : Fin 3) :
    Nonempty (q2TriGraph m₀₁ m₁₂ m₀₂ ≃g rook3) ↔ m₀₁ + m₁₂ = m₀₂ := by
  constructor
  · rintro ⟨e⟩
    by_contra hne
    obtain ⟨p, q, w₁, w₂, hwne, hpq, hpw₁, hqw₁, hpw₂, hqw₂⟩ := q2TriGraph_violates_lambda1 hne
    have h1 := rook3_adj_common (e p) (e q) (e.map_rel_iff.mpr hpq)
    have hsub : ({e w₁, e w₂} : Finset _) ⊆
        rook3.neighborFinset (e p) ∩ rook3.neighborFinset (e q) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset rook3 _ _).mpr (e.map_rel_iff.mpr hpw₁),
           (SimpleGraph.mem_neighborFinset rook3 _ _).mpr (e.map_rel_iff.mpr hqw₁)⟩
      · exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset rook3 _ _).mpr (e.map_rel_iff.mpr hpw₂),
           (SimpleGraph.mem_neighborFinset rook3 _ _).mpr (e.map_rel_iff.mpr hqw₂)⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (e.injective.ne hwne)] at hle; omega
  · intro h; exact ⟨q2TriGraphIsoL23 h⟩

/-! ### Section 2: `p = 3` Case-1 Frame (`6` Triangle Orbits `T`, `27` Independent Orbits `I`) -/

/-- A coordinate frame for a Conway-99 `p = 3` Case-1 automorphism `g` (`g³ = 1`, `Fix(g) = ∅`,
`a_1 = 18`): `6` triangle-orbit representatives `tRep` and `27` independent-orbit representatives
`iRep`, decomposing all `99` vertices into `33` free `3`-orbits. -/
structure P3Case1Frame {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (g : G ≃g G) where
  tRep : Fin 6 → V
  iRep : Fin 27 → V
  t_adj : ∀ a : Fin 6, G.Adj (tRep a) (g (tRep a))
  i_nadj : ∀ u : Fin 27, ¬ G.Adj (iRep u) (g (iRep u))
  vert_bij : Function.Bijective (fun x : (Fin 6 ⊕ Fin 27) × Fin 3 =>
    match x.1 with
    | Sum.inl a => (g ^ x.2.val) (tRep a)
    | Sum.inr u => (g ^ x.2.val) (iRep u))

private lemma exists_order3_orbit_reps {α : Type*} [DecidableEq α]
    (f : α → α) : ∀ (k : ℕ) (s : Finset α), s.card = 3 * k →
    (∀ a ∈ s, f a ∈ s) → (∀ a ∈ s, f (f (f a)) = a) → (∀ a ∈ s, f a ≠ a) →
    ∃ r : Fin k → α, (∀ i, r i ∈ s) ∧
      ∀ i j : Fin k, ∀ u v : Fin 3,
        (f^[u.val]) (r i) = (f^[v.val]) (r j) → i = j ∧ u = v
  | 0, _, _, _, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k + 1, s, hcard, hm, h3, hn => by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hfa : f a ∈ s := hm a ha
    have hffa : f (f a) ∈ s := hm _ hfa
    have ha_ne1 : a ≠ f a := (hn a ha).symm
    have hfa_ne2 : f a ≠ f (f a) := (hn _ hfa).symm
    have ha_ne2 : a ≠ f (f a) := fun h => hn a ha (by
      have := congrArg f h; rw [h3 a ha] at this; exact this)
    let orb : Finset α := {a, f a, f (f a)}
    have horb_sub : orb ⊆ s := by
      intro x hx; simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have horb_card : orb.card = 3 := by
      dsimp only [orb]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hfa_ne2]
      · simp [ha_ne1, ha_ne2]
    let s' := s \ orb
    have hcard' : s'.card = 3 * k := by
      have h := Finset.card_sdiff_add_card_eq_card horb_sub
      dsimp only [s']; rw [horb_card] at h; omega
    have hm' : ∀ b ∈ s', f b ∈ s' := by
      intro b hb; rcases Finset.mem_sdiff.mp hb with ⟨hbs, hbno⟩
      refine Finset.mem_sdiff.mpr ⟨hm b hbs, fun hf => hbno ?_⟩
      simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hf ⊢
      have hfinj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y := fun x hx y hy hxy => by
        have := congrArg (fun z => f (f z)) hxy; rwa [h3 x hx, h3 y hy] at this
      rcases hf with h | h | h
      · exact Or.inr (Or.inr (hfinj b hbs _ hffa (h.trans (h3 a ha).symm)))
      · exact Or.inl (hfinj b hbs a ha h)
      · exact Or.inr (Or.inl (hfinj b hbs _ hfa h))
    obtain ⟨r', hr'm, hr'd⟩ := exists_order3_orbit_reps f k s' hcard' hm'
      (fun b hb => h3 b (Finset.mem_sdiff.mp hb).1) (fun b hb => hn b (Finset.mem_sdiff.mp hb).1)
    have hit_in : ∀ b ∈ s', ∀ v : Fin 3, (f^[v.val]) b ∈ s' := by
      intro b hb v; fin_cases v
      · exact hb
      · exact hm' b hb
      · exact hm' _ (hm' b hb)
    have hait : ∀ u : Fin 3, (f^[u.val]) a ∈ orb := by
      intro u; fin_cases u <;> simp [orb]
    refine ⟨Fin.cons a r', fun i => Fin.cases ha (fun j => (Finset.mem_sdiff.mp (hr'm j)).1) i, ?_⟩
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro u v heq
    · refine ⟨rfl, ?_⟩
      fin_cases u <;> fin_cases v <;> simp_all
    · exact absurd (heq ▸ hait u) (Finset.mem_sdiff.mp (hit_in _ (hr'm j') v)).2
    · exact absurd (heq.symm ▸ hait v) (Finset.mem_sdiff.mp (hit_in _ (hr'm i') u)).2
    · obtain ⟨rfl, rfl⟩ := hr'd i' j' u v heq; exact ⟨rfl, rfl⟩

/-- Every fixed-point-free order-`3` automorphism `g` of Conway-99 with `a_1 = 18` gives rise to
a `P3Case1Frame G g`. -/
theorem exists_p3Case1Frame {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (g : G ≃g G) (hg3 : g ^ 3 = 1) (hfpf : ∀ v : V, g v ≠ v)
    (ha1 : (adjMovedFinset g).card = 18) :
    Nonempty (P3Case1Frame G g) := by
  have hg3v : ∀ v : V, g (g (g v)) = v := fun v => by
    have := congrArg (fun φ : G ≃g G => φ v) hg3; simpa [pow_succ'] using this
  have hg_pow_it : ∀ (n : ℕ) (v : V), (g ^ n) v = (g^[n]) v := by
    intro n v; induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Function.iterate_succ_apply']; exact congrArg g ih
  have ht_cl : ∀ v ∈ adjMovedFinset g, g v ∈ adjMovedFinset g := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.map_rel_iff.mpr (Finset.mem_filter.mp hv).2⟩
  let Iset := (Finset.univ : Finset V) \ adjMovedFinset g
  have hi_card : Iset.card = 81 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (adjMovedFinset g))
    rw [Finset.card_univ, hG.card_eq, ha1] at h; dsimp only [Iset]; omega
  have hi_cl : ∀ v ∈ Iset, g v ∈ Iset := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hgf =>
      (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        g.map_rel_iff.mp (Finset.mem_filter.mp hgf).2⟩)⟩
  obtain ⟨tR, htRm, htRd⟩ := exists_order3_orbit_reps g 6 (adjMovedFinset g) ha1 ht_cl
    (fun v _ => hg3v v) (fun v _ => hfpf v)
  obtain ⟨iR, hiRm, hiRd⟩ := exists_order3_orbit_reps g 27 Iset hi_card hi_cl
    (fun v _ => hg3v v) (fun v _ => hfpf v)
  refine ⟨{
    tRep := tR
    iRep := iR
    t_adj := fun a => (Finset.mem_filter.mp (htRm a)).2
    i_nadj := fun u hadj =>
      (Finset.mem_sdiff.mp (hiRm u)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
    vert_bij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by
      rw [hG.card_eq, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin]⟩ }⟩
  rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ heq
  dsimp only at heq
  have hitT : ∀ a (s : Fin 3), (g ^ s.val) (tR a) ∈ adjMovedFinset g := fun a s => by
    fin_cases s
    · exact htRm a
    · exact ht_cl _ (htRm a)
    · rw [pow_succ', pow_one]; exact ht_cl _ (ht_cl _ (htRm a))
  have hitI : ∀ u (s : Fin 3), (g ^ s.val) (iR u) ∈ Iset := fun u s => by
    fin_cases s
    · exact hiRm u
    · exact hi_cl _ (hiRm u)
    · rw [pow_succ', pow_one]; exact hi_cl _ (hi_cl _ (hiRm u))
  rcases x₁ with a₁ | u₁ <;> rcases x₂ with a₂ | u₂ <;> dsimp only at heq
  · rw [hg_pow_it, hg_pow_it] at heq
    obtain ⟨rfl, rfl⟩ := htRd a₁ a₂ s₁ s₂ heq; rfl
  · exact absurd (heq ▸ hitT a₁ s₁) (Finset.mem_sdiff.mp (hitI u₂ s₂)).2
  · exact absurd (heq.symm ▸ hitT a₂ s₂) (Finset.mem_sdiff.mp (hitI u₁ s₁)).2
  · rw [hg_pow_it, hg_pow_it] at heq
    obtain ⟨rfl, rfl⟩ := hiRd u₁ u₂ s₁ s₂ heq; rfl

section Case1Geometry

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {g : G ≃g G}

/-- Vertex `(a, s)` in triangle orbit `a : Fin 6`, shift `s : Fin 3`. -/
def P3Case1Frame.tVert (F : P3Case1Frame G g) (a : Fin 6) (s : Fin 3) : V :=
  (g ^ s.val) (F.tRep a)

/-- Vertex `(u, s)` in independent orbit `u : Fin 27`, shift `s : Fin 3`. -/
def P3Case1Frame.iVert (F : P3Case1Frame G g) (u : Fin 27) (s : Fin 3) : V :=
  (g ^ s.val) (F.iRep u)

/-- Full `3`-vertex `g`-orbit of triangle orbit `a : Fin 6`. -/
def P3Case1Frame.tOrbit (F : P3Case1Frame G g) (a : Fin 6) : Finset V :=
  Finset.univ.image (F.tVert a)

/-- Full `3`-vertex `g`-orbit of independent orbit `u : Fin 27`. -/
def P3Case1Frame.iOrbit (F : P3Case1Frame G g) (u : Fin 27) : Finset V :=
  Finset.univ.image (F.iVert u)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma g_pow_add (hg3 : g ^ 3 = 1) (r s : Fin 3) (v : V) :
    (g ^ r.val) ((g ^ s.val) v) = (g ^ (r + s).val) v := by
  have h : g ^ (r.val + s.val) = g ^ (r + s).val := by
    rw [Fin.val_add, ← Nat.div_add_mod (r.val + s.val) 3, pow_add, pow_mul, hg3, one_pow, one_mul]
    rw [Nat.div_add_mod]
  change (g ^ r.val * g ^ s.val) v = _; rw [← pow_add, h]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma g_pow_eq (hg3 : g ^ 3 = 1) (s : Fin 3) (v : V) :
    g ((g ^ s.val) v) = (g ^ (s + 1).val) v := by
  have := g_pow_add hg3 1 s v; rwa [Fin.val_one, pow_one, add_comm] at this

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma g_pow_adj_iff (_hg3 : g ^ 3 = 1) (s : Fin 3) (x y : V) :
    G.Adj ((g ^ s.val) x) ((g ^ s.val) y) ↔ G.Adj x y :=
  (g ^ s.val).map_rel_iff

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma g_pow_shift_adj (hg3 : g ^ 3 = 1) (r s k : Fin 3) (x y : V) :
    G.Adj ((g ^ r.val) x) ((g ^ s.val) y) ↔
      G.Adj ((g ^ (r + k).val) x) ((g ^ (s + k).val) y) := by
  rw [← g_pow_adj_iff hg3 k, g_pow_add hg3, g_pow_add hg3, add_comm k r, add_comm k s]

omit [DecidableRel G.Adj] in
lemma P3Case1Frame.tVert_inj (F : P3Case1Frame G g) {a b : Fin 6} {r s : Fin 3}
    (h : F.tVert a r = F.tVert b s) : a = b ∧ r = s := by
  have h' := F.vert_bij.1 (a₁ := (Sum.inl a, r)) (a₂ := (Sum.inl b, s)) h
  exact ⟨Sum.inl.inj (Prod.mk.inj h').1, (Prod.mk.inj h').2⟩

omit [DecidableRel G.Adj] in
lemma P3Case1Frame.iVert_inj (F : P3Case1Frame G g) {u v : Fin 27} {r s : Fin 3}
    (h : F.iVert u r = F.iVert v s) : u = v ∧ r = s := by
  have h' := F.vert_bij.1 (a₁ := (Sum.inr u, r)) (a₂ := (Sum.inr v, s)) h
  exact ⟨Sum.inr.inj (Prod.mk.inj h').1, (Prod.mk.inj h').2⟩

omit [DecidableRel G.Adj] in
lemma P3Case1Frame.tVert_ne_iVert (F : P3Case1Frame G g) (a : Fin 6) (u : Fin 27) (r s : Fin 3) :
    F.tVert a r ≠ F.iVert u s := fun h => by
  have h' := F.vert_bij.1 (a₁ := (Sum.inl a, r)) (a₂ := (Sum.inr u, s)) h
  exact absurd (Prod.mk.inj h').1 (by simp)

omit [DecidableRel G.Adj] in
lemma P3Case1Frame.tVert_adj_self (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    (a : Fin 6) {r s : Fin 3} :
    G.Adj (F.tVert a r) (F.tVert a s) ↔ r ≠ s := by
  constructor
  · intro h hrs; subst hrs; exact G.loopless.irrefl _ h
  · intro hrs
    have hcases : s = r + 1 ∨ s = r + 2 := by fin_cases r <;> fin_cases s <;> simp_all
    rcases hcases with rfl | rfl
    · have := (g_pow_shift_adj hg3 0 1 r (F.tRep a) (F.tRep a)).mp (by simpa using F.t_adj a)
      simpa [P3Case1Frame.tVert, add_comm] using this
    · have := (g_pow_shift_adj hg3 0 1 (r + 2) (F.tRep a) (F.tRep a)).mp (by simpa using F.t_adj a)
      have heq : 1 + (r + 2) = r := by fin_cases r <;> decide
      simpa [P3Case1Frame.tVert, heq] using this.symm

omit [DecidableRel G.Adj] in
lemma P3Case1Frame.iVert_nadj_self (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    (u : Fin 27) (r s : Fin 3) :
    ¬ G.Adj (F.iVert u r) (F.iVert u s) := by
  intro hadj
  have hcases : s = r ∨ s = r + 1 ∨ s = r + 2 := by fin_cases r <;> fin_cases s <;> simp_all
  rcases hcases with rfl | rfl | rfl
  · exact G.loopless.irrefl _ hadj
  · have := (g_pow_shift_adj hg3 r (r + 1) (-r) (F.iRep u) (F.iRep u)).mp hadj
    have h1 : r + 1 + -r = 1 := by fin_cases r <;> decide
    have h0 : r + -r = 0 := by fin_cases r <;> decide
    rw [h0, h1, Fin.val_zero, Fin.val_one, pow_zero, pow_one] at this; exact F.i_nadj u this
  · have := (g_pow_shift_adj hg3 r (r + 2) (-(r + 2)) (F.iRep u) (F.iRep u)).mp hadj
    have h1 : r + -(r + 2) = 1 := by fin_cases r <;> decide
    have h0 : r + 2 + -(r + 2) = 0 := by fin_cases r <;> decide
    rw [h0, h1, Fin.val_zero, Fin.val_one, pow_zero, pow_one] at this; exact F.i_nadj u this.symm

omit [DecidableRel G.Adj] in
lemma P3Case1Frame.t_orbit_mem_of_flip (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    {v : V} (hv : G.Adj v (g v)) : ∃ a s, v = F.tVert a s := by
  obtain ⟨⟨x, s⟩, rfl⟩ := F.vert_bij.2 v
  rcases x with a | u
  · exact ⟨a, s, rfl⟩
  · exfalso; dsimp only at hv
    rw [g_pow_eq hg3 s] at hv
    exact F.iVert_nadj_self hg3 u s (s + 1) hv

omit [DecidableRel G.Adj] in
lemma P3Case1Frame.i_orbit_mem_of_not_flip (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    {v : V} (hv : ¬ G.Adj v (g v)) : ∃ u s, v = F.iVert u s := by
  obtain ⟨⟨x, s⟩, rfl⟩ := F.vert_bij.2 v
  rcases x with a | u
  · exfalso; dsimp only at hv
    rw [g_pow_eq hg3 s] at hv
    exact hv ((F.tVert_adj_self hg3 a).mpr (by fin_cases s <;> decide))
  · exact ⟨u, s, rfl⟩

/-- Between any triangle orbit `a : Fin 6` and any vertex `y` outside `tOrbit a`, there is at most
`1` shift `s : Fin 3` with `tVert a 0 ~ g^s y` (by `λ = 1`). -/
lemma P3Case1Frame.tVert_orbit_shift_unique (hG : IsConway99 G) (F : P3Case1Frame G g)
    (hg3 : g ^ 3 = 1) (a : Fin 6) {y : V} (hy : ∀ s : Fin 3, (g ^ s.val) y ∉ F.tOrbit a)
    {s₁ s₂ : Fin 3} (h1 : G.Adj (F.tVert a 0) ((g ^ s₁.val) y))
    (h2 : G.Adj (F.tVert a 0) ((g ^ s₂.val) y)) : s₁ = s₂ := by
  by_contra hne
  have h1' : G.Adj (F.tVert a (s₂ - s₁)) ((g ^ s₂.val) y) := by
    have := (g_pow_shift_adj hg3 0 s₁ (s₂ - s₁) (F.tRep a) y).mp h1
    simpa [P3Case1Frame.tVert] using this
  have hd_ne : (0 : Fin 3) ≠ s₂ - s₁ := fun h => hne (sub_eq_zero.mp h.symm).symm
  have hedge : G.Adj (F.tVert a 0) (F.tVert a (s₂ - s₁)) := (F.tVert_adj_self hg3 a).mpr hd_ne
  let r : Fin 3 := -(s₂ - s₁)
  have hr0 : (0 : Fin 3) ≠ r := by
    dsimp only [r]; fin_cases s₁ <;> fin_cases s₂ <;> first | exact absurd rfl hne | decide
  have hrd : s₂ - s₁ ≠ r := by
    dsimp only [r]; fin_cases s₁ <;> fin_cases s₂ <;> first | exact absurd rfl hne | decide
  have h1m : F.tVert a r ∈
      G.neighborFinset (F.tVert a 0) ∩ G.neighborFinset (F.tVert a (s₂ - s₁)) :=
    Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr ((F.tVert_adj_self hg3 a).mpr hr0),
       (SimpleGraph.mem_neighborFinset G _ _).mpr ((F.tVert_adj_self hg3 a).mpr hrd)⟩
  have h2m : (g ^ s₂.val) y ∈
      G.neighborFinset (F.tVert a 0) ∩ G.neighborFinset (F.tVert a (s₂ - s₁)) :=
    Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h2,
       (SimpleGraph.mem_neighborFinset G _ _).mpr h1'⟩
  have heq := Finset.card_le_one.mp (by rw [hG.srg.adj_common hedge]) _ h2m _ h1m
  exact hy s₂ (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r))

omit [DecidableRel G.Adj] in
lemma P3Case1Frame.tVert_notMem_other (F : P3Case1Frame G g) {a b : Fin 6}
    (hab : a ≠ b) (s : Fin 3) :
    F.tVert b s ∉ F.tOrbit a := fun hm => by
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hm
  exact hab (F.tVert_inj hr).1

lemma P3Case1Frame.tVert_adj_card_le_one (hG : IsConway99 G) (F : P3Case1Frame G g)
    (hg3 : g ^ 3 = 1) (a : Fin 6) (y : V) (hy : ∀ s : Fin 3, (g ^ s.val) y ∉ F.tOrbit a) :
    (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert a 0) ((g ^ s.val) y)).card ≤ 1 :=
  Finset.card_le_one.mpr fun _ h1 _ h2 =>
    F.tVert_orbit_shift_unique hG hg3 a hy (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

/-- Between two distinct independent orbits `u ≠ v : Fin 27`, at most `2` shifts `s : Fin 3`
satisfy `iVert u 0 ~ iVert v s` (since `3` would violate `μ = 2` on `iVert u 0 ≁ iVert u 1`). -/
lemma P3Case1Frame.iVert_adj_card_le_two (hG : IsConway99 G) (F : P3Case1Frame G g)
    (hg3 : g ^ 3 = 1) (u v : Fin 27) :
    (Finset.univ.filter fun s : Fin 3 => G.Adj (F.iVert u 0) (F.iVert v s)).card ≤ 2 := by
  by_contra hgt; push Not at hgt
  have hall :
      Finset.univ.filter (fun s : Fin 3 => G.Adj (F.iVert u 0) (F.iVert v s)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp; omega)
  have h0 : ∀ s : Fin 3, G.Adj (F.iVert u 0) (F.iVert v s) := fun s => by
    have hm : s ∈ Finset.univ.filter (fun s : Fin 3 => G.Adj (F.iVert u 0) (F.iVert v s)) := by
      rw [hall]; exact Finset.mem_univ s
    exact (Finset.mem_filter.mp hm).2
  have h1 : ∀ s : Fin 3, G.Adj (F.iVert u 1) (F.iVert v s) := fun s => by
    have := (g_pow_shift_adj hg3 0 (s - 1) 1 (F.iRep u) (F.iRep v)).mp (h0 (s - 1))
    simpa [P3Case1Frame.iVert] using this
  have hsub : F.iOrbit v ⊆ G.neighborFinset (F.iVert u 0) ∩ G.neighborFinset (F.iVert u 1) := by
    intro w hw; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (h0 s),
       (SimpleGraph.mem_neighborFinset G _ _).mpr (h1 s)⟩
  have hne : F.iVert u 0 ≠ F.iVert u 1 := fun h => absurd (F.iVert_inj h).2 (by decide)
  have hle := Finset.card_le_card hsub
  rw [P3Case1Frame.iOrbit, Finset.card_image_of_injective _ (fun _ _ h => (F.iVert_inj h).2),
    Finset.card_univ, Fintype.card_fin,
    hG.srg.nonadj_common hne (F.iVert_nadj_self hg3 u 0 1)] at hle
  omega

/-! ### Section 3: Class `3A` ↔ Triangle in `H_6` (with Forced Holonomy `0`) -/

/-- The `6`-vertex `T`-orbit quotient graph `H_6` of a `P3Case1Frame`. -/
def P3Case1Frame.h6Graph (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1) : SimpleGraph (Fin 6) where
  Adj a b := a ≠ b ∧ ∃ s : Fin 3, G.Adj (F.tVert a 0) (F.tVert b s)
  symm := ⟨by
    rintro a b ⟨hab, s, hs⟩
    refine ⟨hab.symm, -s, ?_⟩
    have := (g_pow_shift_adj hg3 0 s (-s) (F.tRep a) (F.tRep b)).mp hs
    simpa [P3Case1Frame.tVert] using this.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Forced Holonomy-`0` Lemma for `H_6` Triangles:**
If `{a₀, a₁, a₂}` is a triangle in `H_6` with unique edge shifts `s₀₁, s₁₂, s₀₂ : Fin 3`,
then `s₀₁ + s₁₂ = s₀₂` (in `Fin 3`). -/
theorem h6_triangle_holonomy_zero (hG : IsConway99 G) (F : P3Case1Frame G g)
    (hg3 : g ^ 3 = 1) {a₀ a₁ a₂ : Fin 6}
    (h01ne : a₀ ≠ a₁) (h02ne : a₀ ≠ a₂) (h12ne : a₁ ≠ a₂)
    {s₀₁ s₁₂ s₀₂ : Fin 3}
    (h01 : G.Adj (F.tVert a₀ 0) (F.tVert a₁ s₀₁))
    (h12 : G.Adj (F.tVert a₁ 0) (F.tVert a₂ s₁₂))
    (h02 : G.Adj (F.tVert a₀ 0) (F.tVert a₂ s₀₂)) :
    s₀₁ + s₁₂ = s₀₂ := by
  let P : Finset (Fin 3 × V) :=
    (Finset.univ : Finset (Fin 3)).biUnion fun s =>
      (G.neighborFinset (F.tVert a₀ 0) ∩ G.neighborFinset (F.tVert a₁ s)).image fun w => (s, w)
  have hP_card : P.card = 5 := by
    rw [Finset.card_biUnion]
    · have hsum : ∑ s : Fin 3,
          ((G.neighborFinset (F.tVert a₀ 0) ∩ G.neighborFinset (F.tVert a₁ s)).image
            fun w => (s, w)).card =
          ∑ s : Fin 3, if s = s₀₁ then 1 else 2 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        by_cases hs : s = s₀₁
        · subst hs; simp [hG.srg.adj_common h01]
        · have hna : ¬ G.Adj (F.tVert a₀ 0) (F.tVert a₁ s) := fun hadj =>
            hs (F.tVert_orbit_shift_unique hG hg3 a₀ (F.tVert_notMem_other h01ne) hadj h01)
          have hne : F.tVert a₀ 0 ≠ F.tVert a₁ s := fun h => h01ne (F.tVert_inj h).1
          simp [hs, hG.srg.nonadj_common hne hna]
      rw [hsum]; fin_cases s₀₁ <;> decide
    · intro s₁ _ s₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
      exact hne (Prod.mk.inj heq).1.symm
  have hmemP : ∀ s w, (s, w) ∈ P ↔ G.Adj (F.tVert a₀ 0) w ∧ G.Adj (F.tVert a₁ s) w := by
    intro s w; simp [P, SimpleGraph.mem_neighborFinset]
  have h_a1_a2 : G.Adj (F.tVert a₁ (s₀₂ - s₁₂)) (F.tVert a₂ s₀₂) := by
    have := (g_pow_shift_adj hg3 0 s₁₂ (s₀₂ - s₁₂) (F.tRep a₁) (F.tRep a₂)).mp h12
    simpa [P3Case1Frame.tVert, add_comm, sub_add_cancel] using this
  let p₁ : Fin 3 × V := (s₀₁ + 1, F.tVert a₀ 1)
  let p₂ : Fin 3 × V := (s₀₁ + 2, F.tVert a₀ 2)
  let p₃ : Fin 3 × V := (s₀₁ + 1, F.tVert a₁ s₀₁)
  let p₄ : Fin 3 × V := (s₀₁ + 2, F.tVert a₁ s₀₁)
  let p₅ : Fin 3 × V := (s₀₂ - s₁₂, F.tVert a₂ s₀₂)
  let Q5 : Finset (Fin 3 × V) := {p₁, p₂, p₃, p₄, p₅}
  have hQ5_sub : Q5 ⊆ P := by
    intro p hp; simp only [Q5, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · rw [hmemP]; refine ⟨(F.tVert_adj_self hg3 a₀).mpr (by decide), ?_⟩
      have := (g_pow_shift_adj hg3 0 s₀₁ 1 (F.tRep a₀) (F.tRep a₁)).mp h01
      simpa [P3Case1Frame.tVert] using this.symm
    · rw [hmemP]; refine ⟨(F.tVert_adj_self hg3 a₀).mpr (by decide), ?_⟩
      have := (g_pow_shift_adj hg3 0 s₀₁ 2 (F.tRep a₀) (F.tRep a₁)).mp h01
      simpa [P3Case1Frame.tVert] using this.symm
    · rw [hmemP]; exact ⟨h01, (F.tVert_adj_self hg3 a₁).mpr (by fin_cases s₀₁ <;> decide)⟩
    · rw [hmemP]; exact ⟨h01, (F.tVert_adj_self hg3 a₁).mpr (by fin_cases s₀₁ <;> decide)⟩
    · rw [hmemP]; exact ⟨h02, h_a1_a2⟩
  have hQ5_card : Q5.card = 5 := by
    simp only [Q5]
    repeat rw [Finset.card_insert_of_notMem]
    · rw [Finset.card_singleton]
    all_goals simp only [p₁, p₂, p₃, p₄, p₅, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, not_or, not_and]
    all_goals refine ?_
    · intro _ h; exact h12ne (F.tVert_inj h).1
    · exact ⟨fun h _ => by fin_cases s₀₁ <;> simp_all, fun _ h => h12ne (F.tVert_inj h).1⟩
    · exact ⟨fun _ h => h01ne (F.tVert_inj h).1, fun _ h => h01ne (F.tVert_inj h).1,
        fun _ h => h02ne (F.tVert_inj h).1⟩
    · exact ⟨fun _ h => absurd (F.tVert_inj h).2 (by decide),
        fun _ h => h01ne (F.tVert_inj h).1, fun _ h => h01ne (F.tVert_inj h).1,
        fun _ h => h02ne (F.tVert_inj h).1⟩
  have hP_eq : Q5 = P := Finset.eq_of_subset_of_card_le hQ5_sub (by omega)
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hG.srg.adj_common h01]; decide :
    0 < (G.neighborFinset (F.tVert a₀ 0) ∩ G.neighborFinset (F.tVert a₁ s₀₁)).card)
  have hwm : (s₀₁, w) ∈ Q5 := hP_eq ▸ (hmemP s₀₁ w).mpr
    ⟨(SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1,
     (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).2⟩
  simp only [Q5, p₁, p₂, p₃, p₄, p₅, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hwm
  rcases hwm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exfalso; revert h; fin_cases s₀₁ <;> decide
  · exfalso; revert h; fin_cases s₀₁ <;> decide
  · exfalso; revert h; fin_cases s₀₁ <;> decide
  · exfalso; revert h; fin_cases s₀₁ <;> decide
  · exact eq_of_sub_eq_zero (by rw [h]; abel)

/-- **Class `3A` Bijection Theorem:**
In a `P3Case1Frame G g`, there exists a `g`-stabilized Class-`3A` induced `L_2(3)` subgraph
`H ⊆ V` iff `F.h6Graph` contains a triangle `K_3` (and the triangle automatically has holonomy
`0`). -/
theorem class3A_iff_h6_triangle (hG : IsConway99 G) (F : P3Case1Frame G g)
    (hg3 : g ^ 3 = 1) :
    (∃ H : Finset V, Nonempty (G.induce (H : Set V) ≃g rook3) ∧
      (∀ x ∈ H, g x ∈ H) ∧ (∀ x ∈ H, G.Adj x (g x))) ↔
    ∃ a₀ a₁ a₂ : Fin 6, (F.h6Graph hg3).Adj a₀ a₁ ∧
      (F.h6Graph hg3).Adj a₁ a₂ ∧ (F.h6Graph hg3).Adj a₀ a₂ := by
  have hg1 : g ≠ 1 := fun h => by
    have h0 : g (F.tRep 0) = F.tRep 0 := congrArg (fun φ : G ≃g G => φ (F.tRep 0)) h
    have ha := F.t_adj 0; rw [h0] at ha; exact G.loopless.irrefl _ ha
  constructor
  · rintro ⟨H, hH, hstab, h3A⟩
    rcases conway99_l23_order3_class3A_or_3B hG g hg1 hg3 H hH hstab with
      ⟨_, x₀, x₁, x₂, hx₀, hx₁, hx₂, h01, h12, h02, hcov⟩ | h3B
    · obtain ⟨a₀, s₀, rfl⟩ := F.t_orbit_mem_of_flip hg3 (h3A x₀ hx₀)
      obtain ⟨a₁, s₁, rfl⟩ := F.t_orbit_mem_of_flip hg3 (h3A x₁ hx₁)
      obtain ⟨a₂, s₂, rfl⟩ := F.t_orbit_mem_of_flip hg3 (h3A x₂ hx₂)
      have hcardH : H.card = 9 := ((isInducedL23_iff_iso_rook3 G H).mpr hH).card_eq
      have hne_pair : ∀ {p q r : Fin 6} {sp sq sr : Fin 3},
          G.Adj (F.tVert p sp) (F.tVert q sq) →
          G.Adj (F.tVert q sq) (F.tVert r sr) →
          G.Adj (F.tVert p sp) (F.tVert r sr) →
          (∀ x ∈ H, ∃ u : Fin 3, ∃ k : Fin 3,
            x = (g ^ k.val) (![F.tVert p sp, F.tVert q sq, F.tVert r sr] u)) →
          p ≠ q := by
        intro p q r sp sq sr hpq hqr hpr hc heq
        subst heq
        have hsne : sp ≠ sq := fun h => G.loopless.irrefl _ (h ▸ hpq)
        let st : Fin 3 := -(sp + sq)
        have hst_p : sp ≠ st := by
          dsimp only [st]; fin_cases sp <;> fin_cases sq <;> first | exact absurd rfl hsne | decide
        have hst_q : sq ≠ st := by
          dsimp only [st]; fin_cases sp <;> fin_cases sq <;> first | exact absurd rfl hsne | decide
        have h1m : F.tVert p st ∈
            G.neighborFinset (F.tVert p sp) ∩ G.neighborFinset (F.tVert p sq) :=
          Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr ((F.tVert_adj_self hg3 p).mpr hst_p),
             (SimpleGraph.mem_neighborFinset G _ _).mpr ((F.tVert_adj_self hg3 p).mpr hst_q)⟩
        have h2m : F.tVert r sr ∈
            G.neighborFinset (F.tVert p sp) ∩ G.neighborFinset (F.tVert p sq) :=
          Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hpr,
             (SimpleGraph.mem_neighborFinset G _ _).mpr hqr⟩
        have hr_eq : p = r :=
          (F.tVert_inj (Finset.card_le_one.mp (by rw [hG.srg.adj_common hpq]) _ h1m _ h2m)).1
        subst hr_eq
        have hsub : H ⊆ F.tOrbit p := by
          intro x hx; obtain ⟨u, k, rfl⟩ := hc x hx
          fin_cases u
          · change (g ^ k.val) ((g ^ sp.val) (F.tRep p)) ∈ F.tOrbit p
            rw [g_pow_add hg3]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · change (g ^ k.val) ((g ^ sq.val) (F.tRep p)) ∈ F.tOrbit p
            rw [g_pow_add hg3]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · change (g ^ k.val) ((g ^ sr.val) (F.tRep p)) ∈ F.tOrbit p
            rw [g_pow_add hg3]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hle := Finset.card_le_card hsub
        rw [P3Case1Frame.tOrbit, Finset.card_image_of_injective _ (fun _ _ h => (F.tVert_inj h).2),
          Finset.card_univ, Fintype.card_fin] at hle; omega
      have h01ne : a₀ ≠ a₁ := hne_pair h01 h12 h02 hcov
      have h12ne : a₁ ≠ a₂ := hne_pair h12 h02.symm h01.symm fun x hx => by
        obtain ⟨u, k, rfl⟩ := hcov x hx
        fin_cases u
        · exact ⟨2, k, rfl⟩
        · exact ⟨0, k, rfl⟩
        · exact ⟨1, k, rfl⟩
      have h02ne : a₀ ≠ a₂ := hne_pair h02 h12.symm h01 fun x hx => by
        obtain ⟨u, k, rfl⟩ := hcov x hx
        fin_cases u
        · exact ⟨0, k, rfl⟩
        · exact ⟨2, k, rfl⟩
        · exact ⟨1, k, rfl⟩
      have hmk : ∀ {a b : Fin 6} {sa sb : Fin 3}, a ≠ b →
          G.Adj (F.tVert a sa) (F.tVert b sb) → (F.h6Graph hg3).Adj a b := fun {a b sa sb} hab h => by
        refine ⟨hab, sb - sa, ?_⟩
        have := (g_pow_shift_adj hg3 sa sb (-sa) (F.tRep a) (F.tRep b)).mp h
        simp only [add_neg_cancel, ← sub_eq_add_neg] at this
        exact this
      exact ⟨a₀, a₁, a₂, hmk h01ne h01, hmk h12ne h12, hmk h02ne h02⟩
    · exfalso
      obtain ⟨x, hx⟩ := Finset.card_pos.mp
        (by rw [((isInducedL23_iff_iso_rook3 G H).mpr hH).card_eq]; decide : 0 < H.card)
      exact h3B x hx (h3A x hx)
  · rintro ⟨a₀, a₁, a₂, ⟨h01ne, s₀₁, h01⟩, ⟨h12ne, s₁₂, h12⟩, ⟨h02ne, s₀₂, h02⟩⟩
    have hhol := h6_triangle_holonomy_zero hG F hg3 h01ne h02ne h12ne h01 h12 h02
    let av : Fin 3 → Fin 6 := ![a₀, a₁, a₂]
    let ov : Fin 3 → Fin 3 := ![0, s₀₁, s₀₂]
    let ψ : Fin 3 × Fin 3 → V := fun p => F.tVert (av p.1) (p.2 + ov p.1)
    let H : Finset V := Finset.univ.image ψ
    have hψ_inj : Function.Injective ψ := by
      rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
      obtain ⟨ha, hc⟩ := F.tVert_inj h
      have hr : r₁ = r₂ := by
        fin_cases r₁ <;> fin_cases r₂ <;> simp_all [av]
      subst hr; exact Prod.ext rfl (add_right_cancel hc)
    have hψ_adj : ∀ p q : Fin 3 × Fin 3, G.Adj (ψ p) (ψ q) ↔ rook3.Adj p q := by
      rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
      have hpair : ∀ {a b : Fin 6} (hab : a ≠ b) {s x y : Fin 3},
          G.Adj (F.tVert a 0) (F.tVert b s) →
            (G.Adj (F.tVert a x) (F.tVert b y) ↔ y = x + s) := by
        intro a b hab s x y hs
        constructor
        · intro hxy
          have h' := (g_pow_shift_adj hg3 x y (-x) (F.tRep a) (F.tRep b)).mp hxy
          simp only [add_neg_cancel] at h'
          have heq := F.tVert_orbit_shift_unique hG hg3 a (F.tVert_notMem_other hab) h' hs
          exact eq_of_sub_eq_zero (by rw [← heq]; abel)
        · rintro rfl
          have := (g_pow_shift_adj hg3 0 s x (F.tRep a) (F.tRep b)).mp hs
          simpa [P3Case1Frame.tVert, add_comm] using this
      have hshift_eq : ∀ x y : Fin 3, y + (s₀₁ + s₁₂) = x + s₀₁ + s₁₂ ↔ x = y := fun x y =>
        ⟨fun h => add_right_cancel (b := s₀₁ + s₁₂) (by rw [← add_assoc, ← h]),
         fun h => by rw [h, add_assoc]⟩
      match r₁, r₂ with
      | 0, 0 | 1, 1 | 2, 2 =>
        dsimp only [ψ, av, ov, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [F.tVert_adj_self hg3]; simp [rook3]
      | 0, 1 =>
        change G.Adj (F.tVert a₀ (c₁ + 0)) (F.tVert a₁ (c₂ + s₀₁)) ↔ _
        rw [hpair h01ne h01]; simp [rook3, eq_comm]
      | 0, 2 =>
        change G.Adj (F.tVert a₀ (c₁ + 0)) (F.tVert a₂ (c₂ + s₀₂)) ↔ _
        rw [hpair h02ne h02]; simp [rook3, eq_comm]
      | 1, 0 =>
        change G.Adj (F.tVert a₁ (c₁ + s₀₁)) (F.tVert a₀ (c₂ + 0)) ↔ _
        rw [G.adj_comm, hpair h01ne h01]; simp [rook3]
      | 1, 2 =>
        change G.Adj (F.tVert a₁ (c₁ + s₀₁)) (F.tVert a₂ (c₂ + s₀₂)) ↔ _
        rw [hpair h12ne h12, ← hhol, hshift_eq]; simp [rook3]
      | 2, 0 =>
        change G.Adj (F.tVert a₂ (c₁ + s₀₂)) (F.tVert a₀ (c₂ + 0)) ↔ _
        rw [G.adj_comm, hpair h02ne h02]; simp [rook3]
      | 2, 1 =>
        change G.Adj (F.tVert a₂ (c₁ + s₀₂)) (F.tVert a₁ (c₂ + s₀₁)) ↔ _
        rw [G.adj_comm, hpair h12ne h12, ← hhol, hshift_eq]; simp [rook3, eq_comm]
    let φ : Fin 3 × Fin 3 → ↥(H : Set V) :=
      fun p => ⟨ψ p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
    have hφ_bij : Function.Bijective φ :=
      ⟨fun _ _ h => hψ_inj (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨p, rfl⟩⟩
    refine ⟨H, ⟨RelIso.symm
      { toEquiv := Equiv.ofBijective φ hφ_bij
        map_rel_iff' := fun {p q} => hψ_adj p q }⟩, ?_, ?_⟩
    · intro x hx; obtain ⟨⟨r, c⟩, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨(r, c + 1), Finset.mem_univ _, ?_⟩
      change (g ^ (c + 1 + ov r).val) (F.tRep (av r)) = g ((g ^ (c + ov r).val) (F.tRep (av r)))
      rw [g_pow_eq hg3]
      exact congrArg (fun k : Fin 3 => (g ^ k.val) (F.tRep (av r))) (add_right_comm c 1 (ov r))
    · intro x hx; obtain ⟨⟨r, c⟩, _, rfl⟩ := Finset.mem_image.mp hx
      change G.Adj (F.tVert (av r) (c + ov r)) (g ((g ^ (c + ov r).val) (F.tRep (av r))))
      rw [g_pow_eq hg3]; exact (F.tVert_adj_self hg3 _).mpr (by
        generalize c + ov r = z; fin_cases z <;> decide)

/-! ### Section 4: Class `3B` ↔ `Q = 2` Triangle in `I` (`27` Orbits) -/

/-- The `Q = 2` quotient graph on the `27` independent orbits `I` of a `P3Case1Frame`. -/
def P3Case1Frame.q2IGraph (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1) : SimpleGraph (Fin 27) where
  Adj u v :=
    u ≠ v ∧ (Finset.univ.filter fun s : Fin 3 => G.Adj (F.iVert u 0) (F.iVert v s)).card = 2
  symm := ⟨by
    rintro u v ⟨huv, hc⟩
    refine ⟨huv.symm, Eq.trans ?_ hc⟩
    refine Finset.card_bij (fun s _ => -s) ?_ (fun _ _ _ _ h => neg_inj.mp h) ?_
    · intro s hs
      have h := (Finset.mem_filter.mp hs).2
      have h' := (g_pow_shift_adj hg3 0 s (-s) (F.iRep v) (F.iRep u)).mp h
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [P3Case1Frame.iVert] using h'.symm⟩
    · intro s hs
      refine ⟨-s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, neg_neg s⟩
      have h := (Finset.mem_filter.mp hs).2
      have h' := (g_pow_shift_adj hg3 0 s (-s) (F.iRep u) (F.iRep v)).mp h
      simpa [P3Case1Frame.iVert] using h'.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma P3Case1Frame.q2I_exists_missing_shift (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    {u v : Fin 27} (huv : (F.q2IGraph hg3).Adj u v) :
    ∃ m : Fin 3, ∀ a b : Fin 3, G.Adj (F.iVert u a) (F.iVert v b) ↔ b ≠ a + m := by
  let S := Finset.univ.filter fun s : Fin 3 => G.Adj (F.iVert u 0) (F.iVert v s)
  have hcard : (Finset.univ \ S).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin, huv.2] at h; omega
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard
  have h0 : ∀ s : Fin 3, G.Adj (F.iVert u 0) (F.iVert v s) ↔ s ≠ m := fun s => by
    have h1 : s ∈ Finset.univ \ S ↔ s = m := by rw [hm, Finset.mem_singleton]
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at h1
    tauto
  refine ⟨m, fun a b => ?_⟩
  change G.Adj ((g ^ a.val) (F.iRep u)) ((g ^ b.val) (F.iRep v)) ↔ _
  rw [g_pow_shift_adj hg3 a b (-a) (F.iRep u) (F.iRep v), add_neg_cancel]
  change G.Adj (F.iVert u 0) (F.iVert v (b + -a)) ↔ b ≠ a + m
  rw [h0]
  exact ⟨fun h heq => h (by rw [heq]; abel), fun h heq => h (eq_of_sub_eq_zero (by rw [← heq]; abel))⟩

/-- **Class `3B` Bijection Theorem:**
In a `P3Case1Frame G g`, there exists a `g`-stabilized Class-`3B` induced `L_2(3)` subgraph
`H ⊆ V` iff `F.q2IGraph` contains a triangle `K_3` (whose missing-shift triple is then
automatically forced into the `9 / 27` holonomy-`0` locus `m₀₁ + m₁₂ = m₀₂`). -/
theorem class3B_iff_q2_triangle (hG : IsConway99 G) (F : P3Case1Frame G g)
    (hg3 : g ^ 3 = 1) :
    (∃ H : Finset V, Nonempty (G.induce (H : Set V) ≃g rook3) ∧
      (∀ x ∈ H, g x ∈ H) ∧ (∀ x ∈ H, ¬ G.Adj x (g x))) ↔
    ∃ u₀ u₁ u₂ : Fin 27, (F.q2IGraph hg3).Adj u₀ u₁ ∧
      (F.q2IGraph hg3).Adj u₁ u₂ ∧ (F.q2IGraph hg3).Adj u₀ u₂ := by
  constructor
  · rintro ⟨H, hH, hstab, h3B⟩
    have hInd : IsInducedL23 G H := (isInducedL23_iff_iso_rook3 G H).mpr hH
    have hg_pow_mem : ∀ x ∈ H, ∀ s : Fin 3, (g ^ s.val) x ∈ H := by
      intro x hx s; fin_cases s
      · exact hx
      · rw [pow_one]; exact hstab x hx
      · rw [pow_succ', pow_one]; exact hstab _ (hstab x hx)
    let U : Finset (Fin 27) := Finset.univ.filter fun u => F.iVert u 0 ∈ H
    have hH_eq : H = U.biUnion F.iOrbit := by
      ext x; simp only [Finset.mem_biUnion, U, Finset.mem_filter, Finset.mem_univ, true_and,
        P3Case1Frame.iOrbit, Finset.mem_image]
      constructor
      · intro hx
        obtain ⟨u, s, rfl⟩ := F.i_orbit_mem_of_not_flip hg3 (h3B x hx)
        refine ⟨u, ?_, s, rfl⟩
        have h' := hg_pow_mem _ hx (-s)
        change (g ^ (-s).val) ((g ^ s.val) (F.iRep u)) ∈ H at h'
        rw [g_pow_add hg3, neg_add_cancel] at h'; exact h'
      · rintro ⟨u, hu, s, rfl⟩
        have h' := hg_pow_mem _ hu s
        simpa [P3Case1Frame.iVert] using h'
    have hU_disj : (U : Set (Fin 27)).PairwiseDisjoint F.iOrbit := by
      intro u₁ _ u₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro w h1 h2
      obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨s₂, _, h⟩ := Finset.mem_image.mp h2
      exact hne (F.iVert_inj h).1.symm
    have hU_card : U.card = 3 := by
      have hc := hInd.card_eq
      rw [hH_eq, Finset.card_biUnion hU_disj,
        Finset.sum_congr rfl fun u _ => by
          rw [P3Case1Frame.iOrbit, Finset.card_image_of_injective _ (fun _ _ h => (F.iVert_inj h).2),
            Finset.card_univ, Fintype.card_fin],
        Finset.sum_const, smul_eq_mul] at hc
      omega
    obtain ⟨u₀, u₁, u₂, h01, h02, h12, hUeq⟩ := Finset.card_eq_three.mp hU_card
    have hq_pair : ∀ {a b c : Fin 27}, a ≠ b → a ≠ c → b ≠ c →
        U = {a, b, c} → (F.q2IGraph hg3).Adj a b ∧ (F.q2IGraph hg3).Adj a c := by
      intro a b c hab hac hbc hU
      have haU : a ∈ U := by rw [hU]; simp
      have haH : F.iVert a 0 ∈ H := (Finset.mem_filter.mp haU).2
      have hdeg := hInd.deg (F.iVert a 0) haH
      have hNa : G.neighborFinset (F.iVert a 0) ∩ H =
          (G.neighborFinset (F.iVert a 0) ∩ F.iOrbit b) ∪
            (G.neighborFinset (F.iVert a 0) ∩ F.iOrbit c) := by
        rw [hH_eq, hU, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
          Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
        have hemp : G.neighborFinset (F.iVert a 0) ∩ F.iOrbit a = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
          exact F.iVert_nadj_self hg3 a 0 s
            ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1)
        rw [hemp, Finset.empty_union]
      have hcnt : ∀ v : Fin 27, (G.neighborFinset (F.iVert a 0) ∩ F.iOrbit v).card =
          (Finset.univ.filter fun s : Fin 3 => G.Adj (F.iVert a 0) (F.iVert v s)).card := fun v => by
        refine (Finset.card_bij (fun s _ => F.iVert v s) ?_
          (fun _ _ _ _ h => (F.iVert_inj h).2) ?_).symm
        · intro s hs
          exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hs).2,
             Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        · intro w hw; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
          exact ⟨s, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,
             (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1⟩, rfl⟩
      have hdisj_bc : Disjoint (G.neighborFinset (F.iVert a 0) ∩ F.iOrbit b)
          (G.neighborFinset (F.iVert a 0) ∩ F.iOrbit c) :=
        (hU_disj (by rw [hU]; simp) (by rw [hU]; simp) hbc).mono
          Finset.inter_subset_right Finset.inter_subset_right
      rw [hNa, Finset.card_union_of_disjoint hdisj_bc, hcnt b, hcnt c] at hdeg
      have hlb := F.iVert_adj_card_le_two hG hg3 a b
      have hlc := F.iVert_adj_card_le_two hG hg3 a c
      exact ⟨⟨hab, by omega⟩, ⟨hac, by omega⟩⟩
    obtain ⟨ha01, ha02⟩ := hq_pair h01 h02 h12 hUeq
    obtain ⟨_, ha12⟩ := hq_pair h01.symm h12 h02 (by rw [hUeq]; ext z; simp; tauto)
    exact ⟨u₀, u₁, u₂, ha01, ha12, ha02⟩
  · rintro ⟨u₀, u₁, u₂, ha01, ha12, ha02⟩
    have h01ne : u₀ ≠ u₁ := ha01.1
    have h12ne : u₁ ≠ u₂ := ha12.1
    have h02ne : u₀ ≠ u₂ := ha02.1
    obtain ⟨m₀₁, hm₀₁⟩ := F.q2I_exists_missing_shift hg3 ha01
    obtain ⟨m₁₂, hm₁₂⟩ := F.q2I_exists_missing_shift hg3 ha12
    obtain ⟨m₀₂, hm₀₂⟩ := F.q2I_exists_missing_shift hg3 ha02
    let uv : Fin 3 → Fin 27 := ![u₀, u₁, u₂]
    let ψ : Fin 3 × Fin 3 → V := fun p => F.iVert (uv p.1) p.2
    let H : Finset V := Finset.univ.image ψ
    have hψ_inj : Function.Injective ψ := by
      rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
      obtain ⟨hu, hs⟩ := F.iVert_inj h
      have hr : r₁ = r₂ := by fin_cases r₁ <;> fin_cases r₂ <;> simp_all [uv]
      exact Prod.ext hr hs
    have hψ_adj : ∀ p q : Fin 3 × Fin 3,
        G.Adj (ψ p) (ψ q) ↔ (q2TriGraph m₀₁ m₁₂ m₀₂).Adj p q := by
      rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
      match r₁, r₂ with
      | 0, 0 | 1, 1 | 2, 2 => simp [ψ, uv, q2TriGraph, F.iVert_nadj_self hg3]
      | 0, 1 => simpa [ψ, uv, q2TriGraph] using hm₀₁ s₁ s₂
      | 1, 0 => simpa [ψ, uv, q2TriGraph] using
          Iff.trans ⟨fun h => h.symm, fun h => h.symm⟩ (hm₀₁ s₂ s₁)
      | 1, 2 => simpa [ψ, uv, q2TriGraph] using hm₁₂ s₁ s₂
      | 2, 1 => simpa [ψ, uv, q2TriGraph] using
          Iff.trans ⟨fun h => h.symm, fun h => h.symm⟩ (hm₁₂ s₂ s₁)
      | 0, 2 => simpa [ψ, uv, q2TriGraph] using hm₀₂ s₁ s₂
      | 2, 0 => simpa [ψ, uv, q2TriGraph] using
          Iff.trans ⟨fun h => h.symm, fun h => h.symm⟩ (hm₀₂ s₂ s₁)
    have hhol : m₀₁ + m₁₂ = m₀₂ := by
      by_contra hne
      obtain ⟨p, q, w₁, w₂, hwne, hpq, hpw₁, hqw₁, hpw₂, hqw₂⟩ := q2TriGraph_violates_lambda1 hne
      have h1 := hG.srg.adj_common ((hψ_adj p q).mpr hpq)
      have hsub : ({ψ w₁, ψ w₂} : Finset V) ⊆ G.neighborFinset (ψ p) ∩ G.neighborFinset (ψ q) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr ((hψ_adj p w₁).mpr hpw₁),
             (SimpleGraph.mem_neighborFinset G _ _).mpr ((hψ_adj q w₁).mpr hqw₁)⟩
        · exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr ((hψ_adj p w₂).mpr hpw₂),
             (SimpleGraph.mem_neighborFinset G _ _).mpr ((hψ_adj q w₂).mpr hqw₂)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (hψ_inj.ne hwne)] at hle; omega
    let φ : Fin 3 × Fin 3 → ↥(H : Set V) :=
      fun p => ⟨ψ p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
    have hφ_bij : Function.Bijective φ :=
      ⟨fun _ _ h => hψ_inj (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨p, rfl⟩⟩
    let eH : q2TriGraph m₀₁ m₁₂ m₀₂ ≃g G.induce (H : Set V) :=
      { toEquiv := Equiv.ofBijective φ hφ_bij
        map_rel_iff' := fun {p q} => hψ_adj p q }
    refine ⟨H, ⟨eH.symm.trans (q2TriGraphIsoL23 hhol)⟩, ?_, ?_⟩
    · intro x hx; obtain ⟨⟨r, s⟩, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨(r, s + 1), Finset.mem_univ _, ?_⟩
      change (g ^ (s + 1).val) (F.iRep (uv r)) = g ((g ^ s.val) (F.iRep (uv r)))
      rw [g_pow_eq hg3]
    · intro x hx; obtain ⟨⟨r, s⟩, _, rfl⟩ := Finset.mem_image.mp hx
      change ¬ G.Adj (F.iVert (uv r) s) (g ((g ^ s.val) (F.iRep (uv r))))
      rw [g_pow_eq hg3]; exact F.iVert_nadj_self hg3 _ _ _

/-- **Tightness Corollary (`X`-row-sum `= 1` for Class `3B`):**
Any `Q = 2` triangle `{u₀, u₁, u₂}` in `F.q2IGraph` satisfies `X[a, u₀] + X[a, u₁] + X[a, u₂] = 1`
for every triangle orbit `a : Fin 6`. -/
theorem q2_triangle_x_row_sum_eq_one (hG : IsConway99 G) (F : P3Case1Frame G g)
    (hg3 : g ^ 3 = 1) {u₀ u₁ u₂ : Fin 27}
    (ha01 : (F.q2IGraph hg3).Adj u₀ u₁) (ha12 : (F.q2IGraph hg3).Adj u₁ u₂)
    (ha02 : (F.q2IGraph hg3).Adj u₀ u₂) (a : Fin 6) :
    (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert a 0) (F.iVert u₀ s)).card +
      (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert a 0) (F.iVert u₁ s)).card +
      (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert a 0) (F.iVert u₂ s)).card = 1 := by
  obtain ⟨m₀₁, hm₀₁⟩ := F.q2I_exists_missing_shift hg3 ha01
  obtain ⟨m₁₂, hm₁₂⟩ := F.q2I_exists_missing_shift hg3 ha12
  obtain ⟨m₀₂, hm₀₂⟩ := F.q2I_exists_missing_shift hg3 ha02
  let uv : Fin 3 → Fin 27 := ![u₀, u₁, u₂]
  let ψ : Fin 3 × Fin 3 → V := fun p => F.iVert (uv p.1) p.2
  let H : Finset V := Finset.univ.image ψ
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
    obtain ⟨hu, hs⟩ := F.iVert_inj h
    have hr : r₁ = r₂ := by
      have h01 := ha01.1; have h12 := ha12.1; have h02 := ha02.1
      fin_cases r₁ <;> fin_cases r₂ <;> simp_all [uv]
    exact Prod.ext hr hs
  have hψ_adj : ∀ p q : Fin 3 × Fin 3,
      G.Adj (ψ p) (ψ q) ↔ (q2TriGraph m₀₁ m₁₂ m₀₂).Adj p q := by
    rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
    match r₁, r₂ with
    | 0, 0 | 1, 1 | 2, 2 => simp [ψ, uv, q2TriGraph, F.iVert_nadj_self hg3]
    | 0, 1 => simpa [ψ, uv, q2TriGraph] using hm₀₁ s₁ s₂
    | 1, 0 => simpa [ψ, uv, q2TriGraph] using
        Iff.trans ⟨fun h => h.symm, fun h => h.symm⟩ (hm₀₁ s₂ s₁)
    | 1, 2 => simpa [ψ, uv, q2TriGraph] using hm₁₂ s₁ s₂
    | 2, 1 => simpa [ψ, uv, q2TriGraph] using
        Iff.trans ⟨fun h => h.symm, fun h => h.symm⟩ (hm₁₂ s₂ s₁)
    | 0, 2 => simpa [ψ, uv, q2TriGraph] using hm₀₂ s₁ s₂
    | 2, 0 => simpa [ψ, uv, q2TriGraph] using
        Iff.trans ⟨fun h => h.symm, fun h => h.symm⟩ (hm₀₂ s₂ s₁)
  have hhol : m₀₁ + m₁₂ = m₀₂ := by
    by_contra hne
    obtain ⟨p, q, w₁, w₂, hwne, hpq, hpw₁, hqw₁, hpw₂, hqw₂⟩ := q2TriGraph_violates_lambda1 hne
    have h1 := hG.srg.adj_common ((hψ_adj p q).mpr hpq)
    have hsub : ({ψ w₁, ψ w₂} : Finset V) ⊆ G.neighborFinset (ψ p) ∩ G.neighborFinset (ψ q) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr ((hψ_adj p w₁).mpr hpw₁),
           (SimpleGraph.mem_neighborFinset G _ _).mpr ((hψ_adj q w₁).mpr hqw₁)⟩
      · exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr ((hψ_adj p w₂).mpr hpw₂),
           (SimpleGraph.mem_neighborFinset G _ _).mpr ((hψ_adj q w₂).mpr hqw₂)⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (hψ_inj.ne hwne)] at hle; omega
  let eH : q2TriGraph m₀₁ m₁₂ m₀₂ ≃g G.induce (H : Set V) :=
    { toEquiv := Equiv.ofBijective (fun p => ⟨ψ p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩)
        ⟨fun _ _ h => hψ_inj (congrArg Subtype.val h),
         fun ⟨_, hx⟩ => by obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨p, rfl⟩⟩
      map_rel_iff' := fun {p q} => hψ_adj p q }
  have hInd : IsInducedL23 G H :=
    (isInducedL23_iff_iso_rook3 G H).mpr ⟨eH.symm.trans (q2TriGraphIsoL23 hhol)⟩
  have hnotH : F.tVert a 0 ∉ H := by
    intro hm; obtain ⟨⟨r, s⟩, _, h⟩ := Finset.mem_image.mp hm
    exact F.tVert_ne_iVert a (uv r) 0 s h.symm
  have h1 := tight_subgraph_eq_one hG hInd hnotH
  have hHeq : H = F.iOrbit u₀ ∪ F.iOrbit u₁ ∪ F.iOrbit u₂ := by
    ext w; simp only [H, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
      P3Case1Frame.iOrbit, ψ]
    constructor
    · rintro ⟨⟨r, s⟩, rfl⟩; fin_cases r <;> simp [uv]
    · rintro ((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩)
      · exact ⟨(0, s), rfl⟩
      · exact ⟨(1, s), rfl⟩
      · exact ⟨(2, s), rfl⟩
  have hdisj : ∀ {x y : Fin 27}, x ≠ y → Disjoint (F.iOrbit x) (F.iOrbit y) := fun hxy => by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hw2
    exact hxy (F.iVert_inj h).1.symm
  have hcnt : ∀ v : Fin 27, (G.neighborFinset (F.tVert a 0) ∩ F.iOrbit v).card =
      (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert a 0) (F.iVert v s)).card := fun v => by
    refine (Finset.card_bij (fun s _ => F.iVert v s) ?_
      (fun _ _ _ _ h => (F.iVert_inj h).2) ?_).symm
    · intro s hs
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hs).2,
         Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · intro w hw; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
      exact ⟨s, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,
         (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1⟩, rfl⟩
  rw [hHeq, Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨(hdisj ha02.1).mono Finset.inter_subset_right Finset.inter_subset_right,
       (hdisj ha12.1).mono Finset.inter_subset_right Finset.inter_subset_right⟩),
    Finset.card_union_of_disjoint ((hdisj ha01.1).mono Finset.inter_subset_right Finset.inter_subset_right),
    hcnt u₀, hcnt u₁, hcnt u₂] at h1
  exact h1

/-- **Combined `p = 3` Case-1 Elimination:** if both `F.h6Graph` and `F.q2IGraph` are `K_3`-free,
then Conway-99 contains no `g`-stabilized induced `L_2(3)` subgraph at all. -/
theorem no_stabilized_l23_of_k3_free (hG : IsConway99 G) (F : P3Case1Frame G g)
    (hg3 : g ^ 3 = 1)
    (hh6 : ∀ a₀ a₁ a₂ : Fin 6, ¬ ((F.h6Graph hg3).Adj a₀ a₁ ∧
      (F.h6Graph hg3).Adj a₁ a₂ ∧ (F.h6Graph hg3).Adj a₀ a₂))
    (hq2 : ∀ u₀ u₁ u₂ : Fin 27, ¬ ((F.q2IGraph hg3).Adj u₀ u₁ ∧
      (F.q2IGraph hg3).Adj u₁ u₂ ∧ (F.q2IGraph hg3).Adj u₀ u₂))
    (H : Finset V) (hH : Nonempty (G.induce (H : Set V) ≃g rook3))
    (hstab : ∀ x ∈ H, g x ∈ H) : False := by
  have hg1 : g ≠ 1 := fun h => by
    have h0 : g (F.tRep 0) = F.tRep 0 := congrArg (fun φ : G ≃g G => φ (F.tRep 0)) h
    have ha := F.t_adj 0; rw [h0] at ha; exact G.loopless.irrefl _ ha
  rcases conway99_l23_order3_class3A_or_3B hG g hg1 hg3 H hH hstab with ⟨h3A, _⟩ | h3B
  · obtain ⟨a₀, a₁, a₂, h1, h2, h3⟩ := (class3A_iff_h6_triangle hG F hg3).mp ⟨H, hH, hstab, h3A⟩
    exact hh6 a₀ a₁ a₂ ⟨h1, h2, h3⟩
  · obtain ⟨u₀, u₁, u₂, h1, h2, h3⟩ := (class3B_iff_q2_triangle hG F hg3).mp ⟨H, hH, hstab, h3B⟩
    exact hq2 u₀ u₁ u₂ ⟨h1, h2, h3⟩

end Case1Geometry

/-! ### Section 5: Concrete `H#52` (`C_6`), `H#122` (`K_{3,3}`), and `H#121` (`K_3 □ K_2`) -/

/-- Exact `6 × 6` canonical adjacency matrix `C1S_H52` (`C_6`) from `CASE1_36_LP_HX`. -/
def h52Adj : Fin 6 → Fin 6 → Bool
  | 0, 1 | 0, 5 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 | 3, 4 | 4, 3 | 4, 5 | 5, 0 | 5, 4 => true
  | _, _ => false

/-- Concrete `6`-vertex graph `H#52 ≅ C_6`. -/
def h52Graph : SimpleGraph (Fin 6) where
  Adj a b := h52Adj a b = true
  symm := ⟨by intro a b; fin_cases a <;> fin_cases b <;> decide⟩
  loopless := ⟨by intro a; fin_cases a <;> decide⟩

instance : DecidableRel h52Graph.Adj := fun a b =>
  inferInstanceAs (Decidable (h52Adj a b = true))

/-- Exact `6 × 6` canonical adjacency matrix `C1S_H122` (`K_{3,3}`) from `CASE1_36_LP_HX`. -/
def h122Adj : Fin 6 → Fin 6 → Bool := fun a b => (a.val + b.val) % 2 == 1

/-- Concrete `6`-vertex graph `H#122 ≅ K_{3,3}`. -/
def h122Graph : SimpleGraph (Fin 6) where
  Adj a b := h122Adj a b = true
  symm := ⟨by intro a b; fin_cases a <;> fin_cases b <;> decide⟩
  loopless := ⟨by intro a; fin_cases a <;> decide⟩

instance : DecidableRel h122Graph.Adj := fun a b =>
  inferInstanceAs (Decidable (h122Adj a b = true))

/-- Exact `6 × 6` canonical adjacency matrix `C1S_H121` (`K_3 □ K_2`) from `CASE1_36_LP_HX`
(positive control containing two vertex-disjoint triangles `{0, 2, 3}` and `{1, 4, 5}`). -/
def h121Adj : Fin 6 → Fin 6 → Bool
  | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 4 | 1, 5
  | 2, 0 | 2, 3 | 2, 5
  | 3, 0 | 3, 2 | 3, 4
  | 4, 1 | 4, 3 | 4, 5
  | 5, 1 | 5, 2 | 5, 4 => true
  | _, _ => false

/-- Concrete `6`-vertex graph `H#121 ≅ K_3 □ K_2`. -/
def h121Graph : SimpleGraph (Fin 6) where
  Adj a b := h121Adj a b = true
  symm := ⟨by intro a b; fin_cases a <;> fin_cases b <;> decide⟩
  loopless := ⟨by intro a; fin_cases a <;> decide⟩

instance : DecidableRel h121Graph.Adj := fun a b =>
  inferInstanceAs (Decidable (h121Adj a b = true))

/-- `H#52` is `K_3`-free (`0` triangles). -/
theorem h52Graph_k3_free :
    ∀ a b c : Fin 6, ¬ (h52Graph.Adj a b ∧ h52Graph.Adj b c ∧ h52Graph.Adj a c) := by
  decide

/-- `H#122` is `K_3`-free (`0` triangles). -/
theorem h122Graph_k3_free :
    ∀ a b c : Fin 6, ¬ (h122Graph.Adj a b ∧ h122Graph.Adj b c ∧ h122Graph.Adj a c) := by
  decide

/-- Positive control: `H#121` matches `C1S_H121` and hosts two vertex-disjoint triangles
`{0, 2, 3}` and `{1, 4, 5}`. -/
theorem h121Graph_two_disjoint_triangles :
    (h121Graph.Adj 0 2 ∧ h121Graph.Adj 2 3 ∧ h121Graph.Adj 0 3) ∧
    (h121Graph.Adj 1 4 ∧ h121Graph.Adj 4 5 ∧ h121Graph.Adj 1 5) ∧
    Disjoint ({0, 2, 3} : Finset (Fin 6)) {1, 4, 5} := by
  decide

/-- Row-major `36`-entry bitstring verification against `C1S_H52` and `C1S_H122`. -/
theorem h52_h122_matrix_entries :
    (List.ofFn fun i : Fin 6 => List.ofFn fun j : Fin 6 => if h52Adj i j then (1 : Nat) else 0) =
      [[0, 1, 0, 0, 0, 1],
       [1, 0, 1, 0, 0, 0],
       [0, 1, 0, 1, 0, 0],
       [0, 0, 1, 0, 1, 0],
       [0, 0, 0, 1, 0, 1],
       [1, 0, 0, 0, 1, 0]] ∧
    (List.ofFn fun i : Fin 6 => List.ofFn fun j : Fin 6 => if h122Adj i j then (1 : Nat) else 0) =
      [[0, 1, 0, 1, 0, 1],
       [1, 0, 1, 0, 1, 0],
       [0, 1, 0, 1, 0, 1],
       [1, 0, 1, 0, 1, 0],
       [0, 1, 0, 1, 0, 1],
       [1, 0, 1, 0, 1, 0]] := by
  decide

/-- No `K_3`-free `H_6` (in particular `H#52` or `H#122`) can host ANY Class-`3A`
`g`-stabilized induced `L_2(3)` subgraph in Conway-99. -/
theorem no_class3A_of_h6_k3_free {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : G ≃g G}
    (hG : IsConway99 G) (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    {K : SimpleGraph (Fin 6)} (e : F.h6Graph hg3 ≃g K)
    (hK : ∀ a b c : Fin 6, ¬ (K.Adj a b ∧ K.Adj b c ∧ K.Adj a c)) :
    ¬ ∃ H : Finset V, Nonempty (G.induce (H : Set V) ≃g rook3) ∧
      (∀ x ∈ H, g x ∈ H) ∧ (∀ x ∈ H, G.Adj x (g x)) := by
  intro hex
  obtain ⟨a₀, a₁, a₂, h1, h2, h3⟩ := (class3A_iff_h6_triangle hG F hg3).mp hex
  exact hK (e a₀) (e a₁) (e a₂) ⟨e.map_rel_iff.mpr h1, e.map_rel_iff.mpr h2, e.map_rel_iff.mpr h3⟩

/-- Concrete corollary: `H#52` (`C_6`) cannot host any Class-`3A` `g`-stabilized `L_2(3)`. -/
theorem h52_no_class3A {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : G ≃g G}
    (hG : IsConway99 G) (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    (e : F.h6Graph hg3 ≃g h52Graph) :
    ¬ ∃ H : Finset V, Nonempty (G.induce (H : Set V) ≃g rook3) ∧
      (∀ x ∈ H, g x ∈ H) ∧ (∀ x ∈ H, G.Adj x (g x)) :=
  no_class3A_of_h6_k3_free hG F hg3 e h52Graph_k3_free

/-- Concrete corollary: `H#122` (`K_{3,3}`) cannot host any Class-`3A` `g`-stabilized `L_2(3)`. -/
theorem h122_no_class3A {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : G ≃g G}
    (hG : IsConway99 G) (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    (e : F.h6Graph hg3 ≃g h122Graph) :
    ¬ ∃ H : Finset V, Nonempty (G.induce (H : Set V) ≃g rook3) ∧
      (∀ x ∈ H, g x ∈ H) ∧ (∀ x ∈ H, G.Adj x (g x)) :=
  no_class3A_of_h6_k3_free hG F hg3 e h122Graph_k3_free

end L23Class3B

end Graphs.Conway99
