import Graphs.Conway99.L23AntiAut
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Unconditional Impossibility of `G₁₄₄ = Aut(L₂(3)) ∪ AntiAut(L₂(3))` `11 × L₂(3)` Partitions in Conway-99

Building on `Graphs.Conway99.L23Structure`, `Graphs.Conway99.L23Order3`, and
`Graphs.Conway99.L23AntiAut`, this module generalizes the pure-`AntiAut` obstruction of
`L23AntiAut.lean` to the **entire `144`-element affine group** `G₁₄₄ = Aut(L₂(3)) ∪ AntiAut(L₂(3))`
(`IDEAS.md` v2 `[A8]`):

**No Conway-99 graph `srg(99, 14, 1, 2)` — with ZERO automorphism-group assumption (whether
`|Aut(G)| = 1` or `|Aut(G)| > 1`) — can partition into `11` pairwise disjoint induced `L₂(3)`
subgraphs whose `55` pairwise tight-subgraph matchings all lie in `G₁₄₄ = Aut(L₂(3)) ∪ AntiAut(L₂(3))`.**

Complete 5-step proof (zero `sorry`, zero `native_decide`, zero brute-force enumeration, standard
axioms only):

1. **RED = disjoint cliques (`antiAut_has_adj_image`):**
   Color `{a, b} ∈ E(K₁₁)` RED if `P_{ab} ∈ Aut(L₂(3))` (forcing `S_{ab} = I + 2 \overline{A₀}`)
   and BLUE if `P_{ab} ∈ AntiAut(L₂(3))` (forcing `S_{ab} = J₉`). Every `L ∈ linAnti` satisfies
   `det(L - I) ≠ 0`, so every `P ∈ AntiAut` maps some `v ∈ 𝔽₃²` to an adjacent vertex (`0`
   elements of `AntiAut` lie in `supp(I + \overline{A₀})`). Hence no `(2 RED, 1 BLUE)` triangle
   exists, so RED is an equivalence relation partitioning `Fin 11` into disjoint cliques
   `C₁ ⊔ … ⊔ C_m`.
2. **Zero `Aut`/`AntiAut` disjointness on `𝔽₃²` (`linAut_sub_linAnti_det_ne_zero`,
   `aut_antiAut_not_disjoint`):**
   `det(L₁ - L₂) ≠ 0` in `ZMod 3` for ALL `64/64` pairs `(L₁ ∈ linAut, L₂ ∈ linAnti)` (reduced
   algebraically via `L₁ - L₂ = L₁ (1 - L₁⁻¹ L₂)` to `linAnti_det_one_sub_ne_zero`), so no
   `Aut` permutation and `AntiAut` permutation are ever disjoint on `𝔽₃²`.
3. **`m ≥ 3` impossible (`no_g144_l23_partition`):**
   On any BLUE edge `{x, u}` between two cliques, a third clique `w` produces an `Aut` composition
   `P_{xw} P_{wu}` while any intra-clique neighbor `y` of `x` produces an `AntiAut` composition
   `P_{xy} P_{yu}`, contradicting `S_{xu} = J₉` disjointness. Hence `|C_i| = 1` for all `i`
   (pure-`AntiAut`), killed directly by `L23AntiAut.no_pure_antiAut_l23_family` (`7 ≤ 11`).
4. **`m = 2` (`C₁ ⊔ C₂, r₁ + r₂ = 11`) impossible (`no_g144_l23_two_cliques`):**
   Summing `S_{ac} = J₉` (`a ∈ C₁, c ∈ C₂`) over all `36` directed edges and `36` directed
   non-edges of `L₂(3)` yields `36 = ∑_{b ∈ C₂ \ {c}} (9 - fp(R_b)) ≤ 9 (r₂ - 1)` and
   `36 = ∑_{b ∈ C₁ \ {a}} (9 - fp(Q_b)) ≤ 9 (r₁ - 1)`, forcing WLOG `(r₁, r₂) = (6, 5)`.
   Saturation forces `fp(R_b) = 0` for all `a ∈ C₁` and distinct `c, b ∈ C₂`; by
   `inElem11_affine_profile` this forces linear part `L_{ca} L_{ab} L_{bc} = 1`, hence
   `L_{xy} L_{yz} L_{zx} = 1` on all triples in `C₂`, so every pair in `C₂` lies in a unique
   zero-holonomy triangle in `C₂`. By `sts_three_dvd_choose_two`, `3 ∣ C(5, 2) = 10`, contradiction.
5. **`m = 1` (pure-`Aut` on `Fin 11`) impossible (`no_g144_l23_pure_aut`):**
   Gauge-fixing `L'_{0,a} = 1` (`a ≠ 0`), `tr(S'_{0,a}) = 9` forces at most `3` non-`1` incident
   edges at every vertex `a ≠ 0` (since every non-`1` element of `elem11` has `fp = 3`). If any
   edge `{a, b}` had `L'_{ab} ≠ 1`, at least `1 + (8 - 2 - 2) = 5` indices `c ≠ a, b` would give
   linear part `L'_{ba} ≠ 1`, forcing `9 = tr(S'_{ab}) ≥ 5 · 3 = 15`, contradiction. Hence all
   `L'_{ab} = 1`, so every pair in `Fin 11` lies in a unique zero-holonomy triangle, giving
   `3 ∣ C(11, 2) = 55`, contradiction.
6. **Coordinate-free Conway-99 graph-level theorems (`conway99_eleven_l23_offdiag_eq`,
   `conway99_no_eleven_g144_l23`):**
   Derives the exact `11 × L₂(3)` off-diagonal SRG identity directly from `IsConway99 G` and
   `tight_subgraph_eq_one`, eliminating all `G₁₄₄`-matched `11 × L₂(3)` partitions of Conway-99.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section L23G144

/-! ### Section 1: `IsAut`, `IsG144`, `InElem11`, and Exact `64/64` Determinant Non-Vanishing -/

/-- An automorphism of `L₂(3)` as a permutation of `Vec2 = 𝔽₃²`. -/
def IsAut (P : Equiv.Perm Vec2) : Prop :=
  ∀ u v : Vec2, rook3Z.Adj (P u) (P v) ↔ rook3Z.Adj u v

/-- Membership in the `144`-element affine group `G₁₄₄ = Aut(L₂(3)) ∪ AntiAut(L₂(3))`. -/
def IsG144 (P : Equiv.Perm Vec2) : Prop :=
  IsAut P ∨ IsAntiAut P

/-- The `11`-element subset `elem11 = supp(I + \overline{A₀}) ∩ Aut(L₂(3))`: automorphisms of
`L₂(3)` that map no vertex to an adjacent vertex. -/
def InElem11 (P : Equiv.Perm Vec2) : Prop :=
  IsAut P ∧ ∀ v : Vec2, ¬ rook3Z.Adj (P v) v

/-- Number of fixed points of a permutation on `Vec2 = 𝔽₃²`. -/
def fixedPointCard (P : Equiv.Perm Vec2) : ℕ :=
  (Finset.univ.filter fun v : Vec2 => P v = v).card

/-- Coordinate-swap matrix `M₁ = [[0, 1], [1, 0]] ∈ linAut`. -/
def Mat2.swap1 : Mat2 := ⟨0, 1, 1, 0⟩

/-- Anti-diagonal swap matrix `M₂ = [[0, 2], [2, 0]] ∈ linAut`. -/
def Mat2.swap2 : Mat2 := ⟨0, 2, 2, 0⟩

private lemma zmod3_mul_ne_zero' {x y : ZMod 3} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  revert x y hx hy; decide

private lemma affinePerm_eq_iff' {M₁ M₂ : Mat2} (t₁ t₂ : Vec2) :
    (∀ v : Vec2, M₁.apply v + t₁ = M₂.apply v + t₂) ↔ M₁ = M₂ ∧ t₁ = t₂ := by
  constructor
  · intro h
    have ht : t₁ = t₂ := by simpa [Mat2.apply] using h (0, 0)
    subst ht
    have h10 : M₁.apply (1, 0) = M₂.apply (1, 0) := add_right_cancel (h (1, 0))
    have h01 : M₁.apply (0, 1) = M₂.apply (0, 1) := add_right_cancel (h (0, 1))
    refine ⟨?_, rfl⟩
    ext
    · simpa [Mat2.apply] using congrArg Prod.fst h10
    · simpa [Mat2.apply] using congrArg Prod.fst h01
    · simpa [Mat2.apply] using congrArg Prod.snd h10
    · simpa [Mat2.apply] using congrArg Prod.snd h01
  · rintro ⟨rfl, rfl⟩ _; rfl

private lemma isLinAut_mul_linAut {A B : Mat2} (hA : A.IsLinAut) (hB : B.IsLinAut) :
    (A * B).IsLinAut := by
  rcases hA with ⟨aa, ad, ab, ac⟩ | ⟨aa, ad, ab, ac⟩ <;>
  rcases hB with ⟨ba, bd, bb, bc⟩ | ⟨ba, bd, bb, bc⟩
  · left; refine ⟨?_, ?_, ?_, ?_⟩
    · change A.a * B.a + A.b * B.c ≠ 0; rw [ab, zero_mul, add_zero]; exact zmod3_mul_ne_zero' aa ba
    · change A.c * B.b + A.d * B.d ≠ 0; rw [ac, zero_mul, zero_add]; exact zmod3_mul_ne_zero' ad bd
    · change A.a * B.b + A.b * B.d = 0; rw [bb, ab, mul_zero, zero_mul, add_zero]
    · change A.c * B.a + A.d * B.c = 0; rw [ac, bc, zero_mul, mul_zero, add_zero]
  · right; refine ⟨?_, ?_, ?_, ?_⟩
    · change A.a * B.a + A.b * B.c = 0; rw [ba, ab, mul_zero, zero_mul, add_zero]
    · change A.c * B.b + A.d * B.d = 0; rw [ac, bd, zero_mul, mul_zero, add_zero]
    · change A.a * B.b + A.b * B.d ≠ 0; rw [ab, zero_mul, add_zero]; exact zmod3_mul_ne_zero' aa bb
    · change A.c * B.a + A.d * B.c ≠ 0; rw [ac, zero_mul, zero_add]; exact zmod3_mul_ne_zero' ad bc
  · right; refine ⟨?_, ?_, ?_, ?_⟩
    · change A.a * B.a + A.b * B.c = 0; rw [aa, bc, zero_mul, mul_zero, add_zero]
    · change A.c * B.b + A.d * B.d = 0; rw [bb, ad, mul_zero, zero_mul, add_zero]
    · change A.a * B.b + A.b * B.d ≠ 0; rw [aa, zero_mul, zero_add]; exact zmod3_mul_ne_zero' ab bd
    · change A.c * B.a + A.d * B.c ≠ 0; rw [ad, zero_mul, add_zero]; exact zmod3_mul_ne_zero' ac ba
  · left; refine ⟨?_, ?_, ?_, ?_⟩
    · change A.a * B.a + A.b * B.c ≠ 0; rw [aa, zero_mul, zero_add]; exact zmod3_mul_ne_zero' ab bc
    · change A.c * B.b + A.d * B.d ≠ 0; rw [ad, zero_mul, add_zero]; exact zmod3_mul_ne_zero' ac bb
    · change A.a * B.b + A.b * B.d = 0; rw [aa, bd, zero_mul, mul_zero, add_zero]
    · change A.c * B.a + A.d * B.c = 0; rw [ba, ad, mul_zero, zero_mul, add_zero]

private lemma isAut_iff_affine (P : Equiv.Perm Vec2) :
    IsAut P ↔ ∃! p : Mat2 × Vec2, p.1.IsLinAut ∧ ∀ v : Vec2, P v = p.1.apply v + p.2 := by
  constructor
  · intro hP
    let φ : rook3Z ≃g rook3Z := { toEquiv := P, map_rel_iff' := fun {u v} => hP u v }
    exact rook3Z_aut_affine φ
  · rintro ⟨⟨M, t⟩, ⟨hM, hEq⟩, _⟩ u v
    rw [hEq u, hEq v]
    have htr : ∀ x y : Vec2, rook3Z.Adj (x + t) (y + t) ↔ rook3Z.Adj x y := fun x y => by
      rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩; rcases t with ⟨t₁, t₂⟩
      simp [rook3Z, add_left_inj]
    rw [htr]
    exact Mat2.isLinAut_preserves_rook3Z hM u v

private lemma isAut_not_isAntiAut {P : Equiv.Perm Vec2} (h1 : IsAut P) (h2 : IsAntiAut P) :
    False := by
  have h01 : rook3Z.Adj ((0 : ZMod 3), (0 : ZMod 3)) (1, 0) := by decide
  exact ((h2 _ _).mp ((h1 _ _).mpr h01)).2 h01

private lemma isAut_inv {P : Equiv.Perm Vec2} (hP : IsAut P) : IsAut P⁻¹ := fun u v => by
  have h := hP (P⁻¹ u) (P⁻¹ v)
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
  exact h.symm

private lemma isAntiAut_inv {P : Equiv.Perm Vec2} (hP : IsAntiAut P) : IsAntiAut P⁻¹ := by
  intro u v
  have h := hP (P⁻¹ u) (P⁻¹ v)
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
  have hne : P.symm u ≠ P.symm v ↔ u ≠ v := by simp [P.symm.injective.eq_iff]
  by_cases huv : u = v
  · subst huv; simp [rook3Z]
  · have hne' : P.symm u ≠ P.symm v := hne.mpr huv
    simp only [Equiv.Perm.inv_def, huv, ne_eq, not_false_eq_true, true_and] at h ⊢
    exact ⟨fun ha hna => (h.mp hna).2 ha, fun hna => by
      by_contra ha
      exact hna (h.mpr ⟨hne', ha⟩)⟩

private lemma isAut_mul_isAut {P Q : Equiv.Perm Vec2} (hP : IsAut P) (hQ : IsAut Q) :
    IsAut (P * Q) := fun u v => by
  simp only [Equiv.Perm.mul_apply]; exact (hP _ _).trans (hQ u v)

private lemma isAut_mul_isAntiAut {P Q : Equiv.Perm Vec2} (hP : IsAut P) (hQ : IsAntiAut Q) :
    IsAntiAut (P * Q) := fun u v => by
  simp only [Equiv.Perm.mul_apply]; exact (hP _ _).trans (hQ u v)

private lemma isAntiAut_mul_isAut {P Q : Equiv.Perm Vec2} (hP : IsAntiAut P) (hQ : IsAut Q) :
    IsAntiAut (P * Q) := fun u v => by
  simp only [Equiv.Perm.mul_apply]
  rw [hP (Q u) (Q v), Q.injective.ne_iff, hQ u v]

private lemma isAntiAut_mul_isAntiAut {P Q : Equiv.Perm Vec2} (hP : IsAntiAut P)
    (hQ : IsAntiAut Q) : IsAut (P * Q) := fun u v => by
  simp only [Equiv.Perm.mul_apply]
  rw [hP (Q u) (Q v), Q.injective.ne_iff, hQ u v]
  by_cases huv : u = v
  · subst huv; simp [rook3Z]
  · simp [huv]

private lemma inElem11_inv {P : Equiv.Perm Vec2} (hP : InElem11 P) : InElem11 P⁻¹ := by
  refine ⟨isAut_inv hP.1, fun v hadj => ?_⟩
  have h := hP.2 (P⁻¹ v)
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
  exact h hadj.symm

/-- Every linear anti-automorphism `L ∈ linAnti` has `det(1 - L) ≠ 0` in `ZMod 3`. -/
theorem linAnti_det_one_sub_ne_zero (L : Mat2) (hL : L.IsLinAnti) : (1 - L).det ≠ 0 := by
  revert L hL; decide

/-- **Step 2 (`64/64` Determinant Non-Vanishing):**
For ALL `L₁ ∈ linAut` and `L₂ ∈ linAnti`, `det(L₁ - L₂) ≠ 0` in `ZMod 3`. -/
theorem linAut_sub_linAnti_det_ne_zero (L₁ L₂ : Mat2)
    (h1 : L₁.IsLinAut) (h2 : L₂.IsLinAnti) :
    (L₁ - L₂).det ≠ 0 := by
  have h1det : L₁.det ≠ 0 := Mat2.isLinAut_det_ne_zero h1
  have hfac : L₁ - L₂ = L₁ * (1 - L₁.inv * L₂) := by
    rw [Mat2.mul_sub, Mat2.mul_one, ← Mat2.mul_assoc, Mat2.mul_inv_of_det_ne_zero h1det,
      Mat2.one_mul]
  rw [hfac, Mat2.det_mul]
  exact zmod3_mul_ne_zero' h1det
    (linAnti_det_one_sub_ne_zero _ (Mat2.isLinAut_mul_linAnti (Mat2.isLinAut_inv h1) h2))

private lemma linAnti_det_sub_one_ne_zero (L : Mat2) (hL : L.IsLinAnti) : (L - 1).det ≠ 0 := by
  revert L hL; decide

/-- **Step 1 (Zero `AntiAut`s in `supp(I + \overline{A₀})`):**
Every anti-automorphism `P ∈ AntiAut(L₂(3))` maps at least one vertex `v ∈ 𝔽₃²` to an adjacent
vertex (`rook3Z.Adj (P v) v`). -/
theorem antiAut_has_adj_image {P : Equiv.Perm Vec2} (hP : IsAntiAut P) :
    ∃ v : Vec2, rook3Z.Adj (P v) v := by
  obtain ⟨⟨L, t⟩, ⟨hL, hEq⟩, _⟩ := (rook3Z_antiAut_affine P).mp hP
  have hdet : (L - 1).det ≠ 0 := linAnti_det_sub_one_ne_zero L hL
  let v : Vec2 := (L - 1).inv.apply ((1, 0) - t)
  have hv : (L - 1).apply v = (1, 0) - t := by
    dsimp only [v]
    rw [← Mat2.apply_mul, Mat2.mul_inv_of_det_ne_zero hdet, Mat2.apply_one]
  rw [Mat2.apply_sub, Mat2.apply_one] at hv
  have hPv : P v = v + (1, 0) := by
    rw [hEq v]
    have h1 : (L.apply v).1 - v.1 = 1 - t.1 := congrArg Prod.fst hv
    have h2 : (L.apply v).2 - v.2 = 0 - t.2 := congrArg Prod.snd hv
    apply Prod.ext
    · change (L.apply v).1 + t.1 = v.1 + 1; linear_combination h1
    · change (L.apply v).2 + t.2 = v.2 + 0; linear_combination h2
  have hadj : ∀ x : Vec2, rook3Z.Adj (x + (1, 0)) x := by decide
  exact ⟨v, hPv ▸ hadj v⟩

/-- **Step 2 (Zero `Aut`/`AntiAut` Disjointness on `𝔽₃²`):**
No automorphism `P ∈ Aut(L₂(3))` and anti-automorphism `Q ∈ AntiAut(L₂(3))` can be disjoint
(`∃ v, P v = Q v`). -/
theorem aut_antiAut_not_disjoint {P Q : Equiv.Perm Vec2} (hP : IsAut P) (hQ : IsAntiAut Q) :
    ∃ v : Vec2, P v = Q v := by
  by_contra h
  push Not at h
  obtain ⟨⟨L₁, t₁⟩, ⟨hL₁, hP_eq⟩, _⟩ := (isAut_iff_affine P).mp hP
  obtain ⟨⟨L₂, t₂⟩, ⟨hL₂, hQ_eq⟩, _⟩ := (rook3Z_antiAut_affine Q).mp hQ
  have hdisj : ∀ v : Vec2, L₁.apply v + t₁ ≠ L₂.apply v + t₂ := fun v => by
    rw [← hP_eq v, ← hQ_eq v]; exact h v
  exact linAut_sub_linAnti_det_ne_zero L₁ L₂ hL₁ hL₂ (affine_disjoint_forces_det_zero hdisj)

/-- **Exact Linear & Fixed-Point Profile of the `11` Elements of `elem11`:**
If `P ∈ InElem11` has affine representation `v ↦ M v + t` (`M ∈ linAut`), then:
- `M ∈ {1, swap1, swap2}`,
- if `M = 1`, then either `fp(P) = 9` and `P = 1`, or `fp(P) = 0`,
- if `M ≠ 1`, then `fp(P) = 3`. -/
theorem inElem11_affine_profile {P : Equiv.Perm Vec2} {M : Mat2} {t : Vec2}
    (h11 : InElem11 P) (hM : M.IsLinAut) (hEq : ∀ v : Vec2, P v = M.apply v + t) :
    (M = 1 ∨ M = Mat2.swap1 ∨ M = Mat2.swap2) ∧
    (M = 1 → (fixedPointCard P = 9 ∧ P = 1) ∨ fixedPointCard P = 0) ∧
    (M ≠ 1 → fixedPointCard P = 3) := by
  have hno : ∀ v : Vec2, ¬ rook3Z.Adj (M.apply v + t) v := fun v => by
    rw [← hEq v]; exact h11.2 v
  have hfp_eq : fixedPointCard P = (Finset.univ.filter fun v : Vec2 => M.apply v + t = v).card := by
    simp only [fixedPointCard, hEq]
  have h8 : ∀ X : Mat2, X.IsLinAut →
      X = 1 ∨ X = Mat2.swap1 ∨ X = Mat2.swap2 ∨
      X = ⟨1, 0, 0, 2⟩ ∨ X = ⟨2, 0, 0, 1⟩ ∨ X = ⟨2, 0, 0, 2⟩ ∨
      X = ⟨0, 1, 2, 0⟩ ∨ X = ⟨0, 2, 1, 0⟩ := by decide
  rcases h8 M hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Or.inl rfl, fun _ => ?_, fun hne => absurd rfl hne⟩
    have hcase : ∀ s : Vec2, (∀ v : Vec2, ¬ rook3Z.Adj ((1 : Mat2).apply v + s) v) →
        ((Finset.univ.filter fun v : Vec2 => (1 : Mat2).apply v + s = v).card = 9 ∧ s = (0, 0)) ∨
        (Finset.univ.filter fun v : Vec2 => (1 : Mat2).apply v + s = v).card = 0 := by decide
    rcases hcase t hno with ⟨h9, rfl⟩ | h0
    · left
      refine ⟨hfp_eq.trans h9, Equiv.ext fun v => ?_⟩
      rw [hEq v, Mat2.apply_one]
      exact Prod.ext (add_zero v.1) (add_zero v.2)
    · exact Or.inr (hfp_eq.trans h0)
  · refine ⟨Or.inr (Or.inl rfl), fun h => absurd h (by decide), fun _ => ?_⟩
    have h3 : ∀ s : Vec2, (∀ v : Vec2, ¬ rook3Z.Adj (Mat2.swap1.apply v + s) v) →
        (Finset.univ.filter fun v : Vec2 => Mat2.swap1.apply v + s = v).card = 3 := by decide
    exact hfp_eq.trans (h3 t hno)
  · refine ⟨Or.inr (Or.inr rfl), fun h => absurd h (by decide), fun _ => ?_⟩
    have h3 : ∀ s : Vec2, (∀ v : Vec2, ¬ rook3Z.Adj (Mat2.swap2.apply v + s) v) →
        (Finset.univ.filter fun v : Vec2 => Mat2.swap2.apply v + s = v).card = 3 := by decide
    exact hfp_eq.trans (h3 t hno)
  · exfalso
    exact (by decide : ∀ s : Vec2, ¬ ∀ v : Vec2, ¬ rook3Z.Adj (Mat2.apply ⟨1, 0, 0, 2⟩ v + s) v) t hno
  · exfalso
    exact (by decide : ∀ s : Vec2, ¬ ∀ v : Vec2, ¬ rook3Z.Adj (Mat2.apply ⟨2, 0, 0, 1⟩ v + s) v) t hno
  · exfalso
    exact (by decide : ∀ s : Vec2, ¬ ∀ v : Vec2, ¬ rook3Z.Adj (Mat2.apply ⟨2, 0, 0, 2⟩ v + s) v) t hno
  · exfalso
    exact (by decide : ∀ s : Vec2, ¬ ∀ v : Vec2, ¬ rook3Z.Adj (Mat2.apply ⟨0, 1, 2, 0⟩ v + s) v) t hno
  · exfalso
    exact (by decide : ∀ s : Vec2, ¬ ∀ v : Vec2, ¬ rook3Z.Adj (Mat2.apply ⟨0, 2, 1, 0⟩ v + s) v) t hno

/-! ### Section 2: Reusable Steiner Triple Divisibility & Zero-Holonomy Counting -/

/-- **Steiner Triple Divisibility (`3 ∣ C(|S|, 2)`):**
If every `2`-subset of `S` is contained in a unique `3`-subset in `T`, then
`3 * T.card = S.card.choose 2`. -/
theorem sts_three_dvd_choose_two {α : Type*} [DecidableEq α] (S : Finset α)
    (T : Finset (Finset α))
    (hT_sub : ∀ t ∈ T, t ⊆ S ∧ t.card = 3)
    (hUnique : ∀ e ∈ S.powersetCard 2, ∃! t ∈ T, e ⊆ t) :
    3 * T.card = S.card.choose 2 := by
  classical
  let f : Finset α → Finset α := fun e =>
    if h : e ∈ S.powersetCard 2 then (hUnique e h).choose else ∅
  have hf_mem : ∀ e ∈ S.powersetCard 2, f e ∈ T := fun e he => by
    have : f e = (hUnique e he).choose := dite_eq_left_of_eq_true (eq_true he)
    rw [this]; exact (hUnique e he).choose_spec.1.1
  have hf_sub : ∀ e ∈ S.powersetCard 2, e ⊆ f e := fun e he => by
    have : f e = (hUnique e he).choose := dite_eq_left_of_eq_true (eq_true he)
    rw [this]; exact (hUnique e he).choose_spec.1.2
  have hf_eq : ∀ e ∈ S.powersetCard 2, ∀ t ∈ T, e ⊆ t → f e = t := fun e he t ht het => by
    have : f e = (hUnique e he).choose := dite_eq_left_of_eq_true (eq_true he)
    rw [this]; exact ((hUnique e he).choose_spec.2 t ⟨ht, het⟩).symm
  have hfib : ∀ t ∈ T, ((S.powersetCard 2).filter fun e => f e = t).card = 3 := by
    intro t ht
    have hEq : (S.powersetCard 2).filter (fun e => f e = t) = t.powersetCard 2 := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨heS, he2⟩, hfe⟩
        have he_mem : e ∈ S.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨heS, he2⟩
        exact ⟨hfe ▸ hf_sub e he_mem, he2⟩
      · rintro ⟨het, he2⟩
        have heS : e ⊆ S := het.trans (hT_sub t ht).1
        have he_mem : e ∈ S.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨heS, he2⟩
        exact ⟨⟨heS, he2⟩, hf_eq e he_mem t ht het⟩
    rw [hEq, Finset.card_powersetCard, (hT_sub t ht).2]
    decide
  have hsum := Finset.card_eq_sum_card_fiberwise (s := S.powersetCard 2) (t := T) (f := f) hf_mem
  rw [Finset.card_powersetCard, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
    mul_comm] at hsum
  exact hsum.symm

private lemma zeroHol_symm {P : Fin 11 → Fin 11 → Equiv.Perm Vec2}
    (hSym : ∀ a b : Fin 11, a ≠ b → P b a = (P a b)⁻¹)
    {x y z : Fin 11} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h : P x y * P y z * P z x = 1) :
    P y z * P z x * P x y = 1 ∧ P x z * P z y * P y x = 1 := by
  have hcyc : P y z * P z x * P x y = 1 := by
    calc P y z * P z x * P x y
        = (P x y)⁻¹ * (P x y * P y z * P z x) * P x y := by group
      _ = (P x y)⁻¹ * 1 * P x y := by rw [h]
      _ = 1 := by group
  have hrev : P x z * P z y * P y x = 1 := by
    have hinv : (P x y * P y z * P z x)⁻¹ = (1 : Equiv.Perm Vec2) := by rw [h]; exact inv_one
    rw [mul_inv_rev, mul_inv_rev, ← hSym z x hxz.symm, ← hSym y z hyz, ← hSym x y hxy,
      ← mul_assoc] at hinv
    exact hinv
  exact ⟨hcyc, hrev⟩

private lemma zeroHol_sts_divisibility {P : Fin 11 → Fin 11 → Equiv.Perm Vec2}
    (hSym : ∀ a b : Fin 11, a ≠ b → P b a = (P a b)⁻¹)
    (S : Finset (Fin 11))
    (hUnique : ∀ x ∈ S, ∀ z ∈ S, x ≠ z →
      ∃! y : Fin 11, y ∈ S ∧ y ≠ x ∧ y ≠ z ∧ P x y * P y z * P z x = 1) :
    ∃ m : ℕ, 3 * m = S.card.choose 2 := by
  classical
  let isZHT : Finset (Fin 11) → Prop := fun t =>
    ∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t, x ≠ y → y ≠ z → x ≠ z → P x y * P y z * P z x = 1
  let T : Finset (Finset (Fin 11)) := (S.powersetCard 3).filter isZHT
  refine ⟨T.card, sts_three_dvd_choose_two S T ?_ ?_⟩
  · intro t ht
    exact Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1
  · intro e he
    obtain ⟨heS, he2⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨x, z, hxz, rfl⟩ := Finset.card_eq_two.mp he2
    have hxS : x ∈ S := heS (by simp)
    have hzS : z ∈ S := heS (by simp)
    obtain ⟨y, ⟨hyS, hyx, hyz, hhol⟩, hy_uniq⟩ := hUnique x hxS z hzS hxz
    have ⟨hcyc1, hrev1⟩ := zeroHol_symm hSym hyx.symm hyz hxz hhol
    have ⟨hcyc2, hrev2⟩ := zeroHol_symm hSym hyz hxz.symm hyx hcyc1
    have ⟨_, hrev3⟩ := zeroHol_symm hSym hxz.symm hyx.symm hyz.symm hcyc2
    let t0 : Finset (Fin 11) := {x, y, z}
    have ht0_sub : t0 ⊆ S := by
      intro w hw; simp only [t0, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have ht0_card : t0.card = 3 := by
      dsimp only [t0]
      rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hxz]), Finset.card_pair hyz]
    have ht0_zht : isZHT t0 := by
      intro u hu v hv w hw huv hvw huw
      simp only [t0, Finset.mem_insert, Finset.mem_singleton] at hu hv hw
      rcases hu with rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl <;>
      first | exact absurd rfl huv | exact absurd rfl hvw | exact absurd rfl huw
            | exact hhol | exact hcyc1 | exact hcyc2 | exact hrev1 | exact hrev2 | exact hrev3
    have ht0_T : t0 ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨ht0_sub, ht0_card⟩, ht0_zht⟩
    have he_sub_t0 : ({x, z} : Finset (Fin 11)) ⊆ t0 := by
      intro w hw; simp only [t0, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
    refine ⟨t0, ⟨ht0_T, he_sub_t0⟩, ?_⟩
    rintro t ⟨htT, het⟩
    obtain ⟨htP, ht_zht⟩ := Finset.mem_filter.mp htT
    obtain ⟨htS, ht3⟩ := Finset.mem_powersetCard.mp htP
    have hdiff_card : (t \ {x, z}).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card het
      rw [Finset.card_pair hxz, ht3] at h
      omega
    obtain ⟨y', hy'_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hy'_mem_diff : y' ∈ t \ {x, z} := by rw [hy'_eq]; simp
    obtain ⟨hy'_t, hy'_not⟩ := Finset.mem_sdiff.mp hy'_mem_diff
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'_not
    have hy'_eq_y : y' = y :=
      hy_uniq y' ⟨htS hy'_t, hy'_not.1, hy'_not.2,
        ht_zht x (het (by simp)) y' hy'_t z (het (by simp))
          (Ne.symm hy'_not.1) hy'_not.2 hxz⟩
    ext w
    constructor
    · intro hw
      by_cases hwxz : w ∈ ({x, z} : Finset (Fin 11))
      · exact he_sub_t0 hwxz
      · have hw_diff : w ∈ t \ {x, z} := Finset.mem_sdiff.mpr ⟨hw, hwxz⟩
        rw [hy'_eq, Finset.mem_singleton] at hw_diff
        rw [hw_diff, hy'_eq_y]
        simp [t0]
    · intro hw
      simp only [t0, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact het (by simp)
      · exact hy'_eq_y ▸ hy'_t
      · exact het (by simp)

/-! ### Section 3: Shared SRG Sum Identities (`hAutEq`, `hAntiEq`) -/

private lemma autEq_mem_inElem11 {P : Fin 11 → Fin 11 → Equiv.Perm Vec2}
    (hAutEq : ∀ a b : Fin 11, a ≠ b → IsAut (P a b) → ∀ u v : Vec2,
      (Finset.univ.filter fun c : Fin 11 =>
        c ≠ a ∧ c ≠ b ∧ P a c (P c b (P b a v)) = u).card =
        if u = v then 1 else if rook3Z.Adj u v then 0 else 2)
    {a b c : Fin 11} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hAut : IsAut (P a b))
    (v : Vec2) :
    ¬ rook3Z.Adj ((P a c * P c b * P b a) v) v := by
  intro hadj
  set u := (P a c * P c b * P b a) v
  have hne : u ≠ v := rook3Z.ne_of_adj hadj
  have hcard := hAutEq a b hab hAut u v
  simp only [hne, ↓reduceIte, hadj] at hcard
  have hmem : c ∈ Finset.univ.filter (fun c' : Fin 11 =>
      c' ≠ a ∧ c' ≠ b ∧ P a c' (P c' b (P b a v)) = u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca, hcb, rfl⟩
  have hpos : 0 < (Finset.univ.filter fun c' : Fin 11 =>
      c' ≠ a ∧ c' ≠ b ∧ P a c' (P c' b (P b a v)) = u).card :=
    Finset.card_pos.mpr ⟨c, hmem⟩
  omega

private lemma autEq_trace_eq_nine {P : Fin 11 → Fin 11 → Equiv.Perm Vec2}
    (hAutEq : ∀ a b : Fin 11, a ≠ b → IsAut (P a b) → ∀ u v : Vec2,
      (Finset.univ.filter fun c : Fin 11 =>
        c ≠ a ∧ c ≠ b ∧ P a c (P c b (P b a v)) = u).card =
        if u = v then 1 else if rook3Z.Adj u v then 0 else 2)
    {a b : Fin 11} (hab : a ≠ b) (hAut : IsAut (P a b)) :
    ∑ c ∈ Finset.univ.filter (fun c : Fin 11 => c ≠ a ∧ c ≠ b),
      fixedPointCard (P a c * P c b * P b a) = 9 := by
  let S : Finset (Fin 11) := Finset.univ.filter fun c => c ≠ a ∧ c ≠ b
  have h1 : ∑ v : Vec2, (Finset.univ.filter fun c : Fin 11 =>
      c ≠ a ∧ c ≠ b ∧ P a c (P c b (P b a v)) = v).card = 9 := by
    have hpt : ∀ v : Vec2, (Finset.univ.filter fun c : Fin 11 =>
        c ≠ a ∧ c ≠ b ∧ P a c (P c b (P b a v)) = v).card = 1 := fun v => by
      simpa using hAutEq a b hab hAut v v
    rw [Finset.sum_congr rfl (fun v _ => hpt v), Finset.sum_const, Finset.card_univ]
    decide
  have h2 : ∑ v : Vec2, (Finset.univ.filter fun c : Fin 11 =>
      c ≠ a ∧ c ≠ b ∧ P a c (P c b (P b a v)) = v).card =
      ∑ c ∈ S, fixedPointCard (P a c * P c b * P b a) := by
    have hinner : ∀ v : Vec2, (Finset.univ.filter fun c : Fin 11 =>
        c ≠ a ∧ c ≠ b ∧ P a c (P c b (P b a v)) = v).card =
        ∑ c ∈ S, if (P a c * P c b * P b a) v = v then 1 else 0 := fun v => by
      rw [← Finset.card_filter]
      congr 1; ext c
      dsimp only [S]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Equiv.Perm.mul_apply, and_assoc]
    rw [Finset.sum_congr rfl (fun v _ => hinner v), Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.card_filter]; rfl
  exact h2.symm.trans h1

private lemma antiEq_sum_pred {P : Fin 11 → Fin 11 → Equiv.Perm Vec2}
    (hAntiEq : ∀ a b : Fin 11, a ≠ b → IsAntiAut (P a b) → ∀ u v : Vec2,
      (Finset.univ.filter fun c : Fin 11 =>
        c ≠ a ∧ c ≠ b ∧ P a c (P c b (P b a v)) = u).card = 1)
    {a c : Fin 11} (hac : a ≠ c) (hAnti : IsAntiAut (P a c))
    (pred : Vec2 → Vec2 → Prop) [DecidableRel pred] :
    (Finset.univ.filter fun p : Vec2 × Vec2 => pred p.1 p.2).card =
      ∑ b ∈ Finset.univ.filter (fun b : Fin 11 => b ≠ a ∧ b ≠ c),
        (Finset.univ.filter fun v : Vec2 => pred ((P a b * P b c * P c a) v) v).card := by
  let S : Finset (Fin 11) := Finset.univ.filter fun b => b ≠ a ∧ b ≠ c
  let F : Finset (Vec2 × Vec2) := Finset.univ.filter fun p => pred p.1 p.2
  have h1 : F.card = ∑ p ∈ F, ∑ b ∈ S, if (P a b * P b c * P c a) p.2 = p.1 then 1 else 0 := by
    have hpt : ∀ p ∈ F, (∑ b ∈ S, if (P a b * P b c * P c a) p.2 = p.1 then 1 else 0) = 1 := by
      intro p _
      rw [← Finset.card_filter]
      have hEq : S.filter (fun b => (P a b * P b c * P c a) p.2 = p.1) =
          Finset.univ.filter (fun b : Fin 11 => b ≠ a ∧ b ≠ c ∧ P a b (P b c (P c a p.2)) = p.1) := by
        ext b
        dsimp only [S]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Equiv.Perm.mul_apply, and_assoc]
      rw [hEq]
      exact hAntiEq a c hac hAnti p.1 p.2
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpF, hpEq⟩ := Finset.mem_filter.mp hp
    have hpred : pred p.1 p.2 := (Finset.mem_filter.mp hpF).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpEq ▸ hpred⟩
  · intro p₁ hp₁ p₂ hp₂ h2
    have e1 := (Finset.mem_filter.mp hp₁).2
    have e2 := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext (by rw [← e1, h2, e2]) h2
  · intro v hv
    have hpred : pred ((P a b * P b c * P c a) v) v := (Finset.mem_filter.mp hv).2
    exact ⟨((P a b * P b c * P c a) v, v),
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpred⟩, rfl⟩, rfl⟩

/-! ### Section 4: Step 4 (`m = 2`) & Step 5 (`m = 1`) Impossibilities and Master Abstract Theorem -/

/-- **Step 4 (`m = 2`, Two Disjoint RED Cliques `C₁ ⊔ C₂` Impossible):**
No `G₁₄₄` `11 × L₂(3)` family can partition `Fin 11` into two nonempty RED (`Aut`) cliques
`C₁ ⊔ C₂` with all cross-edges BLUE (`AntiAut`). -/
theorem no_g144_l23_two_cliques
    (P : Fin 11 → Fin 11 → Equiv.Perm Vec2)
    (hSym : ∀ a b : Fin 11, a ≠ b → P b a = (P a b)⁻¹)
    (hAutEq : ∀ a b : Fin 11, a ≠ b → IsAut (P a b) → ∀ u v : Vec2,
      (Finset.univ.filter fun c : Fin 11 =>
        c ≠ a ∧ c ≠ b ∧ P a c (P c b (P b a v)) = u).card =
        if u = v then 1 else if rook3Z.Adj u v then 0 else 2)
    (hAntiEq : ∀ a b : Fin 11, a ≠ b → IsAntiAut (P a b) → ∀ u v : Vec2,
      (Finset.univ.filter fun c : Fin 11 =>
        c ≠ a ∧ c ≠ b ∧ P a c (P c b (P b a v)) = u).card = 1)
    (C₁ C₂ : Finset (Fin 11))
    (hDisj : Disjoint C₁ C₂) (hCover : C₁ ∪ C₂ = Finset.univ)
    (hC1_ne : C₁.Nonempty) (hC2_ne : C₂.Nonempty)
    (hRed1 : ∀ a ∈ C₁, ∀ b ∈ C₁, a ≠ b → IsAut (P a b))
    (hRed2 : ∀ a ∈ C₂, ∀ b ∈ C₂, a ≠ b → IsAut (P a b))
    (hBlue : ∀ a ∈ C₁, ∀ c ∈ C₂, IsAntiAut (P a c)) :
    False := by
  have hS_split : ∀ (X Y : Finset (Fin 11)), Disjoint X Y → X ∪ Y = Finset.univ →
      ∀ a ∈ X, ∀ c ∈ Y,
      Finset.univ.filter (fun b : Fin 11 => b ≠ a ∧ b ≠ c) = X.erase a ∪ Y.erase c ∧
      Disjoint (X.erase a) (Y.erase c) := by
    intro X Y hd hc a ha c hcY
    have hac : a ≠ c := fun h => Finset.disjoint_left.mp hd ha (h ▸ hcY)
    refine ⟨?_, hd.mono (Finset.erase_subset a X) (Finset.erase_subset c Y)⟩
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨hba, hbc⟩
      have hb : b ∈ X ∪ Y := by rw [hc]; exact Finset.mem_univ b
      rcases Finset.mem_union.mp hb with hbX | hbY
      · exact Or.inl ⟨hba, hbX⟩
      · exact Or.inr ⟨hbc, hbY⟩
    · rintro (⟨hba, hbX⟩ | ⟨hbc, hbY⟩)
      · exact ⟨hba, fun h => Finset.disjoint_left.mp hd hbX (h ▸ hcY)⟩
      · exact ⟨fun h => Finset.disjoint_right.mp hd hbY (h ▸ ha), hbc⟩
  -- Exact edge-sum identity for ANY ordered split `(X, Y)` with `a ∈ X, c ∈ Y`:
  -- `36 = ∑_{b ∈ Y.erase c} (9 - fp(P c a * P a b * P b c))`
  have hedge_sum : ∀ (X Y : Finset (Fin 11)), Disjoint X Y → X ∪ Y = Finset.univ →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → IsAut (P x y)) →
      (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → IsAut (P x y)) →
      (∀ x ∈ X, ∀ y ∈ Y, IsAntiAut (P x y)) →
      ∀ a ∈ X, ∀ c ∈ Y,
      ∑ b ∈ Y.erase c, (9 - fixedPointCard (P c a * P a b * P b c)) = 36 := by
    intro X Y hXY hcov hRX hRY hB a ha c hcY
    have hac : a ≠ c := fun h => Finset.disjoint_left.mp hXY ha (h ▸ hcY)
    have hAnti_ac : IsAntiAut (P a c) := hB a ha c hcY
    have hAnti_ca : IsAntiAut (P c a) := hSym a c hac ▸ isAntiAut_inv hAnti_ac
    have h36 : (Finset.univ.filter fun p : Vec2 × Vec2 => rook3Z.Adj p.1 p.2).card = 36 := by decide
    have hsum := antiEq_sum_pred hAntiEq hac hAnti_ac rook3Z.Adj
    rw [h36] at hsum
    obtain ⟨hS_eq, hS_disj⟩ := hS_split X Y hXY hcov a ha c hcY
    rw [hS_eq, Finset.sum_union hS_disj] at hsum
    -- `b ∈ X.erase a` contributes `0` edges (since `Q_b = (P a c * P c b * P b a)⁻¹ ∈ InElem11`)
    have hX_zero : ∀ b ∈ X.erase a,
        (Finset.univ.filter fun v : Vec2 => rook3Z.Adj ((P a b * P b c * P c a) v) v).card = 0 := by
      intro b hb
      obtain ⟨hba, hbX⟩ := Finset.mem_erase.mp hb
      have hbc : b ≠ c := fun h => Finset.disjoint_left.mp hXY hbX (h ▸ hcY)
      have hAut_ab : IsAut (P a b) := hRX a ha b hbX hba.symm
      have hQ11 : InElem11 (P a c * P c b * P b a) :=
        ⟨isAut_mul_isAut (isAntiAut_mul_isAntiAut hAnti_ac (hSym b c hbc ▸ isAntiAut_inv (hB b hbX c hcY)))
          (hSym a b hba.symm ▸ isAut_inv hAut_ab),
         autEq_mem_inElem11 hAutEq hba.symm hac.symm hbc.symm hAut_ab⟩
      have hQinv_eq : P a b * P b c * P c a = (P a c * P c b * P b a)⁻¹ := by
        rw [mul_inv_rev, mul_inv_rev, ← hSym b a hba, ← hSym c b hbc.symm, ← hSym a c hac,
          ← mul_assoc]
      have hno := (hQinv_eq ▸ inElem11_inv hQ11).2
      exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v _ => hno v)
    -- `b ∈ Y.erase c` contributes `9 - fp(R_b)` edges (since `Q_b = P a c * R_b * P c a`, `R_b ∈ InElem11`)
    have hY_term : ∀ b ∈ Y.erase c,
        (Finset.univ.filter fun v : Vec2 => rook3Z.Adj ((P a b * P b c * P c a) v) v).card =
          9 - fixedPointCard (P c a * P a b * P b c) := by
      intro b hb
      obtain ⟨hbc, hbY⟩ := Finset.mem_erase.mp hb
      have hba : b ≠ a := fun h => Finset.disjoint_right.mp hXY hbY (h ▸ ha)
      have hAut_cb : IsAut (P c b) := hRY c hcY b hbY hbc.symm
      set R : Equiv.Perm Vec2 := P c a * P a b * P b c
      have hR_no : ∀ w : Vec2, ¬ rook3Z.Adj (R w) w :=
        autEq_mem_inElem11 hAutEq hbc.symm hac hba.symm hAut_cb
      have hQ_conj : P a b * P b c * P c a = P a c * R * P c a := by
        dsimp only [R]
        have h1 : P a c * P c a = 1 := by rw [hSym a c hac, mul_inv_cancel]
        calc P a b * P b c * P c a = 1 * (P a b * P b c * P c a) := (one_mul _).symm
          _ = (P a c * P c a) * (P a b * P b c * P c a) := by rw [h1]
          _ = P a c * (P c a * P a b * P b c) * P c a := by simp only [mul_assoc]
      have hbij : (Finset.univ.filter fun v : Vec2 =>
          rook3Z.Adj ((P a b * P b c * P c a) v) v).card =
          (Finset.univ.filter fun w : Vec2 => R w ≠ w).card := by
        refine Finset.card_bij (fun v _ => P c a v) ?_
          (fun _ _ _ _ h => (P c a).injective h) ?_
        · intro v hv
          have hadj : rook3Z.Adj ((P a c * R * P c a) v) v :=
            hQ_conj ▸ (Finset.mem_filter.mp hv).2
          have hne : (P a c * R * P c a) v ≠ v := rook3Z.ne_of_adj hadj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfix => hne ?_⟩
          simp only [Equiv.Perm.mul_apply]
          rw [hfix, hSym a c hac]
          exact (P a c).apply_symm_apply v
        · intro w hw
          have hne : R w ≠ w := (Finset.mem_filter.mp hw).2
          refine ⟨P a c w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hQ_conj]
            simp only [Equiv.Perm.mul_apply]
            have hca_ac : P c a (P a c w) = w := by
              rw [hSym a c hac]; exact (P a c).symm_apply_apply w
            rw [hca_ac]
            exact (hAnti_ac (R w) w).mpr ⟨hne, hR_no w⟩
          · rw [hSym a c hac]; exact (P a c).symm_apply_apply w
      rw [hbij]
      have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Vec2))
        (p := fun w : Vec2 => R w = w)
      have hcard9 : (Finset.univ : Finset Vec2).card = 9 := by decide
      rw [hcard9] at hcomp
      change fixedPointCard R + (Finset.univ.filter fun w : Vec2 => R w ≠ w).card = 9 at hcomp
      omega
    rw [Finset.sum_congr rfl hX_zero, Finset.sum_const_zero, zero_add,
      Finset.sum_congr rfl hY_term] at hsum
    exact hsum.symm
  -- Step 4a: `C₁.card ≥ 5` and `C₂.card ≥ 5`
  have hBlue_rev : ∀ c ∈ C₂, ∀ a ∈ C₁, IsAntiAut (P c a) := fun c hc a ha => by
    have hac : a ≠ c := fun h => Finset.disjoint_left.mp hDisj ha (h ▸ hc)
    rw [hSym a c hac]; exact isAntiAut_inv (hBlue a ha c hc)
  obtain ⟨a0, ha0⟩ := hC1_ne
  obtain ⟨c0, hc0⟩ := hC2_ne
  have hC2_ge5 : 5 ≤ C₂.card := by
    have h36 := hedge_sum C₁ C₂ hDisj hCover hRed1 hRed2 hBlue a0 ha0 c0 hc0
    have hle : ∑ b ∈ C₂.erase c0, (9 - fixedPointCard (P c0 a0 * P a0 b * P b c0)) ≤
        ∑ _b ∈ C₂.erase c0, 9 := Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    rw [h36, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hc0] at hle
    omega
  have hC1_ge5 : 5 ≤ C₁.card := by
    have h36 := hedge_sum C₂ C₁ hDisj.symm (Finset.union_comm C₁ C₂ ▸ hCover)
      hRed2 hRed1 hBlue_rev c0 hc0 a0 ha0
    have hle : ∑ b ∈ C₁.erase a0, (9 - fixedPointCard (P a0 c0 * P c0 b * P b a0)) ≤
        ∑ _b ∈ C₁.erase a0, 9 := Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    rw [h36, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem ha0] at hle
    omega
  have hsum11 : C₁.card + C₂.card = 11 := by
    rw [← Finset.card_union_of_disjoint hDisj, hCover, Finset.card_univ, Fintype.card_fin]
  -- Step 4b: WLOG `|Y| = 5, |X| = 6` ⇒ `3 ∣ C(5, 2) = 10`, contradiction!
  have hcontra5 : ∀ (X Y : Finset (Fin 11)), Disjoint X Y → X ∪ Y = Finset.univ →
      X.card = 6 → Y.card = 5 →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → IsAut (P x y)) →
      (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → IsAut (P x y)) →
      (∀ x ∈ X, ∀ y ∈ Y, IsAntiAut (P x y)) →
      False := by
    intro X Y hXY hcov hX6 hY5 hRX hRY hB
    -- For every `a ∈ X` and distinct `c, b ∈ Y`, `fp(P c a * P a b * P b c) = 0`
    have hfp0 : ∀ a ∈ X, ∀ c ∈ Y, ∀ b ∈ Y, c ≠ b →
        fixedPointCard (P c a * P a b * P b c) = 0 := by
      intro a ha c hcY b hbY hcb
      have h36 := hedge_sum X Y hXY hcov hRX hRY hB a ha c hcY
      have hcard4 : (Y.erase c).card = 4 := by rw [Finset.card_erase_of_mem hcY, hY5]
      have hsum_fp : ∑ b' ∈ Y.erase c, fixedPointCard (P c a * P a b' * P b' c) = 0 := by
        have hadd : ∑ b' ∈ Y.erase c,
            ((9 - fixedPointCard (P c a * P a b' * P b' c)) +
              fixedPointCard (P c a * P a b' * P b' c)) = 36 := by
          have h9 : ∀ b' ∈ Y.erase c,
              (9 - fixedPointCard (P c a * P a b' * P b' c)) +
                fixedPointCard (P c a * P a b' * P b' c) = 9 := fun b' _ => by
            have hle9 : fixedPointCard (P c a * P a b' * P b' c) ≤ 9 := by
              calc fixedPointCard (P c a * P a b' * P b' c)
                  ≤ (Finset.univ : Finset Vec2).card := Finset.card_filter_le _ _
                _ = 9 := by decide
            omega
          rw [Finset.sum_congr rfl h9, Finset.sum_const, smul_eq_mul, hcard4]
        rw [Finset.sum_add_distrib, h36] at hadd
        omega
      exact (Finset.sum_eq_zero_iff.mp hsum_fp) b (Finset.mem_erase.mpr ⟨hcb.symm, hbY⟩)
    -- Extract affine linear parts `L a b` for all `a ≠ b`
    have hAff : ∀ u v : Fin 11, u ≠ v →
        ∃ p : Mat2 × Vec2, p.1.det ≠ 0 ∧ ∀ w : Vec2, P u v w = p.1.apply w + p.2 := by
      intro u v huv
      have hu : u ∈ X ∪ Y := by rw [hcov]; exact Finset.mem_univ _
      have hv : v ∈ X ∪ Y := by rw [hcov]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp hu with huX | huY <;> rcases Finset.mem_union.mp hv with hvX | hvY
      · obtain ⟨p, ⟨hM, hEq⟩, _⟩ := (isAut_iff_affine (P u v)).mp (hRX u huX v hvX huv)
        exact ⟨p, Mat2.isLinAut_det_ne_zero hM, hEq⟩
      · obtain ⟨p, ⟨hM, hEq⟩, _⟩ := (rook3Z_antiAut_affine (P u v)).mp (hB u huX v hvY)
        exact ⟨p, hM.2.2.2.2, hEq⟩
      · have hAnti : IsAntiAut (P u v) := hSym v u huv.symm ▸ isAntiAut_inv (hB v hvX u huY)
        obtain ⟨p, ⟨hM, hEq⟩, _⟩ := (rook3Z_antiAut_affine (P u v)).mp hAnti
        exact ⟨p, hM.2.2.2.2, hEq⟩
      · obtain ⟨p, ⟨hM, hEq⟩, _⟩ := (isAut_iff_affine (P u v)).mp (hRY u huY v hvY huv)
        exact ⟨p, Mat2.isLinAut_det_ne_zero hM, hEq⟩
    let L : Fin 11 → Fin 11 → Mat2 := fun u v =>
      if h : u ≠ v then (hAff u v h).choose.1 else 1
    let tv : Fin 11 → Fin 11 → Vec2 := fun u v =>
      if h : u ≠ v then (hAff u v h).choose.2 else (0, 0)
    have hL_det : ∀ {u v : Fin 11}, u ≠ v → (L u v).det ≠ 0 := fun {u v} huv => by
      have hEq : L u v = (hAff u v huv).choose.1 := dite_eq_left_of_eq_true (eq_true huv)
      rw [hEq]; exact (hAff u v huv).choose_spec.1
    have hP_aff : ∀ {u v : Fin 11}, u ≠ v → ∀ w : Vec2, P u v w = (L u v).apply w + tv u v :=
      fun {u v} huv w => by
        have h1 : L u v = (hAff u v huv).choose.1 := dite_eq_left_of_eq_true (eq_true huv)
        have h2 : tv u v = (hAff u v huv).choose.2 := dite_eq_left_of_eq_true (eq_true huv)
        rw [h1, h2]; exact (hAff u v huv).choose_spec.2 w
    have hL_inv : ∀ {u v : Fin 11}, u ≠ v → L v u = (L u v).inv := fun {u v} huv => by
      have h1 : ∀ w : Vec2, (L v u * L u v).apply w + ((L v u).apply (tv u v) + tv v u) =
          (1 : Mat2).apply w + (0, 0) := fun w => by
        have hc : P v u (P u v w) = w := by rw [hSym u v huv]; exact (P u v).symm_apply_apply w
        rw [Mat2.apply_mul, ← add_assoc, ← Mat2.apply_add, ← hP_aff huv w, ← hP_aff huv.symm,
          hc, Mat2.apply_one]
        exact Prod.ext (add_zero w.1).symm (add_zero w.2).symm
      have heq := ((affinePerm_eq_iff' _ _).mp h1).1
      calc L v u = L v u * 1 := (Mat2.mul_one _).symm
        _ = L v u * (L u v * (L u v).inv) := by rw [Mat2.mul_inv_of_det_ne_zero (hL_det huv)]
        _ = (L v u * L u v) * (L u v).inv := (Mat2.mul_assoc _ _ _).symm
        _ = (L u v).inv := by rw [heq, Mat2.one_mul]
    have hL_aut_Y : ∀ {u v : Fin 11}, u ∈ Y → v ∈ Y → u ≠ v → (L u v).IsLinAut := by
      intro u v hu hv huv
      obtain ⟨⟨M, s⟩, ⟨hM, hEq⟩, _⟩ := (isAut_iff_affine (P u v)).mp (hRY u hu v hv huv)
      have hall : ∀ w : Vec2, (L u v).apply w + tv u v = M.apply w + s := fun w => by
        rw [← hP_aff huv w, hEq w]
      rw [((affinePerm_eq_iff' _ _).mp hall).1]
      exact hM
    have hL_anti_XY : ∀ {a : Fin 11} {c : Fin 11}, a ∈ X → c ∈ Y → (L a c).IsLinAnti := by
      intro a c ha hc
      have hac : a ≠ c := fun h => Finset.disjoint_left.mp hXY ha (h ▸ hc)
      obtain ⟨⟨M, s⟩, ⟨hM, hEq⟩, _⟩ := (rook3Z_antiAut_affine (P a c)).mp (hB a ha c hc)
      have hall : ∀ w : Vec2, (L a c).apply w + tv a c = M.apply w + s := fun w => by
        rw [← hP_aff hac w, hEq w]
      rw [((affinePerm_eq_iff' _ _).mp hall).1]
      exact hM
    -- Pick a fixed `a* ∈ X` (`|X| = 6 > 0`): `fp(P c a* * P a* b * P b c) = 0` forces `L c b = L c a* * L a* b`!
    obtain ⟨aStar, haStar⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    have hL_factor : ∀ c ∈ Y, ∀ b ∈ Y, c ≠ b → L c b = L c aStar * L aStar b := by
      intro c hcY b hbY hcb
      have hca : c ≠ aStar := fun h => Finset.disjoint_right.mp hXY hcY (h ▸ haStar)
      have hab : aStar ≠ b := fun h => Finset.disjoint_left.mp hXY haStar (h ▸ hbY)
      have hR_aff : ∀ w : Vec2, (P c aStar * P aStar b * P b c) w =
          (L c aStar * L aStar b * L b c).apply w +
            ((L c aStar).apply ((L aStar b).apply (tv b c) + tv aStar b) + tv c aStar) := fun w => by
        simp only [Equiv.Perm.mul_apply]
        rw [hP_aff hcb.symm w, hP_aff hab, hP_aff hca]
        simp only [Mat2.apply_add, Mat2.apply_mul, add_assoc]
      have hR_lin : (L c aStar * L aStar b * L b c).IsLinAut :=
        isLinAut_mul_linAut
          (Mat2.isLinAnti_mul_linAnti (hL_inv hca.symm ▸ Mat2.isLinAnti_inv (hL_anti_XY haStar hcY))
            (hL_anti_XY haStar hbY))
          (hL_aut_Y hbY hcY hcb.symm)
      have hR11 : InElem11 (P c aStar * P aStar b * P b c) :=
        ⟨isAut_mul_isAut
            (isAntiAut_mul_isAntiAut (hSym aStar c hca.symm ▸ isAntiAut_inv (hB aStar haStar c hcY))
              (hB aStar haStar b hbY))
            (hRY b hbY c hcY hcb.symm),
         autEq_mem_inElem11 hAutEq hcb hca.symm hab (hRY c hcY b hbY hcb)⟩
      have hprof := inElem11_affine_profile hR11 hR_lin hR_aff
      have hfp := hfp0 aStar haStar c hcY b hbY hcb
      have hM1 : L c aStar * L aStar b * L b c = 1 := by
        by_contra hne
        have h3 := hprof.2.2 hne
        omega
      calc L c b = 1 * L c b := (Mat2.one_mul _).symm
        _ = (L c aStar * L aStar b * L b c) * L c b := by rw [hM1]
        _ = (L c aStar * L aStar b) * (L b c * L c b) := Mat2.mul_assoc _ _ _
        _ = L c aStar * L aStar b := by
            rw [hL_inv hcb, Mat2.inv_mul_of_det_ne_zero (hL_det hcb), Mat2.mul_one]
    -- Every triple `(x, y, z)` in `Y` has `L x y * L y z * L z x = 1`!
    have hL_tri1 : ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, x ≠ y → y ≠ z → x ≠ z →
        L x y * L y z * L z x = 1 := by
      intro x hx y hy z hz hxy hyz hxz
      have hxa : aStar ≠ x := fun h => Finset.disjoint_left.mp hXY haStar (h ▸ hx)
      have hya : aStar ≠ y := fun h => Finset.disjoint_left.mp hXY haStar (h ▸ hy)
      have hza : aStar ≠ z := fun h => Finset.disjoint_left.mp hXY haStar (h ▸ hz)
      rw [hL_factor x hx y hy hxy, hL_factor y hy z hz hyz, hL_factor z hz x hx hxz.symm]
      have h1 : L aStar y * L y aStar = 1 := by
        rw [hL_inv hya, Mat2.mul_inv_of_det_ne_zero (hL_det hya)]
      have h2 : L aStar z * L z aStar = 1 := by
        rw [hL_inv hza, Mat2.mul_inv_of_det_ne_zero (hL_det hza)]
      have h3 : L x aStar * L aStar x = 1 := by
        rw [hL_inv hxa, Mat2.inv_mul_of_det_ne_zero (hL_det hxa)]
      calc (L x aStar * L aStar y) * (L y aStar * L aStar z) * (L z aStar * L aStar x)
          = L x aStar * ((L aStar y * L y aStar) * ((L aStar z * L z aStar) * L aStar x)) := by
              simp only [Mat2.mul_assoc]
        _ = L x aStar * L aStar x := by rw [h1, h2, Mat2.one_mul, Mat2.one_mul]
        _ = 1 := h3
    -- Now for every distinct `x, z ∈ Y`, trace = 9 forces a UNIQUE `y ∈ Y` with `P x y * P y z * P z x = 1`!
    have hUniqY : ∀ x ∈ Y, ∀ z ∈ Y, x ≠ z →
        ∃! y : Fin 11, y ∈ Y ∧ y ≠ x ∧ y ≠ z ∧ P x y * P y z * P z x = 1 := by
      intro x hx z hz hxz
      have htr := autEq_trace_eq_nine hAutEq hxz (hRY x hx z hz hxz)
      have hsplit : Finset.univ.filter (fun w : Fin 11 => w ≠ x ∧ w ≠ z) =
          X ∪ ((Y.erase x).erase z) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro ⟨hwx, hwz⟩
          have hw : w ∈ X ∪ Y := by rw [hcov]; exact Finset.mem_univ w
          rcases Finset.mem_union.mp hw with hwX | hwY
          · exact Or.inl hwX
          · exact Or.inr ⟨hwz, hwx, hwY⟩
        · rintro (hwX | ⟨hwz, hwx, _⟩)
          · exact ⟨fun h => Finset.disjoint_left.mp hXY hwX (h ▸ hx),
                   fun h => Finset.disjoint_left.mp hXY hwX (h ▸ hz)⟩
          · exact ⟨hwx, hwz⟩
      have hdisj_XY' : Disjoint X ((Y.erase x).erase z) :=
        hXY.mono_right ((Finset.erase_subset z _).trans (Finset.erase_subset x Y))
      rw [hsplit, Finset.sum_union hdisj_XY'] at htr
      have hX_sum0 : ∑ a ∈ X, fixedPointCard (P x a * P a z * P z x) = 0 :=
        Finset.sum_eq_zero fun a ha => hfp0 a ha x hx z hz hxz
      rw [hX_sum0, zero_add] at htr
      -- For every `y ∈ (Y.erase x).erase z`, `fp(P x y * P y z * P z x) ∈ {0, 9}` and `= 9 ↔ P x y * P y z * P z x = 1`
      have hY_09 : ∀ y ∈ (Y.erase x).erase z,
          (fixedPointCard (P x y * P y z * P z x) = 9 ∧ P x y * P y z * P z x = 1) ∨
          fixedPointCard (P x y * P y z * P z x) = 0 := by
        intro y hy
        obtain ⟨hyz, hyx, hyY⟩ := by simpa [Finset.mem_erase] using hy
        have hQ_aff : ∀ w : Vec2, (P x y * P y z * P z x) w =
            (1 : Mat2).apply w +
              ((L x y).apply ((L y z).apply (tv z x) + tv y z) + tv x y) := fun w => by
          simp only [Equiv.Perm.mul_apply]
          rw [hP_aff hxz.symm w, hP_aff hyz, hP_aff (Ne.symm hyx),
            ← hL_tri1 x hx y hyY z hz (Ne.symm hyx) hyz hxz]
          simp only [Mat2.apply_add, Mat2.apply_mul, add_assoc]
        have hQ11 : InElem11 (P x y * P y z * P z x) :=
          ⟨isAut_mul_isAut (isAut_mul_isAut (hRY x hx y hyY (Ne.symm hyx)) (hRY y hyY z hz hyz))
              (hRY z hz x hx hxz.symm),
           autEq_mem_inElem11 hAutEq hxz hyx hyz (hRY x hx z hz hxz)⟩
        exact (inElem11_affine_profile hQ11 (by decide) hQ_aff).2.1 rfl
      let Hits := ((Y.erase x).erase z).filter fun y => P x y * P y z * P z x = 1
      have hHits_sum : ∑ y ∈ (Y.erase x).erase z, fixedPointCard (P x y * P y z * P z x) =
          9 * Hits.card := by
        have hpt : ∀ y ∈ (Y.erase x).erase z,
            fixedPointCard (P x y * P y z * P z x) =
              if P x y * P y z * P z x = 1 then 9 else 0 := fun y hy => by
          rcases hY_09 y hy with ⟨h9, h1⟩ | h0
          · rw [h9]; simp [h1]
          · by_cases h1 : P x y * P y z * P z x = 1
            · exfalso
              have hfp9 : fixedPointCard (1 : Equiv.Perm Vec2) = 9 := by
                simp only [fixedPointCard, Equiv.Perm.one_apply, Finset.filter_true, Finset.card_univ]
                decide
              rw [h1, hfp9] at h0; omega
            · simp [h1, h0]
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hHits_sum] at htr
      have hHits1 : Hits.card = 1 := by omega
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hHits1
      have hy_mem : y ∈ Hits := by rw [hy_eq]; simp
      obtain ⟨hy_er, hy_hol⟩ := Finset.mem_filter.mp hy_mem
      obtain ⟨hyz, hyx, hyY⟩ := by simpa [Finset.mem_erase] using hy_er
      refine ⟨y, ⟨hyY, hyx, hyz, hy_hol⟩, ?_⟩
      rintro y' ⟨hy'Y, hy'x, hy'z, hy'hol⟩
      have hy'_mem : y' ∈ Hits := Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hy'z, Finset.mem_erase.mpr ⟨hy'x, hy'Y⟩⟩, hy'hol⟩
      rw [hy_eq, Finset.mem_singleton] at hy'_mem
      exact hy'_mem
    obtain ⟨m, hm⟩ := zeroHol_sts_divisibility hSym Y hUniqY
    rw [hY5] at hm
    change 3 * m = 10 at hm
    omega
  -- Apply `hcontra5` to `(C₁, C₂)` if `|C₂| = 5`, else `(C₂, C₁)` (`|C₁| = 5`)
  by_cases h5 : C₂.card = 5
  · exact hcontra5 C₁ C₂ hDisj hCover (by omega) h5 hRed1 hRed2 hBlue
  · exact hcontra5 C₂ C₁ hDisj.symm (Finset.union_comm C₁ C₂ ▸ hCover) (by omega) (by omega)
      hRed2 hRed1 hBlue_rev

/-- **Step 5 (`m = 1`, Pure-`Aut` on `Fin 11` Impossible):**
No pure-`Aut` `11 × L₂(3)` family satisfying `S_{ab} = I + 2 \overline{A₀}` can exist. -/
theorem no_g144_l23_pure_aut
    (P : Fin 11 → Fin 11 → Equiv.Perm Vec2)
    (hSym : ∀ a b : Fin 11, a ≠ b → P b a = (P a b)⁻¹)
    (hAut : ∀ a b : Fin 11, a ≠ b → IsAut (P a b))
    (hAutEq : ∀ a b : Fin 11, a ≠ b → IsAut (P a b) → ∀ u v : Vec2,
      (Finset.univ.filter fun c : Fin 11 =>
        c ≠ a ∧ c ≠ b ∧ P a c (P c b (P b a v)) = u).card =
        if u = v then 1 else if rook3Z.Adj u v then 0 else 2) :
    False := by
  have hAff : ∀ a b : Fin 11, a ≠ b →
      ∃ p : Mat2 × Vec2, p.1.IsLinAut ∧ ∀ v : Vec2, P a b v = p.1.apply v + p.2 := fun a b hab =>
    ((isAut_iff_affine (P a b)).mp (hAut a b hab)).exists
  let L : Fin 11 → Fin 11 → Mat2 := fun a b =>
    if h : a ≠ b then (hAff a b h).choose.1 else 1
  let tv : Fin 11 → Fin 11 → Vec2 := fun a b =>
    if h : a ≠ b then (hAff a b h).choose.2 else (0, 0)
  have hL_aut : ∀ {a b : Fin 11}, a ≠ b → (L a b).IsLinAut := fun {a b} hab => by
    have h1 : L a b = (hAff a b hab).choose.1 := dite_eq_left_of_eq_true (eq_true hab)
    rw [h1]; exact (hAff a b hab).choose_spec.1
  have hP_aff : ∀ {a b : Fin 11}, a ≠ b → ∀ v : Vec2, P a b v = (L a b).apply v + tv a b :=
    fun {a b} hab v => by
      have h1 : L a b = (hAff a b hab).choose.1 := dite_eq_left_of_eq_true (eq_true hab)
      have h2 : tv a b = (hAff a b hab).choose.2 := dite_eq_left_of_eq_true (eq_true hab)
      rw [h1, h2]; exact (hAff a b hab).choose_spec.2 v
  have hL_inv : ∀ {a b : Fin 11}, a ≠ b → L b a = (L a b).inv := fun {a b} hab => by
    have h1 : ∀ w : Vec2, (L b a * L a b).apply w + ((L b a).apply (tv a b) + tv b a) =
        (1 : Mat2).apply w + (0, 0) := fun w => by
      have hc : P b a (P a b w) = w := by rw [hSym a b hab]; exact (P a b).symm_apply_apply w
      rw [Mat2.apply_mul, ← add_assoc, ← Mat2.apply_add, ← hP_aff hab w, ← hP_aff hab.symm,
        hc, Mat2.apply_one]
      exact Prod.ext (add_zero w.1).symm (add_zero w.2).symm
    have heq := ((affinePerm_eq_iff' _ _).mp h1).1
    have hdet := Mat2.isLinAut_det_ne_zero (hL_aut hab)
    calc L b a = L b a * 1 := (Mat2.mul_one _).symm
      _ = L b a * (L a b * (L a b).inv) := by rw [Mat2.mul_inv_of_det_ne_zero hdet]
      _ = (L b a * L a b) * (L a b).inv := (Mat2.mul_assoc _ _ _).symm
      _ = (L a b).inv := by rw [heq, Mat2.one_mul]
  -- Gauge-fix `g 0 = 1`, `g a = L 0 a` (`a ≠ 0`) so `L' 0 a = 1` and `L' a 0 = 1`!
  let g : Fin 11 → Mat2 := fun a => if a = 0 then 1 else L 0 a
  have hg_aut : ∀ a : Fin 11, (g a).IsLinAut := fun a => by
    by_cases ha : a = 0
    · have : g a = 1 := by dsimp only [g]; simp only [ha, ↓reduceIte]
      rw [this]; decide
    · have : g a = L 0 a := by dsimp only [g]; simp only [ha, ↓reduceIte]
      rw [this]; exact hL_aut (Ne.symm ha)
  let φ : Fin 11 → Equiv.Perm Vec2 := fun a =>
    affinePerm (g a) (Mat2.isLinAut_det_ne_zero (hg_aut a)) (0, 0)
  have hφ_aut : ∀ a : Fin 11, IsAut (φ a) := fun a u v => by
    have happly : ∀ w : Vec2, φ a w = (g a).apply w := fun w => by
      change (g a).apply w + (0, 0) = (g a).apply w
      exact Prod.ext (add_zero _) (add_zero _)
    rw [happly u, happly v]
    exact Mat2.isLinAut_preserves_rook3Z (hg_aut a) u v
  let P' : Fin 11 → Fin 11 → Equiv.Perm Vec2 := fun a b => φ a * P a b * (φ b)⁻¹
  let L' : Fin 11 → Fin 11 → Mat2 := fun a b => g a * L a b * (g b).inv
  let tv' : Fin 11 → Fin 11 → Vec2 := fun a b => (g a).apply (tv a b)
  have hP'_aut : ∀ a b : Fin 11, a ≠ b → IsAut (P' a b) := fun a b hab =>
    isAut_mul_isAut (isAut_mul_isAut (hφ_aut a) (hAut a b hab)) (isAut_inv (hφ_aut b))
  have hP'_sym : ∀ a b : Fin 11, a ≠ b → P' b a = (P' a b)⁻¹ := fun a b hab => by
    dsimp only [P']
    rw [mul_inv_rev, mul_inv_rev, inv_inv, ← hSym a b hab, ← mul_assoc]
  have hL'_aut : ∀ {a b : Fin 11}, a ≠ b → (L' a b).IsLinAut := fun {a b} hab =>
    isLinAut_mul_linAut (isLinAut_mul_linAut (hg_aut a) (hL_aut hab)) (Mat2.isLinAut_inv (hg_aut b))
  have hP'_aff : ∀ {a b : Fin 11}, a ≠ b → ∀ v : Vec2, P' a b v = (L' a b).apply v + tv' a b := by
    intro a b hab v
    have hφa : ∀ w : Vec2, φ a w = (g a).apply w := fun w =>
      Prod.ext (add_zero _) (add_zero _)
    have hφbi : ∀ w : Vec2, (φ b)⁻¹ w = (g b).inv.apply w := fun w => by
      change (g b).inv.apply (w - (0, 0)) = (g b).inv.apply w
      have hw0 : w - (0, 0) = w := Prod.ext (sub_zero _) (sub_zero _)
      rw [hw0]
    dsimp only [P', L', tv']
    simp only [Equiv.Perm.mul_apply]
    rw [hφbi, hP_aff hab, hφa, Mat2.apply_add, Mat2.apply_mul, Mat2.apply_mul]
  have hL'_inv : ∀ {a b : Fin 11}, a ≠ b → L' b a = (L' a b).inv := fun {a b} hab => by
    have hmul : L' b a * L' a b = 1 := by
      dsimp only [L']
      have hLab : L b a * L a b = 1 := by
        rw [hL_inv hab, Mat2.inv_mul_of_det_ne_zero (Mat2.isLinAut_det_ne_zero (hL_aut hab))]
      calc (g b * L b a * (g a).inv) * (g a * L a b * (g b).inv)
          = g b * (L b a * ((g a).inv * g a) * L a b) * (g b).inv := by simp only [Mat2.mul_assoc]
        _ = g b * (L b a * L a b) * (g b).inv := by
            rw [Mat2.inv_mul_of_det_ne_zero (Mat2.isLinAut_det_ne_zero (hg_aut a)), Mat2.mul_one]
        _ = g b * (g b).inv := by rw [hLab, Mat2.mul_one]
        _ = 1 := Mat2.mul_inv_of_det_ne_zero (Mat2.isLinAut_det_ne_zero (hg_aut b))
    calc L' b a = L' b a * 1 := (Mat2.mul_one _).symm
      _ = L' b a * (L' a b * (L' a b).inv) := by
          rw [Mat2.mul_inv_of_det_ne_zero (Mat2.isLinAut_det_ne_zero (hL'_aut hab))]
      _ = (L' b a * L' a b) * (L' a b).inv := (Mat2.mul_assoc _ _ _).symm
      _ = (L' a b).inv := by rw [hmul, Mat2.one_mul]
  have hL'_0 : ∀ {a : Fin 11}, a ≠ 0 → L' 0 a = 1 ∧ L' a 0 = 1 := fun {a} ha => by
    have hg0 : g 0 = 1 := by dsimp only [g]; simp
    have hga : g a = L 0 a := by dsimp only [g]; simp only [ha, ↓reduceIte]
    have h1 : L' 0 a = 1 := by
      dsimp only [L']
      rw [hg0, hga, Mat2.one_mul,
        Mat2.mul_inv_of_det_ne_zero (Mat2.isLinAut_det_ne_zero (hL_aut (Ne.symm ha)))]
    have h2 : L' a 0 = 1 := by
      rw [hL'_inv (Ne.symm ha), h1]; decide
    exact ⟨h1, h2⟩
  -- `hAutEq'` transfers to `P'` because `φ a` is an automorphism of `rook3Z`!
  have hAutEq' : ∀ a b : Fin 11, a ≠ b → IsAut (P' a b) → ∀ u v : Vec2,
      (Finset.univ.filter fun c : Fin 11 =>
        c ≠ a ∧ c ≠ b ∧ P' a c (P' c b (P' b a v)) = u).card =
        if u = v then 1 else if rook3Z.Adj u v then 0 else 2 := by
    intro a b hab _ u v
    have hconj : ∀ c : Fin 11, P' a c (P' c b (P' b a v)) = u ↔
        P a c (P c b (P b a ((φ a)⁻¹ v))) = (φ a)⁻¹ u := fun c => by
      have hcomp : P' a c * P' c b * P' b a = φ a * (P a c * P c b * P b a) * (φ a)⁻¹ := by
        dsimp only [P']; group
      have hev : P' a c (P' c b (P' b a v)) = φ a (P a c (P c b (P b a ((φ a)⁻¹ v)))) := by
        simpa [Equiv.Perm.mul_apply] using congrArg (fun f : Equiv.Perm Vec2 => f v) hcomp
      rw [hev]
      exact ⟨fun h => by rw [← h]; exact ((φ a).symm_apply_apply _).symm,
             fun h => by rw [h]; exact (φ a).apply_symm_apply _⟩
    have hfilt : (Finset.univ.filter fun c : Fin 11 =>
        c ≠ a ∧ c ≠ b ∧ P' a c (P' c b (P' b a v)) = u) =
        (Finset.univ.filter fun c : Fin 11 =>
        c ≠ a ∧ c ≠ b ∧ P a c (P c b (P b a ((φ a)⁻¹ v))) = (φ a)⁻¹ u) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hconj c]
    rw [hfilt, hAutEq a b hab (hAut a b hab) ((φ a)⁻¹ u) ((φ a)⁻¹ v)]
    have heq_iff : (φ a)⁻¹ u = (φ a)⁻¹ v ↔ u = v := (φ a)⁻¹.injective.eq_iff
    have hadj_iff : rook3Z.Adj ((φ a)⁻¹ u) ((φ a)⁻¹ v) ↔ rook3Z.Adj u v := isAut_inv (hφ_aut a) u v
    simp only [heq_iff, hadj_iff]
  -- Helper: affine expansion of triple product `P' a c * P' c b * P' b a`
  have hTri_aff : ∀ {a b c : Fin 11}, a ≠ b → c ≠ a → c ≠ b →
      ∃ s : Vec2, ∀ v : Vec2, (P' a c * P' c b * P' b a) v =
        (L' a c * L' c b * L' b a).apply v + s := by
    intro a b c hab hca hcb
    refine ⟨(L' a c).apply ((L' c b).apply (tv' b a) + tv' c b) + tv' a c, fun v => ?_⟩
    simp only [Equiv.Perm.mul_apply]
    rw [hP'_aff hab.symm v, hP'_aff hcb, hP'_aff hca.symm]
    simp only [Mat2.apply_add, Mat2.apply_mul, add_assoc]
  -- Step 5a: For every `a ≠ 0`, every `c ∈ Fin 11 \ {0, a}` has `L' c a ∈ {1, swap1, swap2}` (hence symmetric)
  -- AND at most `3` indices `c ∈ Fin 11 \ {0, a}` have `L' c a ≠ 1`!
  have hL'_sym : ∀ {a b : Fin 11}, a ≠ b → L' b a = L' a b := by
    intro a b hab
    by_cases ha0 : a = 0
    · subst ha0; rw [(hL'_0 hab.symm).1, (hL'_0 hab.symm).2]
    by_cases hb0 : b = 0
    · subst hb0; rw [(hL'_0 ha0).1, (hL'_0 ha0).2]
    obtain ⟨s, hs⟩ := hTri_aff (Ne.symm hb0) ha0 hab
    rw [(hL'_0 ha0).1, (hL'_0 hb0).2, Mat2.one_mul, Mat2.mul_one] at hs
    have hQ11 : InElem11 (P' 0 a * P' a b * P' b 0) :=
      ⟨isAut_mul_isAut (isAut_mul_isAut (hP'_aut 0 a (Ne.symm ha0)) (hP'_aut a b hab))
          (hP'_aut b 0 hb0),
       autEq_mem_inElem11 hAutEq' (Ne.symm hb0) ha0 hab (hP'_aut 0 b (Ne.symm hb0))⟩
    have hmem := (inElem11_affine_profile hQ11 (hL'_aut hab) hs).1
    rw [hL'_inv hab]
    rcases hmem with h | h | h <;> rw [h] <;> decide
  have hdeg_le3 : ∀ a : Fin 11, a ≠ 0 →
      (Finset.univ.filter fun c : Fin 11 => c ≠ 0 ∧ c ≠ a ∧ L' c a ≠ 1).card ≤ 3 := by
    intro a ha0
    have htr := autEq_trace_eq_nine hAutEq' (Ne.symm ha0) (hP'_aut 0 a (Ne.symm ha0))
    let S := Finset.univ.filter fun c : Fin 11 => c ≠ 0 ∧ c ≠ a
    let Bad := Finset.univ.filter fun c : Fin 11 => c ≠ 0 ∧ c ≠ a ∧ L' c a ≠ 1
    have hsub : Bad ⊆ S := fun c hc => by
      simp only [Bad, S, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact ⟨hc.1, hc.2.1⟩
    have hbad3 : ∀ c ∈ Bad, fixedPointCard (P' 0 c * P' c a * P' a 0) = 3 := by
      intro c hc
      obtain ⟨hc0, hca, hne1⟩ := by simpa [Bad] using hc
      obtain ⟨s, hs⟩ := hTri_aff (Ne.symm ha0) hc0 hca
      rw [(hL'_0 hc0).1, (hL'_0 ha0).2, Mat2.one_mul, Mat2.mul_one] at hs
      have hQ11 : InElem11 (P' 0 c * P' c a * P' a 0) :=
        ⟨isAut_mul_isAut (isAut_mul_isAut (hP'_aut 0 c (Ne.symm hc0)) (hP'_aut c a hca))
            (hP'_aut a 0 ha0),
         autEq_mem_inElem11 hAutEq' (Ne.symm ha0) hc0 hca (hP'_aut 0 a (Ne.symm ha0))⟩
      exact (inElem11_affine_profile hQ11 (hL'_aut hca) hs).2.2 hne1
    have hle : ∑ c ∈ Bad, fixedPointCard (P' 0 c * P' c a * P' a 0) ≤
        ∑ c ∈ S, fixedPointCard (P' 0 c * P' c a * P' a 0) :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_congr rfl hbad3, Finset.sum_const, smul_eq_mul, htr] at hle
    change Bad.card ≤ 3
    omega
  -- Step 5b: Every edge `{a, b}` MUST have `L' a b = 1` (otherwise `tr(S'_{ab}) ≥ 5 * 3 = 15 > 9`!)
  have hL'_all_one : ∀ a b : Fin 11, a ≠ b → L' a b = 1 := by
    intro a b hab
    by_contra hne1
    have ha0 : a ≠ 0 := fun h => hne1 (by subst h; exact (hL'_0 hab.symm).1)
    have hb0 : b ≠ 0 := fun h => hne1 (by subst h; exact (hL'_0 ha0).2)
    let W := Finset.univ.filter fun c : Fin 11 => c ≠ 0 ∧ c ≠ a ∧ c ≠ b
    have hW8 : W.card = 8 := by
      have hEq : W = ((Finset.univ.erase (0 : Fin 11)).erase a).erase b := by
        ext c; simp [W, and_comm, and_left_comm, and_assoc]
      rw [hEq, Finset.card_erase_of_mem (by simp [hb0, hab.symm]),
        Finset.card_erase_of_mem (by simp [ha0]), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    let BadA := W.filter fun c => L' c a ≠ 1
    let BadB := W.filter fun c => L' c b ≠ 1
    have hBadA_le2 : BadA.card ≤ 2 := by
      have hsub : insert b BadA ⊆
          Finset.univ.filter fun c : Fin 11 => c ≠ 0 ∧ c ≠ a ∧ L' c a ≠ 1 := by
        intro c hc
        simp only [Finset.mem_insert, BadA, W, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        rcases hc with rfl | ⟨⟨hc0, hca, _⟩, hne⟩
        · exact ⟨hb0, hab.symm, hL'_sym hab ▸ hne1⟩
        · exact ⟨hc0, hca, hne⟩
      have hb_not : b ∉ BadA := by simp [BadA, W]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hb_not] at hle
      have h3 := hdeg_le3 a ha0
      omega
    have hBadB_le2 : BadB.card ≤ 2 := by
      have hsub : insert a BadB ⊆
          Finset.univ.filter fun c : Fin 11 => c ≠ 0 ∧ c ≠ b ∧ L' c b ≠ 1 := by
        intro c hc
        simp only [Finset.mem_insert, BadB, W, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        rcases hc with rfl | ⟨⟨hc0, _, hcb⟩, hne⟩
        · exact ⟨ha0, hab, hne1⟩
        · exact ⟨hc0, hcb, hne⟩
      have ha_not : a ∉ BadB := by simp [BadB, W]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem ha_not] at hle
      have h3 := hdeg_le3 b hb0
      omega
    let Good := W \ (BadA ∪ BadB)
    have hGood_ge4 : 4 ≤ Good.card := by
      have h1 : (BadA ∪ BadB).card ≤ BadA.card + BadB.card := Finset.card_union_le _ _
      have h2 : BadA ∪ BadB ⊆ W := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have h3 := Finset.card_sdiff_add_card_eq_card h2
      rw [hW8] at h3
      change Good.card + (BadA ∪ BadB).card = 8 at h3
      omega
    let Hit := insert (0 : Fin 11) Good
    have h0_not : (0 : Fin 11) ∉ Good := by simp [Good, W]
    have hHit_ge5 : 5 ≤ Hit.card := by rw [Finset.card_insert_of_notMem h0_not]; omega
    have hHit_sub : Hit ⊆ Finset.univ.filter (fun c : Fin 11 => c ≠ a ∧ c ≠ b) := by
      intro c hc
      simp only [Hit, Good, W, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and] at hc ⊢
      rcases hc with rfl | ⟨⟨_, hca, hcb⟩, _⟩
      · exact ⟨ha0.symm, hb0.symm⟩
      · exact ⟨hca, hcb⟩
    have hHit3 : ∀ c ∈ Hit, fixedPointCard (P' a c * P' c b * P' b a) = 3 := by
      intro c hc
      have hca : c ≠ a := (Finset.mem_filter.mp (hHit_sub hc)).2.1
      have hcb : c ≠ b := (Finset.mem_filter.mp (hHit_sub hc)).2.2
      have hLac1 : L' a c = 1 := by
        simp only [Hit, Good, BadA, BadB, W, Finset.mem_insert, Finset.mem_sdiff,
          Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and,
          not_not] at hc
        rcases hc with rfl | ⟨hW, hA, _⟩
        · exact (hL'_0 ha0).2
        · rw [← hL'_sym hca.symm]; exact hA hW
      have hLcb1 : L' c b = 1 := by
        simp only [Hit, Good, BadA, BadB, W, Finset.mem_insert, Finset.mem_sdiff,
          Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and,
          not_not] at hc
        rcases hc with rfl | ⟨hW, _, hB⟩
        · exact (hL'_0 hb0).1
        · exact hB hW
      obtain ⟨s, hs⟩ := hTri_aff hab hca hcb
      rw [hLac1, hLcb1, Mat2.one_mul, Mat2.one_mul] at hs
      have hQ11 : InElem11 (P' a c * P' c b * P' b a) :=
        ⟨isAut_mul_isAut (isAut_mul_isAut (hP'_aut a c hca.symm) (hP'_aut c b hcb))
            (hP'_aut b a hab.symm),
         autEq_mem_inElem11 hAutEq' hab hca hcb (hP'_aut a b hab)⟩
      exact (inElem11_affine_profile hQ11 (hL'_aut hab.symm) hs).2.2 (hL'_sym hab ▸ hne1)
    have htr := autEq_trace_eq_nine hAutEq' hab (hP'_aut a b hab)
    have hle := Finset.sum_le_sum_of_subset hHit_sub (f := fun c => fixedPointCard (P' a c * P' c b * P' b a))
    rw [Finset.sum_congr rfl hHit3, Finset.sum_const, smul_eq_mul, htr] at hle
    omega
  -- Step 5c: Pure `ℤ₃²` translations ⇒ unique zero-holonomy triangle per pair ⇒ `3 ∣ C(11, 2) = 55`, contradiction!
  have hUniq : ∀ x ∈ (Finset.univ : Finset (Fin 11)), ∀ z ∈ (Finset.univ : Finset (Fin 11)),
      x ≠ z → ∃! y : Fin 11, y ∈ (Finset.univ : Finset (Fin 11)) ∧
        y ≠ x ∧ y ≠ z ∧ P' x y * P' y z * P' z x = 1 := by
    intro x _ z _ hxz
    have htr := autEq_trace_eq_nine hAutEq' hxz (hP'_aut x z hxz)
    let S := Finset.univ.filter fun y : Fin 11 => y ≠ x ∧ y ≠ z
    have hS_09 : ∀ y ∈ S,
        (fixedPointCard (P' x y * P' y z * P' z x) = 9 ∧ P' x y * P' y z * P' z x = 1) ∨
        fixedPointCard (P' x y * P' y z * P' z x) = 0 := by
      intro y hy
      obtain ⟨hyx, hyz⟩ := (Finset.mem_filter.mp hy).2
      obtain ⟨s, hs⟩ := hTri_aff hxz hyx hyz
      rw [hL'_all_one x y hyx.symm, hL'_all_one y z hyz, hL'_all_one z x hxz.symm,
        Mat2.one_mul, Mat2.one_mul] at hs
      have hQ11 : InElem11 (P' x y * P' y z * P' z x) :=
        ⟨isAut_mul_isAut (isAut_mul_isAut (hP'_aut x y hyx.symm) (hP'_aut y z hyz))
            (hP'_aut z x hxz.symm),
         autEq_mem_inElem11 hAutEq' hxz hyx hyz (hP'_aut x z hxz)⟩
      exact (inElem11_affine_profile hQ11 (by decide) hs).2.1 rfl
    let Hits := S.filter fun y => P' x y * P' y z * P' z x = 1
    have hHits_sum : ∑ y ∈ S, fixedPointCard (P' x y * P' y z * P' z x) = 9 * Hits.card := by
      have hpt : ∀ y ∈ S,
          fixedPointCard (P' x y * P' y z * P' z x) =
            if P' x y * P' y z * P' z x = 1 then 9 else 0 := fun y hy => by
        rcases hS_09 y hy with ⟨h9, h1⟩ | h0
        · rw [h9]; simp [h1]
        · by_cases h1 : P' x y * P' y z * P' z x = 1
          · exfalso
            have hfp9 : fixedPointCard (1 : Equiv.Perm Vec2) = 9 := by
              simp only [fixedPointCard, Equiv.Perm.one_apply, Finset.filter_true, Finset.card_univ]
              decide
            rw [h1, hfp9] at h0; omega
          · simp [h1, h0]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hHits_sum] at htr
    have hHits1 : Hits.card = 1 := by omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hHits1
    have hy_mem : y ∈ Hits := by rw [hy_eq]; simp
    obtain ⟨hyS, hy_hol⟩ := Finset.mem_filter.mp hy_mem
    obtain ⟨hyx, hyz⟩ := (Finset.mem_filter.mp hyS).2
    refine ⟨y, ⟨Finset.mem_univ _, hyx, hyz, hy_hol⟩, ?_⟩
    rintro y' ⟨_, hy'x, hy'z, hy'hol⟩
    have hy'_mem : y' ∈ Hits := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'x, hy'z⟩, hy'hol⟩
    rw [hy_eq, Finset.mem_singleton] at hy'_mem
    exact hy'_mem
  obtain ⟨m, hm⟩ := zeroHol_sts_divisibility hP'_sym Finset.univ hUniq
  rw [Finset.card_univ, Fintype.card_fin] at hm
  change 3 * m = 55 at hm
  omega

/-- **Master Abstract `G₁₄₄` `11 × L₂(3)` Impossibility Theorem:**
There exists NO `11 × 11` family `P : Fin 11 → Fin 11 → Equiv.Perm Vec2` with `P a b ∈ G₁₄₄`,
`P b a = (P a b)⁻¹`, and the Conway-99 `11 × L₂(3)` off-diagonal identities (`S_{ab} = I + 2 \overline{A₀}`
on `Aut` edges and `S_{ab} = J₉` on `AntiAut` edges). -/
theorem no_g144_l23_partition
    (P : Fin 11 → Fin 11 → Equiv.Perm Vec2)
    (hG144 : ∀ a b : Fin 11, a ≠ b → IsG144 (P a b))
    (hSym : ∀ a b : Fin 11, a ≠ b → P b a = (P a b)⁻¹)
    (hAutEq : ∀ a b : Fin 11, a ≠ b → IsAut (P a b) → ∀ u v : Vec2,
      (Finset.univ.filter fun c : Fin 11 =>
        c ≠ a ∧ c ≠ b ∧ P a c (P c b (P b a v)) = u).card =
        if u = v then 1 else if rook3Z.Adj u v then 0 else 2)
    (hAntiEq : ∀ a b : Fin 11, a ≠ b → IsAntiAut (P a b) → ∀ u v : Vec2,
      (Finset.univ.filter fun c : Fin 11 =>
        c ≠ a ∧ c ≠ b ∧ P a c (P c b (P b a v)) = u).card = 1) :
    False := by
  classical
  let Red : Fin 11 → Fin 11 → Prop := fun a b => a = b ∨ IsAut (P a b)
  have hRed_refl : ∀ a : Fin 11, Red a a := fun _ => Or.inl rfl
  have hRed_symm : ∀ {a b : Fin 11}, Red a b → Red b a := by
    intro a b h
    rcases h with rfl | hAut
    · exact Or.inl rfl
    · by_cases hab : a = b
      · exact Or.inl hab.symm
      · exact Or.inr (hSym a b hab ▸ isAut_inv hAut)
  have hBlue_of_not_red : ∀ {a b : Fin 11}, ¬ Red a b → a ≠ b ∧ IsAntiAut (P a b) := by
    intro a b hnr
    have hab : a ≠ b := fun h => hnr (Or.inl h)
    rcases hG144 a b hab with hAut | hAnti
    · exact absurd (Or.inr hAut) hnr
    · exact ⟨hab, hAnti⟩
  -- Step 1: `Red` is transitive (no `(2 RED, 1 BLUE)` triangle)!
  have hRed_trans : ∀ {a b c : Fin 11}, Red a b → Red b c → Red a c := by
    intro a b c hab hbc
    by_cases h1 : a = b
    · exact h1 ▸ hbc
    by_cases h2 : b = c
    · exact h2 ▸ hab
    by_cases h3 : a = c
    · exact Or.inl h3
    have hAut_ab : IsAut (P a b) := hab.resolve_left h1
    have hAut_bc : IsAut (P b c) := hbc.resolve_left h2
    rcases hG144 a c h3 with hAut_ac | hAnti_ac
    · exact Or.inr hAut_ac
    · exfalso
      have hQ_anti : IsAntiAut (P a c * P c b * P b a) :=
        isAntiAut_mul_isAut
          (isAntiAut_mul_isAut hAnti_ac (hSym b c h2 ▸ isAut_inv hAut_bc))
          (hSym a b h1 ▸ isAut_inv hAut_ab)
      obtain ⟨v, hv⟩ := antiAut_has_adj_image hQ_anti
      exact autEq_mem_inElem11 hAutEq h1 (Ne.symm h3) (Ne.symm h2) hAut_ab v hv
  -- Helper: pairwise disjointness of `P a c (P c b v)` on any BLUE edge `{a, b}`
  have hBlue_disj : ∀ {a b c d : Fin 11}, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c ≠ d →
      IsAntiAut (P a b) → ∀ v : Vec2, P a c (P c b v) ≠ P a d (P d b v) := by
    intro a b c d hab hca hcb hda hdb hcd hAnti v heq
    set w := P a b v
    set u := P a c (P c b v)
    have hba_w : P b a w = v := by
      dsimp only [w]; rw [hSym a b hab]; exact (P a b).symm_apply_apply v
    have hsub : ({c, d} : Finset (Fin 11)) ⊆ Finset.univ.filter (fun x : Fin 11 =>
        x ≠ a ∧ x ≠ b ∧ P a x (P x b (P b a w)) = u) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca, hcb, by rw [hba_w]⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hda, hdb, by rw [hba_w, ← heq]⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hcd, hAntiEq a b hab hAnti u w] at hle
    omega
  -- Split on the number of `Red`-cliques `m`: `m ≥ 3`, `m = 2`, or `m = 1`
  by_cases hm3 : ∃ a c d : Fin 11, ¬ Red a c ∧ ¬ Red c d ∧ ¬ Red a d
  · -- Step 3 (`m ≥ 3`): no RED edge can exist at all ⇒ pure-`AntiAut` ⇒ killed by `L23AntiAut`!
    obtain ⟨a, c, d, hac, hcd, had⟩ := hm3
    have hall_blue : ∀ x y : Fin 11, x ≠ y → IsAntiAut (P x y) := by
      intro x y hxy
      rcases hG144 x y hxy with hAut_xy | hAnti_xy
      · exfalso
        -- `x` can be `Red`-equivalent to at most one of `{a, c, d}`, leaving two distinct classes `u, w`!
        have hex_uw : ∃ u w : Fin 11, ¬ Red x u ∧ ¬ Red x w ∧ ¬ Red u w := by
          by_cases hxa : Red x a
          · exact ⟨c, d, fun hxc => hac (hRed_trans (hRed_symm hxa) hxc),
              fun hxd => had (hRed_trans (hRed_symm hxa) hxd), hcd⟩
          · by_cases hxc : Red x c
            · exact ⟨a, d, hxa, fun hxd => hcd (hRed_trans (hRed_symm hxc) hxd), had⟩
            · exact ⟨a, c, hxa, hxc, hac⟩
        obtain ⟨u, w, hxu, hxw, huw⟩ := hex_uw
        have hyu : ¬ Red y u := fun hyu => hxu (hRed_trans (Or.inr hAut_xy) hyu)
        have hwu : ¬ Red w u := fun hwu => huw (hRed_symm hwu)
        obtain ⟨hxune, hAnti_xu⟩ := hBlue_of_not_red hxu
        obtain ⟨hyune, hAnti_yu⟩ := hBlue_of_not_red hyu
        obtain ⟨hxwne, hAnti_xw⟩ := hBlue_of_not_red hxw
        obtain ⟨hwune, hAnti_wu⟩ := hBlue_of_not_red hwu
        have hyw : y ≠ w := fun h => hxw (h ▸ Or.inr hAut_xy)
        have hP_anti : IsAntiAut (P x y * P y u) := isAut_mul_isAntiAut hAut_xy hAnti_yu
        have hQ_aut : IsAut (P x w * P w u) := isAntiAut_mul_isAntiAut hAnti_xw hAnti_wu
        obtain ⟨v, hv⟩ := aut_antiAut_not_disjoint hQ_aut hP_anti
        exact hBlue_disj hxune hxy.symm hyune hxwne.symm hwune hyw hAnti_xu v hv.symm
      · exact hAnti_xy
    exact no_pure_antiAut_l23_family (by decide : 7 ≤ 11) P hall_blue hSym
      (fun a b c d hab hca hcb hda hdb hcd v =>
        hBlue_disj hab hca hcb hda hdb hcd (hall_blue a b hab) v)
  · by_cases hm2 : ∃ a c : Fin 11, ¬ Red a c
    · -- Step 4 (`m = 2`): exact two-clique partition `C₁ ⊔ C₂`!
      obtain ⟨a, c, hac⟩ := hm2
      let C₁ : Finset (Fin 11) := Finset.univ.filter fun x => Red a x
      let C₂ : Finset (Fin 11) := Finset.univ.filter fun x => Red c x
      have hDisj : Disjoint C₁ C₂ := Finset.disjoint_left.mpr fun x hx1 hx2 =>
        hac (hRed_trans (Finset.mem_filter.mp hx1).2 (hRed_symm (Finset.mem_filter.mp hx2).2))
      have hCover : C₁ ∪ C₂ = Finset.univ := by
        ext x
        simp only [C₁, C₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_contra h
        push Not at h
        exact hm3 ⟨a, c, x, hac, h.2, h.1⟩
      have hRed1 : ∀ x ∈ C₁, ∀ y ∈ C₁, x ≠ y → IsAut (P x y) := fun x hx y hy hxy =>
        (hRed_trans (hRed_symm (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hy).2).resolve_left hxy
      have hRed2 : ∀ x ∈ C₂, ∀ y ∈ C₂, x ≠ y → IsAut (P x y) := fun x hx y hy hxy =>
        (hRed_trans (hRed_symm (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hy).2).resolve_left hxy
      have hBlue : ∀ x ∈ C₁, ∀ y ∈ C₂, IsAntiAut (P x y) := fun x hx y hy =>
        (hBlue_of_not_red fun hxy =>
          hac (hRed_trans (Finset.mem_filter.mp hx).2
            (hRed_trans hxy (hRed_symm (Finset.mem_filter.mp hy).2)))).2
      exact no_g144_l23_two_cliques P hSym hAutEq hAntiEq C₁ C₂ hDisj hCover
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRed_refl a⟩⟩
        ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRed_refl c⟩⟩
        hRed1 hRed2 hBlue
    · -- Step 5 (`m = 1`): pure-`Aut` on `Fin 11`!
      push Not at hm2
      exact no_g144_l23_pure_aut P hSym (fun a b hab => (hm2 a b).resolve_left hab) hAutEq

/-! ### Section 5: Coordinate-Free Conway-99 Graph-Level Theorems (`IsConway99 G`) -/

section Conway99G144Corollaries

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Coordinate-free predicate stating that the canonical tight-subgraph bijection `H_b → H_a`
between two disjoint induced `L₂(3)` subgraphs `H_a, H_b` of a Conway-99 graph `G` is an
automorphism (`x ~ y ↔ anchor(x) ~ anchor(y)` for all distinct `x, y ∈ H_b`). -/
def IsAutMatching (hG : IsConway99 G) {Ha Hb : Finset V}
    (hHa : IsInducedL23 G Ha) (_hHb : IsInducedL23 G Hb) : Prop :=
  ∀ x ∈ Hb, ∀ y ∈ Hb, x ≠ y →
    (G.Adj (cellAnchor hG hHa x) (cellAnchor hG hHa y) ↔ G.Adj x y)

/-- Coordinate-free predicate stating that the canonical tight-subgraph bijection `H_b → H_a`
lies in the `144`-element affine group `G₁₄₄ = Aut(L₂(3)) ∪ AntiAut(L₂(3))`. -/
def IsG144Matching (hG : IsConway99 G) {Ha Hb : Finset V}
    (hHa : IsInducedL23 G Ha) (hHb : IsInducedL23 G Hb) : Prop :=
  IsAutMatching hG hHa hHb ∨ IsAntiAutMatching hG hHa hHb

/-- **Exact Conway-99 `11 × L₂(3)` Off-Diagonal SRG Equation:**
For ANY Conway-99 graph `G` containing `11` pairwise disjoint induced `L₂(3)` subgraphs
`H : Fin 11 → Finset V` (automatically partitioning all `99` vertices of `G`) with chosen
coordinatizations `e a : rook3Z ≃g G.induce (H a)` and induced tight bijections `P a b`,
every distinct `a ≠ b : Fin 11` and every `u, v ∈ Vec2` satisfy:
`(A₀ P_{ab})_{u,v} + (P_{ab} A₀)_{u,v} + (P_{ab})_{u,v} + ∑_{c ≠ a, b} (P_{ac} P_{cb})_{u,v} = 2`. -/
theorem conway99_eleven_l23_offdiag_eq (hG : IsConway99 G)
    (H : Fin 11 → Finset V)
    (hL23 : ∀ a : Fin 11, IsInducedL23 G (H a))
    (hDisj : ∀ a b : Fin 11, a ≠ b → Disjoint (H a) (H b))
    (e : ∀ a : Fin 11, rook3Z ≃g G.induce (H a : Set V))
    (P : Fin 11 → Fin 11 → Equiv.Perm Vec2)
    (hP_apply : ∀ a b : Fin 11, a ≠ b → ∀ v : Vec2,
      (e a (P a b v)).1 = cellAnchor hG (hL23 a) (e b v).1)
    {a b : Fin 11} (hab : a ≠ b) (u v : Vec2) :
    (if rook3Z.Adj u (P a b v) then 1 else 0) +
      (if rook3Z.Adj (P b a u) v then 1 else 0) +
      (if u = P a b v then 1 else 0) +
      (Finset.univ.filter fun c : Fin 11 => c ≠ a ∧ c ≠ b ∧ P a c (P c b v) = u).card = 2 := by
  -- The `11` disjoint `9`-vertex subgraphs automatically partition all `99` vertices of `V`.
  have hpart : Finset.univ.biUnion H = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_biUnion (fun i _ j _ hij => hDisj i j hij)]
    rw [Finset.sum_congr rfl (fun i _ => (hL23 i).card_eq), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, hG.card_eq]
  let uV : V := (e a u).1
  let vV : V := (e b v).1
  have huV_mem : uV ∈ H a := (e a u).2
  have hvV_mem : vV ∈ H b := (e b v).2
  have huV_ne_vV : uV ≠ vV := fun h => Finset.disjoint_left.mp (hDisj a b hab) huV_mem (h ▸ hvV_mem)
  have huV_not_b : uV ∉ H b := Finset.disjoint_left.mp (hDisj a b hab) huV_mem
  have hvV_not_a : vV ∉ H a := Finset.disjoint_right.mp (hDisj a b hab) hvV_mem
  -- Exact adjacency between `uV ∈ H a` and `vV ∈ H b`: `G.Adj uV vV ↔ u = P a b v`
  have hadj_iff : G.Adj uV vV ↔ u = P a b v := by
    constructor
    · intro hadj
      have hanc := cellAnchor_eq_of_adj hG (hL23 a) hvV_not_a huV_mem hadj.symm
      rw [← hP_apply a b hab v] at hanc
      exact ((e a).injective (Subtype.ext hanc)).symm
    · rintro rfl
      change G.Adj (e a (P a b v)).1 vV
      rw [hP_apply a b hab v]
      exact (cellAnchor_adj hG (hL23 a) hvV_not_a).symm
  have hcn_total : (G.neighborFinset uV ∩ G.neighborFinset vV).card +
      (if u = P a b v then 1 else 0) = 2 := by
    by_cases h : u = P a b v
    · simp only [h, ↓reduceIte, hG.srg.adj_common (hadj_iff.mpr h)]
    · simp only [h, ↓reduceIte, add_zero, hG.srg.nonadj_common huV_ne_vV (mt hadj_iff.mp h)]
  -- Partition `N(uV) ∩ N(vV)` across the `11` disjoint blocks `H c`
  have hcn_split : (G.neighborFinset uV ∩ G.neighborFinset vV).card =
      ∑ c : Fin 11, (G.neighborFinset uV ∩ G.neighborFinset vV ∩ H c).card := by
    have hEq : G.neighborFinset uV ∩ G.neighborFinset vV =
        Finset.univ.biUnion (fun c : Fin 11 => G.neighborFinset uV ∩ G.neighborFinset vV ∩ H c) := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hw
        have hwU : w ∈ Finset.univ.biUnion H := by rw [hpart]; exact Finset.mem_univ w
        obtain ⟨c, _, hwc⟩ := Finset.mem_biUnion.mp hwU
        exact ⟨c, hw, hwc⟩
      · rintro ⟨_, hw, _⟩; exact hw
    conv_lhs => rw [hEq]
    rw [Finset.card_biUnion (fun i _ j _ hij =>
      (hDisj i j hij).mono Finset.inter_subset_right Finset.inter_subset_right)]
  -- Evaluate `c = a`
  have hca_term : (G.neighborFinset uV ∩ G.neighborFinset vV ∩ H a).card =
      if rook3Z.Adj u (P a b v) then 1 else 0 := by
    set w0 : V := (e a (P a b v)).1
    have hw0_anc : w0 = cellAnchor hG (hL23 a) vV := hP_apply a b hab v
    have hAdj_u_w0 : G.Adj uV w0 ↔ rook3Z.Adj u (P a b v) := (e a).map_rel_iff
    by_cases hadj : rook3Z.Adj u (P a b v)
    · simp only [hadj, ↓reduceIte]
      have hEq : G.neighborFinset uV ∩ G.neighborFinset vV ∩ H a = {w0} := by
        ext w
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hvw⟩, hwa⟩
          rw [hw0_anc]; exact (cellAnchor_eq_of_adj hG (hL23 a) hvV_not_a hwa hvw).symm
        · rintro rfl
          exact ⟨⟨hAdj_u_w0.mpr hadj, hw0_anc ▸ cellAnchor_adj hG (hL23 a) hvV_not_a⟩, (e a _).2⟩
      rw [hEq, Finset.card_singleton]
    · simp only [hadj, ↓reduceIte]
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
      have hw_eq : w = w0 := by
        rw [hw0_anc]; exact (cellAnchor_eq_of_adj hG (hL23 a) hvV_not_a hw.2 hw.1.2).symm
      exact hadj (hAdj_u_w0.mp (hw_eq ▸ hw.1.1))
  -- Evaluate `c = b`
  have hcb_term : (G.neighborFinset uV ∩ G.neighborFinset vV ∩ H b).card =
      if rook3Z.Adj (P b a u) v then 1 else 0 := by
    set w0 : V := (e b (P b a u)).1
    have hw0_anc : w0 = cellAnchor hG (hL23 b) uV := hP_apply b a hab.symm u
    have hAdj_w0_v : G.Adj w0 vV ↔ rook3Z.Adj (P b a u) v := (e b).map_rel_iff
    by_cases hadj : rook3Z.Adj (P b a u) v
    · simp only [hadj, ↓reduceIte]
      have hEq : G.neighborFinset uV ∩ G.neighborFinset vV ∩ H b = {w0} := by
        ext w
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨huw, _⟩, hwb⟩
          rw [hw0_anc]; exact (cellAnchor_eq_of_adj hG (hL23 b) huV_not_b hwb huw).symm
        · rintro rfl
          exact ⟨⟨hw0_anc ▸ cellAnchor_adj hG (hL23 b) huV_not_b,
            (hAdj_w0_v.mpr hadj).symm⟩, (e b _).2⟩
      rw [hEq, Finset.card_singleton]
    · simp only [hadj, ↓reduceIte]
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
      have hw_eq : w = w0 := by
        rw [hw0_anc]; exact (cellAnchor_eq_of_adj hG (hL23 b) huV_not_b hw.2 hw.1.1).symm
      exact hadj (hAdj_w0_v.mp (hw_eq ▸ hw.1.2.symm))
  -- Evaluate `c ≠ a, b`
  have hcc_term : ∀ c : Fin 11, c ≠ a → c ≠ b →
      (G.neighborFinset uV ∩ G.neighborFinset vV ∩ H c).card =
        if P a c (P c b v) = u then 1 else 0 := by
    intro c hca hcb
    have hvV_not_c : vV ∉ H c := Finset.disjoint_right.mp (hDisj c b hcb) hvV_mem
    set wc : V := (e c (P c b v)).1
    have hwc_anc : wc = cellAnchor hG (hL23 c) vV := hP_apply c b hcb v
    have hwc_not_a : wc ∉ H a := Finset.disjoint_left.mp (hDisj c a hca) (e c _).2
    have hu_adj_wc : G.Adj uV wc ↔ P a c (P c b v) = u := by
      constructor
      · intro hadj
        have h1 := cellAnchor_eq_of_adj hG (hL23 a) hwc_not_a huV_mem hadj.symm
        rw [← hP_apply a c hca.symm (P c b v)] at h1
        exact (e a).injective (Subtype.ext h1)
      · intro heq
        have h1 : uV = cellAnchor hG (hL23 a) wc := by
          change (e a u).1 = cellAnchor hG (hL23 a) (e c (P c b v)).1
          rw [← hP_apply a c hca.symm (P c b v), heq]
        rw [h1]
        exact (cellAnchor_adj hG (hL23 a) hwc_not_a).symm
    by_cases heq : P a c (P c b v) = u
    · simp only [heq, ↓reduceIte]
      have hEq : G.neighborFinset uV ∩ G.neighborFinset vV ∩ H c = {wc} := by
        ext w
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hvw⟩, hwc⟩
          rw [hwc_anc]; exact (cellAnchor_eq_of_adj hG (hL23 c) hvV_not_c hwc hvw).symm
        · rintro rfl
          exact ⟨⟨hu_adj_wc.mpr heq, hwc_anc ▸ cellAnchor_adj hG (hL23 c) hvV_not_c⟩, (e c _).2⟩
      rw [hEq, Finset.card_singleton]
    · simp only [heq, ↓reduceIte]
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
      have hw_eq : w = wc := by
        rw [hwc_anc]; exact (cellAnchor_eq_of_adj hG (hL23 c) hvV_not_c hw.2 hw.1.2).symm
      exact heq (hu_adj_wc.mp (hw_eq ▸ hw.1.1))
  -- Assemble the `11`-term sum
  let Rest : Finset (Fin 11) := Finset.univ.filter fun c => c ≠ a ∧ c ≠ b
  have huniv_split : (Finset.univ : Finset (Fin 11)) = insert a (insert b Rest) := by
    ext c
    simp only [Rest, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases hca : c = a
    · exact Or.inl hca
    · by_cases hcb : c = b
      · exact Or.inr (Or.inl hcb)
      · exact Or.inr (Or.inr ⟨hca, hcb⟩)
  have ha_not : a ∉ insert b Rest := by simp [Rest, hab]
  have hb_not : b ∉ Rest := by simp [Rest]
  have hsum_eval : ∑ c : Fin 11, (G.neighborFinset uV ∩ G.neighborFinset vV ∩ H c).card =
      (if rook3Z.Adj u (P a b v) then 1 else 0) +
      (if rook3Z.Adj (P b a u) v then 1 else 0) +
      (Finset.univ.filter fun c : Fin 11 => c ≠ a ∧ c ≠ b ∧ P a c (P c b v) = u).card := by
    conv_lhs => rw [huniv_split]
    rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, hca_term, hcb_term]
    have hrest_sum : ∑ c ∈ Rest, (G.neighborFinset uV ∩ G.neighborFinset vV ∩ H c).card =
        (Finset.univ.filter fun c : Fin 11 => c ≠ a ∧ c ≠ b ∧ P a c (P c b v) = u).card := by
      have hcongr : ∀ c ∈ Rest,
          (G.neighborFinset uV ∩ G.neighborFinset vV ∩ H c).card =
            if P a c (P c b v) = u then 1 else 0 := fun c hc => by
        obtain ⟨hca, hcb⟩ := (Finset.mem_filter.mp hc).2
        exact hcc_term c hca hcb
      rw [Finset.sum_congr rfl hcongr, ← Finset.card_filter]
      congr 1; ext c
      dsimp only [Rest]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
    rw [hrest_sum, add_assoc]
  rw [hcn_split, hsum_eval] at hcn_total
  omega

/-- **Headline Coordinate-Free Conway-99 Theorem (Unconditional `G₁₄₄` `11 × L₂(3)` Impossibility):**
No Conway-99 graph `srg(99, 14, 1, 2)` — with ZERO automorphism-group assumption — can partition
into `11` pairwise disjoint induced `L₂(3)` subgraphs whose pairwise tight-subgraph matchings
all lie in the `144`-element affine group `G₁₄₄ = Aut(L₂(3)) ∪ AntiAut(L₂(3))`. -/
theorem conway99_no_eleven_g144_l23 (hG : IsConway99 G)
    (H : Fin 11 → Finset V)
    (hL23 : ∀ a : Fin 11, IsInducedL23 G (H a))
    (hDisj : ∀ a b : Fin 11, a ≠ b → Disjoint (H a) (H b))
    (hG144 : ∀ a b : Fin 11, a ≠ b → IsG144Matching hG (hL23 a) (hL23 b)) :
    False := by
  have hiso : ∀ a : Fin 11, Nonempty (rook3Z ≃g G.induce (H a : Set V)) := fun a =>
    (inducedL23_iso_rook3 (hL23 a)).map fun iso => rook3IsoRook3Z.symm.trans iso
  let e : ∀ a : Fin 11, rook3Z ≃g G.induce (H a : Set V) := fun a => (hiso a).some
  let P : Fin 11 → Fin 11 → Equiv.Perm Vec2 := fun a b =>
    if h : a ≠ b then
      (e b).toEquiv.trans ((tightBijection hG (hL23 a) (hL23 b) (hDisj a b h)).trans (e a).toEquiv.symm)
    else 1
  have hP_def : ∀ {a b : Fin 11} (hab : a ≠ b),
      P a b = (e b).toEquiv.trans
        ((tightBijection hG (hL23 a) (hL23 b) (hDisj a b hab)).trans (e a).toEquiv.symm) :=
    fun {a b} hab => dite_eq_left_of_eq_true (eq_true hab)
  have hP_apply : ∀ a b : Fin 11, a ≠ b → ∀ v : Vec2,
      (e a (P a b v)).1 = cellAnchor hG (hL23 a) (e b v).1 := fun a b hab v => by
    rw [hP_def hab]
    simp only [Equiv.trans_apply]
    change ((e a).toEquiv ((e a).toEquiv.symm
      (tightBijection hG (hL23 a) (hL23 b) (hDisj a b hab) ((e b).toEquiv v)))).1 = _
    rw [(e a).toEquiv.apply_symm_apply]
    rfl
  have hP_sym : ∀ a b : Fin 11, a ≠ b → P b a = (P a b)⁻¹ := fun a b hab => by
    apply Equiv.ext
    intro v
    rw [hP_def hab.symm, hP_def hab]
    simp only [Equiv.Perm.inv_def, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
    rfl
  have hP_g144 : ∀ a b : Fin 11, a ≠ b → IsG144 (P a b) := by
    intro a b hab
    rcases hG144 a b hab with hAut | hAnti
    · left
      intro u v
      have h1 : rook3Z.Adj (P a b u) (P a b v) ↔ G.Adj (e a (P a b u)).1 (e a (P a b v)).1 :=
        (e a).map_rel_iff.symm
      have h2 : rook3Z.Adj u v ↔ G.Adj (e b u).1 (e b v).1 :=
        (e b).map_rel_iff.symm
      rw [h1, h2, hP_apply a b hab u, hP_apply a b hab v]
      by_cases huv : u = v
      · subst huv; simp
      · have hne : (e b u).1 ≠ (e b v).1 := fun h => huv ((e b).injective (Subtype.ext h))
        exact hAut (e b u).1 (e b u).2 (e b v).1 (e b v).2 hne
    · right
      intro u v
      have h1 : rook3Z.Adj (P a b u) (P a b v) ↔ G.Adj (e a (P a b u)).1 (e a (P a b v)).1 :=
        (e a).map_rel_iff.symm
      have h2 : rook3Z.Adj u v ↔ G.Adj (e b u).1 (e b v).1 :=
        (e b).map_rel_iff.symm
      rw [h1, h2, hP_apply a b hab u, hP_apply a b hab v]
      by_cases huv : u = v
      · subst huv; simp
      · have hne : (e b u).1 ≠ (e b v).1 := fun h => huv ((e b).injective (Subtype.ext h))
        have hma := hAnti (e b u).1 (e b u).2 (e b v).1 (e b v).2 hne
        exact hma.trans ⟨fun h => ⟨huv, h⟩, fun h => h.2⟩
  refine no_g144_l23_partition P hP_g144 hP_sym ?_ ?_
  · intro a b hab hAut u v
    have heq := conway99_eleven_l23_offdiag_eq hG H hL23 hDisj e P hP_apply hab u (P b a v)
    have hpab : P a b (P b a v) = v := by
      rw [hP_sym a b hab]; exact (P a b).apply_symm_apply v
    have hAut_ba : IsAut (P b a) := hP_sym a b hab ▸ isAut_inv hAut
    simp only [hpab, hAut_ba u v] at heq
    by_cases huv : u = v
    · subst huv; simp [rook3Z] at heq ⊢; omega
    · by_cases hadj : rook3Z.Adj u v
      · simp [huv, hadj] at heq ⊢; omega
      · simp [huv, hadj] at heq ⊢; omega
  · intro a b hab hAnti u v
    have heq := conway99_eleven_l23_offdiag_eq hG H hL23 hDisj e P hP_apply hab u (P b a v)
    have hpab : P a b (P b a v) = v := by
      rw [hP_sym a b hab]; exact (P a b).apply_symm_apply v
    have hAnti_ba : IsAntiAut (P b a) := hP_sym a b hab ▸ isAntiAut_inv hAnti
    simp only [hpab, hAnti_ba u v] at heq
    by_cases huv : u = v
    · subst huv; simp [rook3Z] at heq ⊢; omega
    · by_cases hadj : rook3Z.Adj u v
      · simp [huv, hadj] at heq ⊢; omega
      · simp [huv, hadj] at heq ⊢; omega

end Conway99G144Corollaries

end L23G144

end Graphs.Conway99
