import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Graphs.Conway99.L23Order3

/-!
# Impossibility of Pure-`AntiAut` `k × L₂(3)` Families (`k ≥ 7`) in Conway-99 (`|Aut(G)| = 1`)

Building on `Graphs.Conway99.L23Structure` (`IsInducedL23`, `tight_subgraph_eq_one`, `cellAnchor`)
and `Graphs.Conway99.L23Order3` (`rook3`, `inducedL23_iso_rook3`), this module formalizes the
unconditional zero-symmetry `[B3]` algebraic obstruction (`c99_wave20_asym/FINDINGS.md` §1):

**No Conway-99 graph `srg(99, 14, 1, 2)` — even with trivial automorphism group `|Aut(G)| = 1` —
can contain `k ≥ 7` pairwise disjoint induced `L₂(3)` subgraphs whose pairwise tight-subgraph
matchings are all anti-automorphisms (`L₂(3) ≃g L₂(3)ᶜ`).** In particular, no `11 × L₂(3)`
partition of Conway-99 can be pure-`AntiAut`.

Main results (zero `sorry`, zero `native_decide`, standard axioms only):
1. **Exact Affine Characterization of `Aut(L₂(3))` and `AntiAut(L₂(3))` over `𝔽₃²`**
   (`card_gl23_linAut_linAnti`, `linAnti_order_det_profile`, `linAut_transitive_on_linAnti`,
   `linAut_sl2_det_sub_one_eq_zero`, `rook3Z_aut_affine`, `rook3Z_antiAut_affine`,
   `antiAut_matrix_identity`):
   - `|GL(2, 3)| = 48`, `|linAut| = 8` (`D₄`), `|linAnti| = 8` (`4` of `det = 1, ord = 4` and `4`
     of `det = 2, ord = 8`, **zero involutions**), `|Aut(L₂(3))| = |AntiAut(L₂(3))| = 72`.
   - Every `φ ∈ Aut(L₂(3))` and `P ∈ AntiAut(L₂(3))` is uniquely affine `v ↦ M v + t` on `𝔽₃²`,
     and every `P ∈ AntiAut(L₂(3))` satisfies the matrix identity `A₀ P + P A₀ + P = J₉`.
   - `linAut` acts transitively on `linAnti`, and `I` is the unique element of
     `linAut ∩ SL(2, 3)` with `det(M - I) = 0`.
2. **Ramsey `R(3, 3) = 6` and Abstract Pure-`AntiAut` Obstruction**
   (`ramsey_3_3`, `affine_disjoint_forces_det_zero`, `no_pure_antiAut_l23_family`):
   for any `k ≥ 7`, no `k × k` family of `AntiAut(L₂(3))` permutations with `P_{ba} = P_{ab}^{-1}`
   and pairwise disjoint compositions `P_{ac} ∘ P_{cb}` (`c ≠ a, b`) can exist.
3. **Conway-99 Graph-Level Corollaries (`≤ J₉`, Zero Symmetry Assumed)**
   (`conway99_disjoint_l23_antiAut_disjoint_products`, `conway99_no_pure_antiAut_l23_family`,
   `conway99_no_seven_pure_antiAut_l23`, `conway99_no_eleven_pure_antiAut_l23`):
   derives pairwise disjointness of `P_{ac} ∘ P_{cb}` (`∑_{c ≠ a, b} P_{ac} P_{cb} ≤ J₉`) directly
   from `IsConway99 G` + `tight_subgraph_eq_one` + `AntiAut`, eliminating all pure-`AntiAut`
   families of `k ≥ 7` (and `k = 11`) disjoint induced `L₂(3)` subgraphs.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section L23AntiAut

/-! ### Section 1: `L₂(3)` on `𝔽₃²`, `Mat2`, `linAut`, `linAnti`, and `72`-Element Affine Classification -/

/-- The `9`-point affine plane `𝔽₃² = ZMod 3 × ZMod 3`. -/
abbrev Vec2 : Type := ZMod 3 × ZMod 3

/-- The `3 × 3` rook's graph `L₂(3)` on `Vec2 = ZMod 3 × ZMod 3`: distinct points are adjacent
iff they share a row or a column. -/
def rook3Z : SimpleGraph Vec2 where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)
  symm := ⟨fun _ _ ⟨hne, hrc⟩ => ⟨hne.symm, hrc.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel rook3Z.Adj := fun p q => by
  unfold rook3Z; infer_instance

/-- Canonical conversion `Fin 3 ≃ ZMod 3` bridging `rook3` (`Fin 3 × Fin 3`) and `rook3Z`. -/
private def fin3EquivZMod3 : Fin 3 ≃ ZMod 3 where
  toFun r := (r.val : ZMod 3)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv r := by fin_cases r <;> decide
  right_inv x := ZMod.natCast_zmod_val x

/-- Explicit graph isomorphism `rook3 ≃g rook3Z`. -/
def rook3IsoRook3Z : rook3 ≃g rook3Z where
  toEquiv := Equiv.prodCongr fin3EquivZMod3 fin3EquivZMod3
  map_rel_iff' := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
    have hinj := fin3EquivZMod3.injective
    simp only [rook3, rook3Z, Equiv.prodCongr_apply, Prod.map_apply, ne_eq, Prod.mk.injEq,
      hinj.eq_iff]

/-- Lightweight `2 × 2` matrices over `ZMod 3` (total cardinality `81`). -/
@[ext]
structure Mat2 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  d : ZMod 3
  deriving DecidableEq

/-- Canonical bijection `Mat2 ≃ (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3)`. -/
def Mat2.equivProd : Mat2 ≃ (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3) where
  toFun M := ((M.a, M.b), (M.c, M.d))
  invFun x := ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Mat2 :=
  Fintype.ofEquiv _ Mat2.equivProd.symm

namespace Mat2

/-- Identity `2 × 2` matrix. -/
def one : Mat2 := ⟨1, 0, 0, 1⟩

/-- Matrix multiplication in `Mat2`. -/
def mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

/-- Entrywise subtraction in `Mat2`. -/
def sub (M N : Mat2) : Mat2 :=
  ⟨M.a - N.a, M.b - N.b, M.c - N.c, M.d - N.d⟩

instance : One Mat2 := ⟨Mat2.one⟩
instance : Mul Mat2 := ⟨Mat2.mul⟩
instance : Sub Mat2 := ⟨Mat2.sub⟩

/-- Determinant `a d - b c` in `ZMod 3`. -/
def det (M : Mat2) : ZMod 3 := M.a * M.d - M.b * M.c

/-- Explicit inverse in `GL(2, 3)` (since `det⁻¹ = det` for `det ∈ {1, 2} ⊂ ZMod 3`). -/
def inv (M : Mat2) : Mat2 :=
  ⟨M.det * M.d, -M.det * M.b, -M.det * M.c, M.det * M.a⟩

/-- Linear action `M v` on `Vec2 = ZMod 3 × ZMod 3`. -/
def apply (M : Mat2) (v : Vec2) : Vec2 :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

lemma mul_assoc (A B C : Mat2) : (A * B) * C = A * (B * C) := by
  ext
  · change (A.a * B.a + A.b * B.c) * C.a + (A.a * B.b + A.b * B.d) * C.c =
      A.a * (B.a * C.a + B.b * C.c) + A.b * (B.c * C.a + B.d * C.c); ring
  · change (A.a * B.a + A.b * B.c) * C.b + (A.a * B.b + A.b * B.d) * C.d =
      A.a * (B.a * C.b + B.b * C.d) + A.b * (B.c * C.b + B.d * C.d); ring
  · change (A.c * B.a + A.d * B.c) * C.a + (A.c * B.b + A.d * B.d) * C.c =
      A.c * (B.a * C.a + B.b * C.c) + A.d * (B.c * C.a + B.d * C.c); ring
  · change (A.c * B.a + A.d * B.c) * C.b + (A.c * B.b + A.d * B.d) * C.d =
      A.c * (B.a * C.b + B.b * C.d) + A.d * (B.c * C.b + B.d * C.d); ring

lemma one_mul (A : Mat2) : (1 : Mat2) * A = A := by
  ext
  · change 1 * A.a + 0 * A.c = A.a; ring
  · change 1 * A.b + 0 * A.d = A.b; ring
  · change 0 * A.a + 1 * A.c = A.c; ring
  · change 0 * A.b + 1 * A.d = A.d; ring

lemma mul_one (A : Mat2) : A * (1 : Mat2) = A := by
  ext
  · change A.a * 1 + A.b * 0 = A.a; ring
  · change A.a * 0 + A.b * 1 = A.b; ring
  · change A.c * 1 + A.d * 0 = A.c; ring
  · change A.c * 0 + A.d * 1 = A.d; ring

lemma det_mul (A B : Mat2) : (A * B).det = A.det * B.det := by
  change (A.a * B.a + A.b * B.c) * (A.c * B.b + A.d * B.d) -
      (A.a * B.b + A.b * B.d) * (A.c * B.a + A.d * B.c) =
    (A.a * A.d - A.b * A.c) * (B.a * B.d - B.b * B.c)
  ring

lemma mul_sub (A B C : Mat2) : A * (B - C) = A * B - A * C := by
  ext
  · change A.a * (B.a - C.a) + A.b * (B.c - C.c) =
      (A.a * B.a + A.b * B.c) - (A.a * C.a + A.b * C.c); ring
  · change A.a * (B.b - C.b) + A.b * (B.d - C.d) =
      (A.a * B.b + A.b * B.d) - (A.a * C.b + A.b * C.d); ring
  · change A.c * (B.a - C.a) + A.d * (B.c - C.c) =
      (A.c * B.a + A.d * B.c) - (A.c * C.a + A.d * C.c); ring
  · change A.c * (B.b - C.b) + A.d * (B.d - C.d) =
      (A.c * B.b + A.d * B.d) - (A.c * C.b + A.d * C.d); ring

lemma sub_mul (A B C : Mat2) : (A - B) * C = A * C - B * C := by
  ext
  · change (A.a - B.a) * C.a + (A.b - B.b) * C.c =
      (A.a * C.a + A.b * C.c) - (B.a * C.a + B.b * C.c); ring
  · change (A.a - B.a) * C.b + (A.b - B.b) * C.d =
      (A.a * C.b + A.b * C.d) - (B.a * C.b + B.b * C.d); ring
  · change (A.c - B.c) * C.a + (A.d - B.d) * C.c =
      (A.c * C.a + A.d * C.c) - (B.c * C.a + B.d * C.c); ring
  · change (A.c - B.c) * C.b + (A.d - B.d) * C.d =
      (A.c * C.b + A.d * C.d) - (B.c * C.b + B.d * C.d); ring

lemma apply_one (v : Vec2) : (1 : Mat2).apply v = v := by
  rcases v with ⟨x, y⟩
  apply Prod.ext
  · change 1 * x + 0 * y = x; ring
  · change 0 * x + 1 * y = y; ring

lemma apply_mul (A B : Mat2) (v : Vec2) : (A * B).apply v = A.apply (B.apply v) := by
  rcases v with ⟨x, y⟩
  apply Prod.ext
  · change (A.a * B.a + A.b * B.c) * x + (A.a * B.b + A.b * B.d) * y =
      A.a * (B.a * x + B.b * y) + A.b * (B.c * x + B.d * y); ring
  · change (A.c * B.a + A.d * B.c) * x + (A.c * B.b + A.d * B.d) * y =
      A.c * (B.a * x + B.b * y) + A.d * (B.c * x + B.d * y); ring

lemma apply_add (A : Mat2) (u v : Vec2) : A.apply (u + v) = A.apply u + A.apply v := by
  rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩
  apply Prod.ext
  · change A.a * (x₁ + x₂) + A.b * (y₁ + y₂) = (A.a * x₁ + A.b * y₁) + (A.a * x₂ + A.b * y₂); ring
  · change A.c * (x₁ + x₂) + A.d * (y₁ + y₂) = (A.c * x₁ + A.d * y₁) + (A.c * x₂ + A.d * y₂); ring

lemma apply_sub (A B : Mat2) (v : Vec2) : (A - B).apply v = A.apply v - B.apply v := by
  rcases v with ⟨x, y⟩
  apply Prod.ext
  · change (A.a - B.a) * x + (A.b - B.b) * y = (A.a * x + A.b * y) - (B.a * x + B.b * y); ring
  · change (A.c - B.c) * x + (A.d - B.d) * y = (A.c * x + A.d * y) - (B.c * x + B.d * y); ring

lemma apply_vec_sub (A : Mat2) (u v : Vec2) : A.apply (u - v) = A.apply u - A.apply v := by
  rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩
  apply Prod.ext
  · change A.a * (x₁ - x₂) + A.b * (y₁ - y₂) = (A.a * x₁ + A.b * y₁) - (A.a * x₂ + A.b * y₂); ring
  · change A.c * (x₁ - x₂) + A.d * (y₁ - y₂) = (A.c * x₁ + A.d * y₁) - (A.c * x₂ + A.d * y₂); ring

private lemma zmod3_sq_eq_one {d : ZMod 3} (hd : d ≠ 0) : d * d = 1 := by
  fin_cases d
  · exact absurd rfl hd
  · decide
  · decide

private lemma zmod3_mul_ne_zero {x y : ZMod 3} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  revert x y hx hy; decide

lemma mul_inv_of_det_ne_zero {M : Mat2} (hM : M.det ≠ 0) : M * M.inv = 1 := by
  have hsq : M.det * M.det = 1 := zmod3_sq_eq_one hM
  ext
  · change M.a * (M.det * M.d) + M.b * (-M.det * M.c) = 1
    have : M.a * (M.det * M.d) + M.b * (-M.det * M.c) = M.det * M.det := by dsimp [det]; ring
    rw [this, hsq]
  · change M.a * (-M.det * M.b) + M.b * (M.det * M.a) = 0; ring
  · change M.c * (M.det * M.d) + M.d * (-M.det * M.c) = 0; ring
  · change M.c * (-M.det * M.b) + M.d * (M.det * M.a) = 1
    have : M.c * (-M.det * M.b) + M.d * (M.det * M.a) = M.det * M.det := by dsimp [det]; ring
    rw [this, hsq]

lemma inv_mul_of_det_ne_zero {M : Mat2} (hM : M.det ≠ 0) : M.inv * M = 1 := by
  have hsq : M.det * M.det = 1 := zmod3_sq_eq_one hM
  ext
  · change (M.det * M.d) * M.a + (-M.det * M.b) * M.c = 1
    have : (M.det * M.d) * M.a + (-M.det * M.b) * M.c = M.det * M.det := by dsimp [det]; ring
    rw [this, hsq]
  · change (M.det * M.d) * M.b + (-M.det * M.b) * M.d = 0; ring
  · change (-M.det * M.c) * M.a + (M.det * M.a) * M.c = 0; ring
  · change (-M.det * M.c) * M.b + (M.det * M.a) * M.d = 1
    have : (-M.det * M.c) * M.b + (M.det * M.a) * M.d = M.det * M.det := by dsimp [det]; ring
    rw [this, hsq]

lemma det_inv {M : Mat2} (hM : M.det ≠ 0) : M.inv.det = M.det := by
  have hsq : M.det * M.det = 1 := zmod3_sq_eq_one hM
  have h1 : M.inv.det = (M.det * M.det) * M.det := by
    change (M.det * M.d) * (M.det * M.a) - (-M.det * M.b) * (-M.det * M.c) =
      (M.det * M.det) * (M.a * M.d - M.b * M.c)
    ring
  rw [h1, hsq, _root_.one_mul]

/-- Monomial linear automorphisms of `L₂(3)` (`D₄` of order `8`). -/
def IsLinAut (M : Mat2) : Prop :=
  (M.a ≠ 0 ∧ M.d ≠ 0 ∧ M.b = 0 ∧ M.c = 0) ∨ (M.a = 0 ∧ M.d = 0 ∧ M.b ≠ 0 ∧ M.c ≠ 0)

instance (M : Mat2) : Decidable (IsLinAut M) := by
  unfold IsLinAut; infer_instance

/-- Linear anti-automorphisms of `L₂(3)` (`8` matrices in `GL(2, 3)` with all entries nonzero). -/
def IsLinAnti (M : Mat2) : Prop :=
  M.a ≠ 0 ∧ M.b ≠ 0 ∧ M.c ≠ 0 ∧ M.d ≠ 0 ∧ M.det ≠ 0

instance (M : Mat2) : Decidable (IsLinAnti M) := by
  unfold IsLinAnti; infer_instance

/-- Canonical reference linear anti-automorphism `L_ref = [[1, 1], [1, 2]]` (`det = 1`, `ord = 4`). -/
def lRef : Mat2 := ⟨1, 1, 1, 2⟩

lemma isLinAut_det_ne_zero {M : Mat2} (hM : IsLinAut M) : M.det ≠ 0 := by
  rcases hM with ⟨ha, hd, hb, hc⟩ | ⟨ha, hd, hb, hc⟩
  · dsimp [det]; rw [hb, hc, zero_mul, sub_zero]; exact zmod3_mul_ne_zero ha hd
  · dsimp [det]; rw [ha, hd, zero_mul, zero_sub]; exact neg_ne_zero.mpr (zmod3_mul_ne_zero hb hc)

private lemma apply_inj_of_det_ne_zero {M : Mat2} (hM : M.det ≠ 0) :
    Function.Injective M.apply := fun u v h => by
  have := congrArg M.inv.apply h
  rw [← apply_mul, ← apply_mul, inv_mul_of_det_ne_zero hM, apply_one, apply_one] at this
  exact this

lemma isLinAut_preserves_rook3Z {M : Mat2} (hM : IsLinAut M) (u v : Vec2) :
    rook3Z.Adj (M.apply u) (M.apply v) ↔ rook3Z.Adj u v := by
  have hmul_cancel : ∀ {k x y : ZMod 3}, k ≠ 0 → (k * x = k * y ↔ x = y) := fun {k x y} hk =>
    ⟨fun h => by
      have h1 := congrArg (k * ·) h
      rw [← _root_.mul_assoc, ← _root_.mul_assoc, zmod3_sq_eq_one hk,
        _root_.one_mul, _root_.one_mul] at h1
      exact h1,
     fun h => by rw [h]⟩
  rcases u with ⟨u₁, u₂⟩; rcases v with ⟨v₁, v₂⟩
  simp only [rook3Z, ne_eq, Prod.mk.injEq, apply]
  rcases hM with ⟨ha, hd, hb, hc⟩ | ⟨ha, hd, hb, hc⟩
  · rw [hb, hc]; simp only [zero_mul, add_zero, zero_add, hmul_cancel ha, hmul_cancel hd]
  · rw [ha, hd]; simp only [zero_mul, zero_add, add_zero, hmul_cancel hb, hmul_cancel hc,
      and_comm, or_comm]

lemma isLinAnti_swaps_rook3Z {M : Mat2} (hM : IsLinAnti M) (u v : Vec2) :
    rook3Z.Adj (M.apply u) (M.apply v) ↔ u ≠ v ∧ ¬ rook3Z.Adj u v := by
  have h4 : ∀ a b c d : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a * d - b * c ≠ 0 →
      (a + b = 0 ∨ c + d = 0) ∧ (a - b = 0 ∨ c - d = 0) := by decide
  have hzero : ∀ (x y : ZMod 3), (x, y) ≠ (0, 0) →
      ((M.a * x + M.b * y = 0 ∨ M.c * x + M.d * y = 0) ↔ x ≠ 0 ∧ y ≠ 0) := by
    intro x y hxy
    rcases hM with ⟨ha, hb, hc, hd, hdet⟩
    have h4M := h4 M.a M.b M.c M.d ha hb hc hd hdet
    by_cases hx : x = 0
    · subst hx
      have hy : y ≠ 0 := fun h => hxy (Prod.ext rfl h)
      simp only [mul_zero, zero_add, ne_eq, not_true_eq_false, false_and, iff_false, not_or]
      exact ⟨zmod3_mul_ne_zero hb hy, zmod3_mul_ne_zero hd hy⟩
    · by_cases hy : y = 0
      · subst hy
        simp only [mul_zero, add_zero, ne_eq, not_true_eq_false, and_false, iff_false, not_or]
        exact ⟨zmod3_mul_ne_zero ha hx, zmod3_mul_ne_zero hc hx⟩
      · simp only [ne_eq, hx, not_false_eq_true, hy, and_self, iff_true]
        have hrel : y = x ∨ y = -x := by
          revert x y hx hy; decide
        rcases hrel with rfl | rfl
        · rcases h4M.1 with h | h
          · left; linear_combination y * h
          · right; linear_combination y * h
        · rcases h4M.2 with h | h
          · left; linear_combination x * h
          · right; linear_combination x * h
  have hinj := apply_inj_of_det_ne_zero hM.2.2.2.2
  by_cases huv : u = v
  · subst huv; simp [rook3Z]
  · have hsub_ne : (u.1 - v.1, u.2 - v.2) ≠ (0, 0) := fun h => by
      have h' := Prod.mk.inj h
      exact huv (Prod.ext (sub_eq_zero.mp h'.1) (sub_eq_zero.mp h'.2))
    have hMsub := hzero (u.1 - v.1) (u.2 - v.2) hsub_ne
    have h1 : M.a * (u.1 - v.1) + M.b * (u.2 - v.2) = 0 ↔ (M.apply u).1 = (M.apply v).1 := by
      dsimp [apply]; constructor <;> intro h <;> linear_combination h
    have h2 : M.c * (u.1 - v.1) + M.d * (u.2 - v.2) = 0 ↔ (M.apply u).2 = (M.apply v).2 := by
      dsimp [apply]; constructor <;> intro h <;> linear_combination h
    rw [h1, h2] at hMsub
    simp only [rook3Z, ne_eq, hinj.eq_iff, huv, not_false_eq_true, true_and, not_or]
    rw [hMsub, sub_ne_zero, sub_ne_zero]

lemma isLinAut_inv {A : Mat2} (hA : IsLinAut A) : IsLinAut A.inv := by
  have hdet := isLinAut_det_ne_zero hA
  rcases hA with ⟨ha, hd, hb, hc⟩ | ⟨ha, hd, hb, hc⟩
  · left
    refine ⟨zmod3_mul_ne_zero hdet hd, zmod3_mul_ne_zero hdet ha, ?_, ?_⟩
    · dsimp [inv]; rw [hb, mul_zero]
    · dsimp [inv]; rw [hc, mul_zero]
  · right
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [inv]; rw [hd, mul_zero]
    · dsimp [inv]; rw [ha, mul_zero]
    · dsimp [inv]; exact zmod3_mul_ne_zero (neg_ne_zero.mpr hdet) hb
    · dsimp [inv]; exact zmod3_mul_ne_zero (neg_ne_zero.mpr hdet) hc

lemma isLinAnti_inv {A : Mat2} (hA : IsLinAnti A) : IsLinAnti A.inv := by
  rcases hA with ⟨ha, hb, hc, hd, hdet⟩
  refine ⟨zmod3_mul_ne_zero hdet hd, zmod3_mul_ne_zero (neg_ne_zero.mpr hdet) hb,
    zmod3_mul_ne_zero (neg_ne_zero.mpr hdet) hc, zmod3_mul_ne_zero hdet ha, ?_⟩
  rw [det_inv hdet]; exact hdet

lemma isLinAut_mul_linAnti {A B : Mat2} (hA : IsLinAut A) (hB : IsLinAnti B) :
    IsLinAnti (A * B) := by
  rcases hB with ⟨ba, bb, bc, bd, bdet⟩
  have hdet : (A * B).det ≠ 0 := by rw [det_mul]; exact zmod3_mul_ne_zero (isLinAut_det_ne_zero hA) bdet
  rcases hA with ⟨ha, hd, hb, hc⟩ | ⟨ha, hd, hb, hc⟩
  · refine ⟨?_, ?_, ?_, ?_, hdet⟩
    · change A.a * B.a + A.b * B.c ≠ 0; rw [hb, zero_mul, add_zero]; exact zmod3_mul_ne_zero ha ba
    · change A.a * B.b + A.b * B.d ≠ 0; rw [hb, zero_mul, add_zero]; exact zmod3_mul_ne_zero ha bb
    · change A.c * B.a + A.d * B.c ≠ 0; rw [hc, zero_mul, zero_add]; exact zmod3_mul_ne_zero hd bc
    · change A.c * B.b + A.d * B.d ≠ 0; rw [hc, zero_mul, zero_add]; exact zmod3_mul_ne_zero hd bd
  · refine ⟨?_, ?_, ?_, ?_, hdet⟩
    · change A.a * B.a + A.b * B.c ≠ 0; rw [ha, zero_mul, zero_add]; exact zmod3_mul_ne_zero hb bc
    · change A.a * B.b + A.b * B.d ≠ 0; rw [ha, zero_mul, zero_add]; exact zmod3_mul_ne_zero hb bd
    · change A.c * B.a + A.d * B.c ≠ 0; rw [hd, zero_mul, add_zero]; exact zmod3_mul_ne_zero hc ba
    · change A.c * B.b + A.d * B.d ≠ 0; rw [hd, zero_mul, add_zero]; exact zmod3_mul_ne_zero hc bb

lemma isLinAnti_mul_linAut {A B : Mat2} (hA : IsLinAnti A) (hB : IsLinAut B) :
    IsLinAnti (A * B) := by
  rcases hA with ⟨aa, ab, ac, ad, adet⟩
  have hdet : (A * B).det ≠ 0 := by rw [det_mul]; exact zmod3_mul_ne_zero adet (isLinAut_det_ne_zero hB)
  rcases hB with ⟨ba, bd, bb, bc⟩ | ⟨ba, bd, bb, bc⟩
  · refine ⟨?_, ?_, ?_, ?_, hdet⟩
    · change A.a * B.a + A.b * B.c ≠ 0; rw [bc, mul_zero, add_zero]; exact zmod3_mul_ne_zero aa ba
    · change A.a * B.b + A.b * B.d ≠ 0; rw [bb, mul_zero, zero_add]; exact zmod3_mul_ne_zero ab bd
    · change A.c * B.a + A.d * B.c ≠ 0; rw [bc, mul_zero, add_zero]; exact zmod3_mul_ne_zero ac ba
    · change A.c * B.b + A.d * B.d ≠ 0; rw [bb, mul_zero, zero_add]; exact zmod3_mul_ne_zero ad bd
  · refine ⟨?_, ?_, ?_, ?_, hdet⟩
    · change A.a * B.a + A.b * B.c ≠ 0; rw [ba, mul_zero, zero_add]; exact zmod3_mul_ne_zero ab bc
    · change A.a * B.b + A.b * B.d ≠ 0; rw [bd, mul_zero, add_zero]; exact zmod3_mul_ne_zero aa bb
    · change A.c * B.a + A.d * B.c ≠ 0; rw [ba, mul_zero, zero_add]; exact zmod3_mul_ne_zero ad bc
    · change A.c * B.b + A.d * B.d ≠ 0; rw [bd, mul_zero, add_zero]; exact zmod3_mul_ne_zero ac bb

lemma isLinAnti_mul_linAnti {A B : Mat2} (hA : IsLinAnti A) (hB : IsLinAnti B) :
    IsLinAut (A * B) := by
  have h1 : ∀ u v : Vec2, rook3Z.Adj ((A * B).apply u) ((A * B).apply v) ↔ rook3Z.Adj u v := by
    intro u v
    rw [apply_mul, apply_mul, isLinAnti_swaps_rook3Z hA, isLinAnti_swaps_rook3Z hB]
    have hinj := apply_inj_of_det_ne_zero hB.2.2.2.2
    by_cases huv : u = v
    · subst huv; simp [rook3Z]
    · simp [hinj.eq_iff, huv]
  have h10 := (h1 (0, 0) (1, 0)).mpr (by decide)
  have h01 := (h1 (0, 0) (0, 1)).mpr (by decide)
  have hz : (A * B).apply (0, 0) = (0, 0) := by simp [apply]
  rw [hz] at h10 h01
  have h10' : (A * B).apply (1, 0) = ((A * B).a, (A * B).c) := by simp [apply]
  have h01' : (A * B).apply (0, 1) = ((A * B).b, (A * B).d) := by simp [apply]
  rw [h10'] at h10
  rw [h01'] at h01
  have hdet : (A * B).det ≠ 0 := by
    rw [det_mul]; exact zmod3_mul_ne_zero hA.2.2.2.2 hB.2.2.2.2
  simp only [rook3Z, ne_eq, Prod.mk.injEq, not_and] at h10 h01
  rcases h10 with ⟨h10ne, h10z | h10z⟩ <;> rcases h01 with ⟨h01ne, h01z | h01z⟩
  · exfalso; exact hdet (by dsimp [det]; rw [← h10z, ← h01z]; ring)
  · right
    refine ⟨h10z.symm, h01z.symm, ?_, ?_⟩
    · intro hb; exact h01ne hb.symm h01z
    · intro hc; exact h10ne h10z hc.symm
  · left
    refine ⟨?_, ?_, h01z.symm, h10z.symm⟩
    · intro ha; exact h10ne ha.symm h10z
    · intro hd; exact h01ne h01z hd.symm
  · exfalso; exact hdet (by dsimp [det]; rw [← h10z, ← h01z]; ring)

lemma isLinAnti_lRef : IsLinAnti lRef := by decide

end Mat2

/-- Exact cardinalities `|GL(2, 3)| = 48`, `|linAut| = 8`, `|linAnti| = 8`. -/
theorem card_gl23_linAut_linAnti :
    (Finset.univ.filter fun M : Mat2 => M.det ≠ 0).card = 48 ∧
    (Finset.univ.filter fun M : Mat2 => M.IsLinAut).card = 8 ∧
    (Finset.univ.filter fun M : Mat2 => M.IsLinAnti).card = 8 := by
  decide

/-- **Order / Determinant Profile of `linAnti` (Zero Involutions):**
Among the `8` elements of `linAnti`, exact `4` have `det = 1` (all order `4`: `M² ≠ I, M⁴ = I`),
exact `4` have `det = 2` (all order `8`: `M² ≠ I, M⁴ ≠ I, M⁸ = I`), and **none is an involution**
(`∀ M, IsLinAnti M → M * M ≠ 1`). -/
theorem linAnti_order_det_profile :
    (Finset.univ.filter fun M : Mat2 => M.IsLinAnti ∧ M.det = 1).card = 4 ∧
    (Finset.univ.filter fun M : Mat2 => M.IsLinAnti ∧ M.det = 2).card = 4 ∧
    (∀ M : Mat2, M.IsLinAnti → M * M ≠ 1) ∧
    (∀ M : Mat2, M.IsLinAnti → M.det = 1 → (M * M) * (M * M) = 1) ∧
    (∀ M : Mat2, M.IsLinAnti → M.det = 2 →
      (M * M) * (M * M) ≠ 1 ∧ ((M * M) * (M * M)) * ((M * M) * (M * M)) = 1) := by
  decide

/-- `linAut` acts transitively on `linAnti` on the left (and on the right). -/
theorem linAut_transitive_on_linAnti :
    (∀ L₁ L₂ : Mat2, L₁.IsLinAnti → L₂.IsLinAnti → ∃ G : Mat2, G.IsLinAut ∧ G * L₁ = L₂) ∧
    (∀ L₁ L₂ : Mat2, L₁.IsLinAnti → L₂.IsLinAnti → ∃ G : Mat2, G.IsLinAut ∧ L₁ * G = L₂) := by
  constructor
  · intro L₁ L₂ h1 h2
    refine ⟨L₂ * L₁.inv, Mat2.isLinAnti_mul_linAnti h2 (Mat2.isLinAnti_inv h1), ?_⟩
    rw [Mat2.mul_assoc, Mat2.inv_mul_of_det_ne_zero h1.2.2.2.2, Mat2.mul_one]
  · intro L₁ L₂ h1 h2
    refine ⟨L₁.inv * L₂, Mat2.isLinAnti_mul_linAnti (Mat2.isLinAnti_inv h1) h2, ?_⟩
    rw [← Mat2.mul_assoc, Mat2.mul_inv_of_det_ne_zero h1.2.2.2.2, Mat2.one_mul]

/-- **Key Spectral / Determinant Rigidity Lemma on `linAut ∩ SL(2, 3)`:**
The identity `1` is the **unique** matrix `M ∈ linAut` with `det(M) = 1` and `det(M - 1) = 0`. -/
theorem linAut_sl2_det_sub_one_eq_zero {M : Mat2}
    (hAut : M.IsLinAut) (hdet : M.det = 1) (hsub : (M - 1).det = 0) :
    M = 1 := by
  revert M hAut hdet hsub
  decide

/-- An anti-automorphism of `L₂(3)` is a permutation `P` of `Vec2` mapping edges to non-edges
and distinct non-edges to edges (equivalently an isomorphism `rook3Z ≃g rook3Zᶜ`). -/
def IsAntiAut (P : Equiv.Perm Vec2) : Prop :=
  ∀ u v : Vec2, rook3Z.Adj (P u) (P v) ↔ u ≠ v ∧ ¬ rook3Z.Adj u v

/-- Explicit affine map `v ↦ M v + t` as a permutation of `Vec2` when `M.det ≠ 0`. -/
def affinePerm (M : Mat2) (hM : M.det ≠ 0) (t : Vec2) : Equiv.Perm Vec2 where
  toFun v := M.apply v + t
  invFun w := M.inv.apply (w - t)
  left_inv v := by
    dsimp only
    rw [add_sub_cancel_right, ← Mat2.apply_mul, Mat2.inv_mul_of_det_ne_zero hM, Mat2.apply_one]
  right_inv w := by
    dsimp only
    rw [← Mat2.apply_mul, Mat2.mul_inv_of_det_ne_zero hM, Mat2.apply_one, sub_add_cancel]

private lemma affinePerm_eq_iff {M₁ M₂ : Mat2} (t₁ t₂ : Vec2) :
    (∀ v : Vec2, M₁.apply v + t₁ = M₂.apply v + t₂) ↔ M₁ = M₂ ∧ t₁ = t₂ := by
  constructor
  · intro h
    have ht : t₁ = t₂ := by
      have h0 := h (0, 0)
      simpa [Mat2.apply] using h0
    subst ht
    have h10' : M₁.apply (1, 0) = M₂.apply (1, 0) := add_right_cancel (h (1, 0))
    have h01' : M₁.apply (0, 1) = M₂.apply (0, 1) := add_right_cancel (h (0, 1))
    refine ⟨?_, rfl⟩
    ext
    · simpa [Mat2.apply] using congrArg Prod.fst h10'
    · simpa [Mat2.apply] using congrArg Prod.fst h01'
    · simpa [Mat2.apply] using congrArg Prod.snd h10'
    · simpa [Mat2.apply] using congrArg Prod.snd h01'
  · rintro ⟨rfl, rfl⟩ _; rfl

/-- **Exact Affine Classification of `Aut(L₂(3))` (`|Aut(L₂(3))| = 8 × 9 = 72`):**
Every automorphism `φ : rook3Z ≃g rook3Z` has a unique affine representation `v ↦ M v + t`
with `M ∈ linAut` and `t ∈ 𝔽₃²`. -/
theorem rook3Z_aut_affine (φ : rook3Z ≃g rook3Z) :
    ∃! p : Mat2 × Vec2, p.1.IsLinAut ∧ ∀ v : Vec2, φ v = p.1.apply v + p.2 := by
  let t : Vec2 := φ (0, 0)
  let ψ : Vec2 → Vec2 := fun v => φ v - t
  have hψ_inj : Function.Injective ψ := fun u v h => φ.injective (sub_left_inj.mp h)
  have hψ_adj : ∀ u v : Vec2, rook3Z.Adj (ψ u) (ψ v) ↔ rook3Z.Adj u v := by
    intro u v
    have htr : ∀ x y : Vec2, rook3Z.Adj (x - t) (y - t) ↔ rook3Z.Adj x y := fun x y => by
      rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩; rcases t with ⟨t₁, t₂⟩
      simp [rook3Z, sub_left_inj]
    exact (htr (φ u) (φ v)).trans φ.map_rel_iff
  have hψ0 : ψ (0, 0) = (0, 0) := sub_self t
  have hnb0 : ∀ w : Vec2, rook3Z.Adj (0, 0) w ↔
      w = (1, 0) ∨ w = (2, 0) ∨ w = (0, 1) ∨ w = (0, 2) := by decide
  have he1_adj : rook3Z.Adj (0, 0) (ψ (1, 0)) := by
    rw [← hψ0, hψ_adj]; decide
  have he2_adj : rook3Z.Adj (0, 0) (ψ (0, 1)) := by
    rw [← hψ0, hψ_adj]; decide
  have he12_nadj : ¬ rook3Z.Adj (ψ (1, 0)) (ψ (0, 1)) := by
    rw [hψ_adj]; decide
  have hcn_line : ∀ w z : Vec2, rook3Z.Adj (0, 0) w → rook3Z.Adj (0, 0) z → rook3Z.Adj w z →
      z = -w := by decide
  have hψ20 : ψ (2, 0) = - ψ (1, 0) :=
    hcn_line (ψ (1, 0)) (ψ (2, 0)) he1_adj
      (by rw [← hψ0, hψ_adj]; decide) (by rw [hψ_adj]; decide)
  have hψ02 : ψ (0, 2) = - ψ (0, 1) :=
    hcn_line (ψ (0, 1)) (ψ (0, 2)) he2_adj
      (by rw [← hψ0, hψ_adj]; decide) (by rw [hψ_adj]; decide)
  have hcn_perp : ∀ w₁ w₂ z : Vec2, rook3Z.Adj (0, 0) w₁ → rook3Z.Adj (0, 0) w₂ →
      ¬ rook3Z.Adj w₁ w₂ → w₁ ≠ w₂ → z ≠ (0, 0) → rook3Z.Adj w₁ z → rook3Z.Adj w₂ z →
      z = w₁ + w₂ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    revert a b c d e f
    decide
  have hr0_aux : ∀ r : ZMod 3, r ≠ 0 → rook3Z.Adj (0, 0) (r, 0) := by decide
  have hc0_aux : ∀ c : ZMod 3, c ≠ 0 → rook3Z.Adj (0, 0) (0, c) := by decide
  have hna_aux : ∀ r c : ZMod 3, r ≠ 0 → c ≠ 0 → ¬ rook3Z.Adj (r, 0) (0, c) := by decide
  have hne_aux : ∀ r c : ZMod 3, r ≠ 0 → c ≠ 0 → ((r, 0) : Vec2) ≠ (0, c) := by decide
  have hz0_aux : ∀ r c : ZMod 3, r ≠ 0 → c ≠ 0 → ((r, c) : Vec2) ≠ (0, 0) := by decide
  have ha1_aux : ∀ r c : ZMod 3, r ≠ 0 → c ≠ 0 → rook3Z.Adj (r, 0) (r, c) := by decide
  have ha2_aux : ∀ r c : ZMod 3, r ≠ 0 → c ≠ 0 → rook3Z.Adj (0, c) (r, c) := by decide
  have hψ_add : ∀ r c : ZMod 3, r ≠ 0 → c ≠ 0 → ψ (r, c) = ψ (r, 0) + ψ (0, c) := by
    intro r c hr hc
    exact hcn_perp _ _ _
      (by rw [← hψ0, hψ_adj]; exact hr0_aux r hr)
      (by rw [← hψ0, hψ_adj]; exact hc0_aux c hc)
      (by rw [hψ_adj]; exact hna_aux r c hr hc)
      (fun h => hne_aux r c hr hc (hψ_inj h))
      (fun h => hz0_aux r c hr hc (hψ_inj (h.trans hψ0.symm)))
      (by rw [hψ_adj]; exact ha1_aux r c hr hc)
      (by rw [hψ_adj]; exact ha2_aux r c hr hc)
  let M : Mat2 := ⟨(ψ (1, 0)).1, (ψ (0, 1)).1, (ψ (1, 0)).2, (ψ (0, 1)).2⟩
  have hM_aut : M.IsLinAut := by
    have h1 := (hnb0 _).mp he1_adj
    have h2 := (hnb0 _).mp he2_adj
    rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2
    all_goals first
      | (exfalso; rw [h1, h2] at he12_nadj; exact he12_nadj (by decide))
      | (exfalso; exact (by decide : ((1 : ZMod 3), (0 : ZMod 3)) ≠ (0, 1)) (hψ_inj (h1.trans h2.symm)))
      | (dsimp [M, Mat2.IsLinAut]; rw [h1, h2]; decide)
  have h2neg : ∀ x : ZMod 3, x * 2 = -x := by decide
  have hψ_eq : ∀ v : Vec2, ψ v = M.apply v := by
    rintro ⟨r, c⟩
    fin_cases r <;> fin_cases c
    · change ψ (0, 0) = M.apply (0, 0); rw [hψ0]; ext <;> simp [Mat2.apply]
    · change ψ (0, 1) = M.apply (0, 1); ext <;> simp [M, Mat2.apply]
    · change ψ (0, 2) = M.apply (0, 2); rw [hψ02]; ext <;> simp [M, Mat2.apply, h2neg]
    · change ψ (1, 0) = M.apply (1, 0); ext <;> simp [M, Mat2.apply]
    · change ψ (1, 1) = M.apply (1, 1); rw [hψ_add 1 1 (by decide) (by decide)]
      ext <;> simp [M, Mat2.apply]
    · change ψ (1, 2) = M.apply (1, 2); rw [hψ_add 1 2 (by decide) (by decide), hψ02]
      ext <;> simp [M, Mat2.apply, h2neg]
    · change ψ (2, 0) = M.apply (2, 0); rw [hψ20]; ext <;> simp [M, Mat2.apply, h2neg]
    · change ψ (2, 1) = M.apply (2, 1); rw [hψ_add 2 1 (by decide) (by decide), hψ20]
      ext <;> simp [M, Mat2.apply, h2neg]
    · change ψ (2, 2) = M.apply (2, 2); rw [hψ_add 2 2 (by decide) (by decide), hψ20, hψ02]
      ext <;> simp [M, Mat2.apply, h2neg]
  refine ⟨(M, t), ⟨hM_aut, fun v => by rw [← hψ_eq v]; exact (sub_add_cancel (φ v) t).symm⟩, ?_⟩
  rintro ⟨M', t'⟩ ⟨_, hEq⟩
  have hall : ∀ v : Vec2, M'.apply v + t' = M.apply v + t := fun v => by
    rw [← hEq v, ← hψ_eq v, sub_add_cancel]
  obtain ⟨rfl, rfl⟩ := (affinePerm_eq_iff t' t).mp hall
  rfl

/-- **Exact Affine Classification of `AntiAut(L₂(3))` (`|AntiAut(L₂(3))| = 8 × 9 = 72`):**
A permutation `P` of `𝔽₃²` is an anti-automorphism of `L₂(3)` if and only if there is a unique
`(L, t)` with `L ∈ linAnti` and `t ∈ 𝔽₃²` such that `∀ v, P v = L v + t`. -/
theorem rook3Z_antiAut_affine (P : Equiv.Perm Vec2) :
    IsAntiAut P ↔ ∃! p : Mat2 × Vec2, p.1.IsLinAnti ∧ ∀ v : Vec2, P v = p.1.apply v + p.2 := by
  constructor
  · intro hP
    let eRef : Equiv.Perm Vec2 := affinePerm Mat2.lRef Mat2.isLinAnti_lRef.2.2.2.2 (0, 0)
    have heRef_apply : ∀ v, eRef v = Mat2.lRef.apply v := fun v => by simp [eRef, affinePerm]
    have heRef_anti : IsAntiAut eRef := fun u v => by
      rw [heRef_apply, heRef_apply]
      exact Mat2.isLinAnti_swaps_rook3Z Mat2.isLinAnti_lRef u v
    let φ : rook3Z ≃g rook3Z :=
      { toEquiv := P.trans eRef.symm
        map_rel_iff' := by
          intro u v
          have h1 : rook3Z.Adj (eRef (eRef.symm (P u))) (eRef (eRef.symm (P v))) ↔
              eRef.symm (P u) ≠ eRef.symm (P v) ∧ ¬ rook3Z.Adj (eRef.symm (P u)) (eRef.symm (P v)) :=
            heRef_anti _ _
          simp only [Equiv.apply_symm_apply] at h1
          have h2 := hP u v
          have hne_iff : eRef.symm (P u) ≠ eRef.symm (P v) ↔ u ≠ v := by
            simp [eRef.symm.injective.eq_iff, P.injective.eq_iff]
          change rook3Z.Adj (eRef.symm (P u)) (eRef.symm (P v)) ↔ rook3Z.Adj u v
          by_cases huv : u = v
          · subst huv; simp [rook3Z]
          · have hne' : eRef.symm (P u) ≠ eRef.symm (P v) := hne_iff.mpr huv
            tauto }
    obtain ⟨⟨M, s⟩, ⟨hM_aut, hφ_eq⟩, _⟩ := rook3Z_aut_affine φ
    let L : Mat2 := Mat2.lRef * M
    let t : Vec2 := Mat2.lRef.apply s
    have hL_anti : L.IsLinAnti := Mat2.isLinAnti_mul_linAut Mat2.isLinAnti_lRef hM_aut
    have hP_eq : ∀ v : Vec2, P v = L.apply v + t := by
      intro v
      have h1 : eRef (φ v) = P v := by simp [φ]
      rw [← h1, heRef_apply, hφ_eq v, Mat2.apply_add, Mat2.apply_mul]
    refine ⟨(L, t), ⟨hL_anti, hP_eq⟩, ?_⟩
    rintro ⟨L', t'⟩ ⟨_, hEq'⟩
    have hall : ∀ v : Vec2, L'.apply v + t' = L.apply v + t := fun v => by
      rw [← hEq' v, hP_eq v]
    obtain ⟨rfl, rfl⟩ := (affinePerm_eq_iff t' t).mp hall
    rfl
  · rintro ⟨⟨L, t⟩, ⟨hL_anti, hP_eq⟩, _⟩ u v
    rw [hP_eq u, hP_eq v]
    have htr : ∀ x y : Vec2, rook3Z.Adj (x + t) (y + t) ↔ rook3Z.Adj x y := fun x y => by
      rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩; rcases t with ⟨t₁, t₂⟩
      simp [rook3Z, add_left_inj]
    rw [htr]
    exact Mat2.isLinAnti_swaps_rook3Z hL_anti u v

/-- **Exact `9 × 9` Matrix Identity `A₀ P + P A₀ + P = J₉` for ALL `72` Elements of `AntiAut(L₂(3))`:**
For every `P` with `IsAntiAut P` and every `u, v ∈ 𝔽₃²`, exactly one of `u ~ P v`, `P⁻¹ u ~ v`,
or `u = P v` holds. -/
theorem antiAut_matrix_identity {P : Equiv.Perm Vec2} (hP : IsAntiAut P) (u v : Vec2) :
    (if rook3Z.Adj u (P v) then (1 : ℕ) else 0) +
      (if rook3Z.Adj (P.symm u) v then 1 else 0) +
      (if u = P v then 1 else 0) = 1 := by
  by_cases huv : u = P v
  · subst huv
    simp
  · have hne : P.symm u ≠ v := fun h => huv (by rw [← h, P.apply_symm_apply])
    have hswap : rook3Z.Adj u (P v) ↔ ¬ rook3Z.Adj (P.symm u) v := by
      have h := hP (P.symm u) v
      rw [P.apply_symm_apply] at h
      exact h.trans ⟨fun h' => h'.2, fun h' => ⟨hne, h'⟩⟩
    by_cases hadj : rook3Z.Adj (P.symm u) v
    · have hna : ¬ rook3Z.Adj u (P v) := fun h => hswap.mp h hadj
      simp [huv, hadj, hna]
    · have ha : rook3Z.Adj u (P v) := hswap.mpr hadj
      simp [huv, hadj, ha]

/-! ### Section 2: Ramsey `R(3, 3) = 6` and Abstract Pure-`AntiAut` Obstruction (`k ≥ 7`) -/

/-- **Ramsey Theorem `R(3, 3) = 6`:** Every symmetric 2-coloring of the edges of `K₆` contains a
monochromatic triangle. -/
theorem ramsey_3_3 (c : Fin 6 → Fin 6 → Bool) (_hsym : ∀ x y : Fin 6, c x y = c y x) :
    ∃ a b d : Fin 6, a ≠ b ∧ b ≠ d ∧ a ≠ d ∧ c a b = c b d ∧ c b d = c a d := by
  let S : Finset (Fin 6) := Finset.univ.erase 0
  let S0 : Finset (Fin 6) := S.filter fun x => c 0 x = false
  let S1 : Finset (Fin 6) := S.filter fun x => c 0 x = true
  have hS_card : S.card = 5 := by decide
  have hpart : S0.card + S1.card = 5 := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => c 0 x = false)
    have hS1_eq : S.filter (fun x => ¬ c 0 x = false) = S1 := by
      ext x; simp [S1]
    rw [hS1_eq, hS_card] at h
    exact h
  have hpick : ∀ col : Bool, (S.filter fun x => c 0 x = col).card ≥ 3 →
      ∃ a b d : Fin 6, a ≠ b ∧ b ≠ d ∧ a ≠ d ∧ c a b = c b d ∧ c b d = c a d := by
    intro col hge
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
    obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := Finset.card_eq_three.mp hTcard
    have hmem : ∀ u : Fin 6, u ∈ T → u ≠ 0 ∧ c 0 u = col := by
      intro u hu
      have hm := hTsub hu
      simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hm
      exact hm
    have hx := hmem x (by rw [hTeq]; simp)
    have hy := hmem y (by rw [hTeq]; simp)
    have hz := hmem z (by rw [hTeq]; simp)
    by_cases h1 : c x y = col
    · exact ⟨0, x, y, hx.1.symm, hxy, hy.1.symm, by rw [hx.2, h1], by rw [h1, hy.2]⟩
    by_cases h2 : c y z = col
    · exact ⟨0, y, z, hy.1.symm, hyz, hz.1.symm, by rw [hy.2, h2], by rw [h2, hz.2]⟩
    by_cases h3 : c x z = col
    · exact ⟨0, x, z, hx.1.symm, hxz, hz.1.symm, by rw [hx.2, h3], by rw [h3, hz.2]⟩
    have hb : ∀ k u v : Bool, u ≠ k → v ≠ k → u = v := by decide
    exact ⟨x, y, z, hxy, hyz, hxz, hb col _ _ h1 h2, hb col _ _ h2 h3⟩
  by_cases h0 : S0.card ≥ 3
  · exact hpick false h0
  · exact hpick true (by change S1.card ≥ 3; omega)

/-- **Disjoint Affine Maps Force Singular Difference (`det(M₁ - M₂) = 0`):**
If `M₁ v + s₁ ≠ M₂ v + s₂` for every `v ∈ 𝔽₃²`, then `(M₁ - M₂).det = 0`. -/
theorem affine_disjoint_forces_det_zero {M₁ M₂ : Mat2} {s₁ s₂ : Vec2}
    (hdisj : ∀ v : Vec2, M₁.apply v + s₁ ≠ M₂.apply v + s₂) :
    (M₁ - M₂).det = 0 := by
  by_contra hne
  let v : Vec2 := (M₁ - M₂).inv.apply (s₂ - s₁)
  have hv : (M₁ - M₂).apply v = s₂ - s₁ := by
    dsimp only [v]
    rw [← Mat2.apply_mul, Mat2.mul_inv_of_det_ne_zero hne, Mat2.apply_one]
  rw [Mat2.apply_sub] at hv
  have heq : M₁.apply v + s₁ = M₂.apply v + s₂ := by
    have h1 : (M₁.apply v).1 - (M₂.apply v).1 = s₂.1 - s₁.1 := congrArg Prod.fst hv
    have h2 : (M₁.apply v).2 - (M₂.apply v).2 = s₂.2 - s₁.2 := congrArg Prod.snd hv
    apply Prod.ext
    · change (M₁.apply v).1 + s₁.1 = (M₂.apply v).1 + s₂.1; linear_combination h1
    · change (M₁.apply v).2 + s₁.2 = (M₂.apply v).2 + s₂.2; linear_combination h2
  exact hdisj v heq

/-- **Abstract Pure-`AntiAut` Obstruction (`k ≥ 7`):**
For any `k ≥ 7`, there exists NO `k × k` family of `AntiAut(L₂(3))` permutations
`P : Fin k → Fin k → Equiv.Perm Vec2` satisfying `P b a = (P a b)⁻¹` and pairwise disjointness
`∀ c ≠ d` (both distinct from `a, b`), `∀ v, P a c (P c b v) ≠ P a d (P d b v)`. -/
theorem no_pure_antiAut_l23_family {k : ℕ} (hk : 7 ≤ k)
    (P : Fin k → Fin k → Equiv.Perm Vec2)
    (hAnti : ∀ a b : Fin k, a ≠ b → IsAntiAut (P a b))
    (hSym : ∀ a b : Fin k, a ≠ b → P b a = (P a b)⁻¹)
    (hDisj : ∀ a b c d : Fin k, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c ≠ d →
      ∀ v : Vec2, P a c (P c b v) ≠ P a d (P d b v)) :
    False := by
  have hAff : ∀ a b : Fin k, a ≠ b →
      ∃ p : Mat2 × Vec2, p.1.IsLinAnti ∧ ∀ v : Vec2, P a b v = p.1.apply v + p.2 := fun a b hab =>
    ((rook3Z_antiAut_affine (P a b)).mp (hAnti a b hab)).exists
  let L : Fin k → Fin k → Mat2 := fun a b =>
    if h : a ≠ b then (hAff a b h).choose.1 else 1
  let tv : Fin k → Fin k → Vec2 := fun a b =>
    if h : a ≠ b then (hAff a b h).choose.2 else (0, 0)
  have hL_anti : ∀ {a b : Fin k}, a ≠ b → (L a b).IsLinAnti := fun {a b} hab => by
    have hL_eq : L a b = (hAff a b hab).choose.1 := dite_eq_left_of_eq_true (eq_true hab)
    rw [hL_eq]
    exact (hAff a b hab).choose_spec.1
  have hP_aff : ∀ {a b : Fin k}, a ≠ b → ∀ v : Vec2, P a b v = (L a b).apply v + tv a b :=
    fun {a b} hab v => by
      have hL_eq : L a b = (hAff a b hab).choose.1 := dite_eq_left_of_eq_true (eq_true hab)
      have ht_eq : tv a b = (hAff a b hab).choose.2 := dite_eq_left_of_eq_true (eq_true hab)
      rw [hL_eq, ht_eq]
      exact (hAff a b hab).choose_spec.2 v
  have hL_inv : ∀ {a b : Fin k}, a ≠ b → L b a = (L a b).inv := fun {a b} hab => by
    have hba := hSym a b hab
    have h1 : ∀ v : Vec2, ((L b a) * (L a b)).apply v + ((L b a).apply (tv a b) + tv b a) =
        (1 : Mat2).apply v + (0, 0) := by
      intro v
      have hcomp : P b a (P a b v) = v := by
        rw [hba]; exact (P a b).symm_apply_apply v
      rw [Mat2.apply_mul, ← add_assoc, ← Mat2.apply_add, ← hP_aff hab v, ← hP_aff hab.symm,
        hcomp, Mat2.apply_one]
      exact Prod.ext (add_zero v.1).symm (add_zero v.2).symm
    have heq := ((affinePerm_eq_iff _ _).mp h1).1
    calc L b a = L b a * 1 := (Mat2.mul_one _).symm
      _ = L b a * (L a b * (L a b).inv) := by
          rw [Mat2.mul_inv_of_det_ne_zero (hL_anti hab).2.2.2.2]
      _ = (L b a * L a b) * (L a b).inv := (Mat2.mul_assoc _ _ _).symm
      _ = 1 * (L a b).inv := by rw [heq]
      _ = (L a b).inv := Mat2.one_mul _
  -- Base index `z0 = 0 : Fin k` and explicit gauge matrices `g a = lRef.inv * L z0 a ∈ linAut`
  let z0 : Fin k := ⟨0, by omega⟩
  let g : Fin k → Mat2 := fun a =>
    if a = z0 then 1 else Mat2.lRef.inv * L z0 a
  have hg_aut : ∀ a : Fin k, (g a).IsLinAut := fun a => by
    by_cases ha : a = z0
    · have : g a = 1 := by dsimp only [g]; simp only [ha, ↓reduceIte]
      rw [this]; decide
    · have : g a = Mat2.lRef.inv * L z0 a := by dsimp only [g]; simp only [ha, ↓reduceIte]
      rw [this]
      exact Mat2.isLinAnti_mul_linAnti (Mat2.isLinAnti_inv Mat2.isLinAnti_lRef)
        (hL_anti (Ne.symm ha))
  let L' : Fin k → Fin k → Mat2 := fun a b => g a * L a b * (g b).inv
  have hL'_anti : ∀ {a b : Fin k}, a ≠ b → (L' a b).IsLinAnti := fun {a b} hab =>
    Mat2.isLinAnti_mul_linAut (Mat2.isLinAut_mul_linAnti (hg_aut a) (hL_anti hab))
      (Mat2.isLinAut_inv (hg_aut b))
  have hL'_inv : ∀ {a b : Fin k}, a ≠ b → L' b a = (L' a b).inv := fun {a b} hab => by
    have hmul : L' b a * L' a b = 1 := by
      dsimp only [L']
      have hLab : L b a * L a b = 1 := by
        rw [hL_inv hab, Mat2.inv_mul_of_det_ne_zero (hL_anti hab).2.2.2.2]
      calc (g b * L b a * (g a).inv) * (g a * L a b * (g b).inv)
          = g b * (L b a * ((g a).inv * g a) * L a b) * (g b).inv := by simp only [Mat2.mul_assoc]
        _ = g b * (L b a * L a b) * (g b).inv := by
            rw [Mat2.inv_mul_of_det_ne_zero (Mat2.isLinAut_det_ne_zero (hg_aut a)), Mat2.mul_one]
        _ = g b * (g b).inv := by rw [hLab, Mat2.mul_one]
        _ = 1 := Mat2.mul_inv_of_det_ne_zero (Mat2.isLinAut_det_ne_zero (hg_aut b))
    calc L' b a = L' b a * 1 := (Mat2.mul_one _).symm
      _ = L' b a * (L' a b * (L' a b).inv) := by
          rw [Mat2.mul_inv_of_det_ne_zero (hL'_anti hab).2.2.2.2]
      _ = (L' b a * L' a b) * (L' a b).inv := (Mat2.mul_assoc _ _ _).symm
      _ = (L' a b).inv := by rw [hmul, Mat2.one_mul]
  have hL'_0 : ∀ {a : Fin k}, a ≠ z0 → L' z0 a = Mat2.lRef := fun {a} ha => by
    have hga : g a = Mat2.lRef.inv * L z0 a := by dsimp only [g]; simp only [ha, ↓reduceIte]
    have hg0 : g z0 = 1 := by dsimp only [g]; simp only [↓reduceIte]
    have hLa_det : (L z0 a).det ≠ 0 := (hL_anti (Ne.symm ha)).2.2.2.2
    have hga_inv : (g a).inv = (L z0 a).inv * Mat2.lRef := by
      have hmul : g a * ((L z0 a).inv * Mat2.lRef) = 1 := by
        rw [hga, Mat2.mul_assoc, ← Mat2.mul_assoc (L z0 a),
          Mat2.mul_inv_of_det_ne_zero hLa_det, Mat2.one_mul,
          Mat2.inv_mul_of_det_ne_zero Mat2.isLinAnti_lRef.2.2.2.2]
      calc (g a).inv = (g a).inv * 1 := (Mat2.mul_one _).symm
        _ = (g a).inv * (g a * ((L z0 a).inv * Mat2.lRef)) := by rw [hmul]
        _ = ((g a).inv * g a) * ((L z0 a).inv * Mat2.lRef) := (Mat2.mul_assoc _ _ _).symm
        _ = (L z0 a).inv * Mat2.lRef := by
            rw [Mat2.inv_mul_of_det_ne_zero (Mat2.isLinAut_det_ne_zero (hg_aut a)), Mat2.one_mul]
    dsimp only [L']
    rw [hg0, Mat2.one_mul, hga_inv, ← Mat2.mul_assoc, Mat2.mul_inv_of_det_ne_zero hLa_det,
      Mat2.one_mul]
  -- Steps 3 & 4: for distinct `a, b, c ≠ z0`, `det(L' a c) = det(L' c b) → L' a c * L' c b = 1`
  have hprod_eq_one : ∀ {a b c : Fin k},
      a ≠ z0 → b ≠ z0 → c ≠ z0 → a ≠ b → c ≠ a → c ≠ b →
      (L' a c).det = (L' c b).det → L' a c * L' c b = 1 := by
    intro a b c ha hb hc hab hca hcb hdet_eq
    have hdisj_c0 : ∀ v : Vec2,
        (L a c * L c b).apply v + ((L a c).apply (tv c b) + tv a c) ≠
        (L a z0 * L z0 b).apply v + ((L a z0).apply (tv z0 b) + tv a z0) := by
      intro v
      have h1 : P a c (P c b v) = (L a c * L c b).apply v + ((L a c).apply (tv c b) + tv a c) := by
        rw [hP_aff hcb v, hP_aff hca.symm, Mat2.apply_add, Mat2.apply_mul, add_assoc]
      have h2 : P a z0 (P z0 b v) =
          (L a z0 * L z0 b).apply v + ((L a z0).apply (tv z0 b) + tv a z0) := by
        rw [hP_aff hb.symm v, hP_aff ha, Mat2.apply_add, Mat2.apply_mul, add_assoc]
      rw [← h1, ← h2]
      exact hDisj a b c z0 hab hca hcb ha.symm hb.symm hc v
    have hdet_raw : (L a c * L c b - L a z0 * L z0 b).det = 0 :=
      affine_disjoint_forces_det_zero hdisj_c0
    have hconj_eq : L' a c * L' c b - 1 = g a * (L a c * L c b - L a z0 * L z0 b) * (g b).inv := by
      have h0term : L' a z0 * L' z0 b = 1 := by
        rw [hL'_inv ha.symm, hL'_0 ha, hL'_0 hb,
          Mat2.inv_mul_of_det_ne_zero Mat2.isLinAnti_lRef.2.2.2.2]
      have h1 : L' a c * L' c b = g a * (L a c * L c b) * (g b).inv := by
        dsimp only [L']
        calc (g a * L a c * (g c).inv) * (g c * L c b * (g b).inv)
            = g a * (L a c * ((g c).inv * g c) * L c b) * (g b).inv := by simp only [Mat2.mul_assoc]
          _ = g a * (L a c * L c b) * (g b).inv := by
              rw [Mat2.inv_mul_of_det_ne_zero (Mat2.isLinAut_det_ne_zero (hg_aut c)), Mat2.mul_one]
      have h2 : L' a z0 * L' z0 b = g a * (L a z0 * L z0 b) * (g b).inv := by
        dsimp only [L']
        calc (g a * L a z0 * (g z0).inv) * (g z0 * L z0 b * (g b).inv)
            = g a * (L a z0 * ((g z0).inv * g z0) * L z0 b) * (g b).inv := by
                simp only [Mat2.mul_assoc]
          _ = g a * (L a z0 * L z0 b) * (g b).inv := by
              rw [Mat2.inv_mul_of_det_ne_zero (Mat2.isLinAut_det_ne_zero (hg_aut z0)), Mat2.mul_one]
      rw [← h0term, h1, h2, Mat2.mul_sub, Mat2.sub_mul]
    have hdet_sub : (L' a c * L' c b - 1).det = 0 := by
      rw [hconj_eq, Mat2.det_mul, Mat2.det_mul, hdet_raw, mul_zero, zero_mul]
    have hM_aut : (L' a c * L' c b).IsLinAut :=
      Mat2.isLinAnti_mul_linAnti (hL'_anti hca.symm) (hL'_anti hcb)
    have hM_det : (L' a c * L' c b).det = 1 := by
      rw [Mat2.det_mul, hdet_eq]
      have hd : (L' c b).det ≠ 0 := (hL'_anti hcb).2.2.2.2
      generalize (L' c b).det = d at hd ⊢
      fin_cases d
      · exact absurd rfl hd
      · decide
      · decide
    exact linAut_sl2_det_sub_one_eq_zero hM_aut hM_det hdet_sub
  -- Step 5: Ramsey `R(3, 3) = 6` on `{1, ..., 6} ⊆ Fin k \ {0}`
  let emb : Fin 6 → Fin k := fun i => ⟨i.val + 1, by omega⟩
  have hemb_inj : Function.Injective emb := fun i j h => by
    have hv := congrArg Fin.val h
    dsimp only [emb] at hv
    exact Fin.ext (by omega)
  have hemb_ne0 : ∀ i : Fin 6, emb i ≠ z0 := fun i h => by
    have hv := congrArg Fin.val h
    dsimp only [emb, z0] at hv
    omega
  let col : Fin 6 → Fin 6 → Bool := fun i j => decide ((L' (emb i) (emb j)).det = 1)
  have hcol_sym : ∀ i j : Fin 6, col i j = col j i := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · dsimp only [col]
      rw [hL'_inv (hemb_inj.ne hij), Mat2.det_inv (hL'_anti (hemb_inj.ne hij)).2.2.2.2]
  obtain ⟨i, j, l, hij, hjl, hil, hc1, hc2⟩ := ramsey_3_3 col hcol_sym
  let a := emb i; let b := emb j; let c := emb l
  have hab : a ≠ b := hemb_inj.ne hij
  have hbc : b ≠ c := hemb_inj.ne hjl
  have hac : a ≠ c := hemb_inj.ne hil
  have hdet_eq_of_col : ∀ {x y u v : Fin 6}, x ≠ y → u ≠ v → col x y = col u v →
      (L' (emb x) (emb y)).det = (L' (emb u) (emb v)).det := by
    intro x y u v hxy huv hceq
    have h1 : (L' (emb x) (emb y)).det ≠ 0 := (hL'_anti (hemb_inj.ne hxy)).2.2.2.2
    have h2 : (L' (emb u) (emb v)).det ≠ 0 := (hL'_anti (hemb_inj.ne huv)).2.2.2.2
    dsimp only [col] at hceq
    generalize (L' (emb x) (emb y)).det = d₁ at h1 hceq ⊢
    generalize (L' (emb u) (emb v)).det = d₂ at h2 hceq ⊢
    fin_cases d₁ <;> fin_cases d₂ <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl | (exfalso; revert hceq; decide)
  have hdet_ab_bc : (L' a b).det = (L' b c).det := hdet_eq_of_col hij hjl hc1
  have hdet_bc_ca : (L' b c).det = (L' c a).det :=
    hdet_eq_of_col hjl hil.symm (by rw [hc2, hcol_sym])
  have hdet_ca_ab : (L' c a).det = (L' a b).det := hdet_bc_ca.symm.trans hdet_ab_bc.symm
  have hXY : L' a b * L' b c = 1 :=
    hprod_eq_one (hemb_ne0 i) (hemb_ne0 l) (hemb_ne0 j) hac hab.symm hbc hdet_ab_bc
  have hYZ : L' b c * L' c a = 1 :=
    hprod_eq_one (hemb_ne0 j) (hemb_ne0 i) (hemb_ne0 l) hab.symm hbc.symm hac.symm hdet_bc_ca
  have hZX : L' c a * L' a b = 1 :=
    hprod_eq_one (hemb_ne0 l) (hemb_ne0 j) (hemb_ne0 i) hbc.symm hac hab hdet_ca_ab
  have hXZ : L' a b = L' c a := by
    calc L' a b = L' a b * 1 := (Mat2.mul_one _).symm
      _ = L' a b * (L' b c * L' c a) := by rw [hYZ]
      _ = (L' a b * L' b c) * L' c a := (Mat2.mul_assoc _ _ _).symm
      _ = L' c a := by rw [hXY, Mat2.one_mul]
  have hsq : L' a b * L' a b = 1 := by
    calc L' a b * L' a b = L' c a * L' a b := by rw [hXZ]
      _ = 1 := hZX
  exact linAnti_order_det_profile.2.2.1 (L' a b) (hL'_anti hab) hsq

/-! ### Section 3: Conway-99 Graph-Level Corollaries (`≤ J₉`, Zero Symmetry Assumed) -/

section Conway99Corollaries

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Coordinate-free predicate stating that the canonical tight-subgraph bijection `H_b → H_a`
between two disjoint induced `L₂(3)` subgraphs `H_a, H_b` of a Conway-99 graph `G` is an
anti-automorphism (`x ~ y ↔ anchor(x) ≁ anchor(y)` for all distinct `x, y ∈ H_b`). -/
def IsAntiAutMatching (hG : IsConway99 G) {Ha Hb : Finset V}
    (hHa : IsInducedL23 G Ha) (_hHb : IsInducedL23 G Hb) : Prop :=
  ∀ x ∈ Hb, ∀ y ∈ Hb, x ≠ y →
    (G.Adj (cellAnchor hG hHa x) (cellAnchor hG hHa y) ↔ ¬ G.Adj x y)

/-- Canonical tight-subgraph bijection `↥(Hb : Set V) ≃ ↥(Ha : Set V)` induced by `cellAnchor`
between two disjoint induced `L₂(3)` subgraphs of a Conway-99 graph. -/
noncomputable def tightBijection (hG : IsConway99 G) {Ha Hb : Finset V}
    (hHa : IsInducedL23 G Ha) (hHb : IsInducedL23 G Hb) (hDisj : Disjoint Ha Hb) :
    ↥(Hb : Set V) ≃ ↥(Ha : Set V) where
  toFun v := ⟨cellAnchor hG hHa v.1, cellAnchor_mem hG hHa (Finset.disjoint_right.mp hDisj v.2)⟩
  invFun u := ⟨cellAnchor hG hHb u.1, cellAnchor_mem hG hHb (Finset.disjoint_left.mp hDisj u.2)⟩
  left_inv v := by
    apply Subtype.ext
    have hv_not_Ha : v.1 ∉ Ha := Finset.disjoint_right.mp hDisj v.2
    have hu_in_Ha : cellAnchor hG hHa v.1 ∈ Ha := cellAnchor_mem hG hHa hv_not_Ha
    have hu_not_Hb : cellAnchor hG hHa v.1 ∉ Hb := Finset.disjoint_left.mp hDisj hu_in_Ha
    exact cellAnchor_eq_of_adj hG hHb hu_not_Hb v.2 (cellAnchor_adj hG hHa hv_not_Ha).symm
  right_inv u := by
    apply Subtype.ext
    have hu_not_Hb : u.1 ∉ Hb := Finset.disjoint_left.mp hDisj u.2
    have hv_in_Hb : cellAnchor hG hHb u.1 ∈ Hb := cellAnchor_mem hG hHb hu_not_Hb
    have hv_not_Ha : cellAnchor hG hHb u.1 ∉ Ha := Finset.disjoint_right.mp hDisj hv_in_Hb
    exact cellAnchor_eq_of_adj hG hHa hv_not_Ha u.2 (cellAnchor_adj hG hHb hu_not_Hb).symm

/-- **Conway-99 Off-Diagonal `≤ J₉` Disjointness Theorem:**
In ANY Conway-99 graph `G` with pairwise disjoint induced `L₂(3)` subgraphs `H : Fin k → Finset V`
whose tight-subgraph matching between `H a` and `H b` (`a ≠ b`) is an anti-automorphism, for any
distinct `c, d ∈ Fin k \ {a, b}` and any `v ∈ H b`, the two composition images
`P_{ac}(P_{cb} v)` and `P_{ad}(P_{db} v)` in `H a` are distinct (equivalently
`∑_{c ≠ a, b} P_{ac} P_{cb} ≤ J₉`). -/
theorem conway99_disjoint_l23_antiAut_disjoint_products (hG : IsConway99 G) {k : ℕ}
    (H : Fin k → Finset V)
    (hL23 : ∀ a : Fin k, IsInducedL23 G (H a))
    (hDisj : ∀ a b : Fin k, a ≠ b → Disjoint (H a) (H b))
    {a b c d : Fin k} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) (hcd : c ≠ d)
    (hAnti_ab : IsAntiAutMatching hG (hL23 a) (hL23 b))
    {v : V} (hv : v ∈ H b) :
    cellAnchor hG (hL23 a) (cellAnchor hG (hL23 c) v) ≠
      cellAnchor hG (hL23 a) (cellAnchor hG (hL23 d) v) := by
  intro heq
  let wc := cellAnchor hG (hL23 c) v
  let wd := cellAnchor hG (hL23 d) v
  let u := cellAnchor hG (hL23 a) wc
  have hv_not_c : v ∉ H c := Finset.disjoint_right.mp (hDisj c b hcb) hv
  have hv_not_d : v ∉ H d := Finset.disjoint_right.mp (hDisj d b hdb) hv
  have hwc_mem : wc ∈ H c := cellAnchor_mem hG (hL23 c) hv_not_c
  have hwd_mem : wd ∈ H d := cellAnchor_mem hG (hL23 d) hv_not_d
  have hwc_not_a : wc ∉ H a := Finset.disjoint_left.mp (hDisj c a hca) hwc_mem
  have hwd_not_a : wd ∉ H a := Finset.disjoint_left.mp (hDisj d a hda) hwd_mem
  have hu_mem : u ∈ H a := cellAnchor_mem hG (hL23 a) hwc_not_a
  have hwc_ne_wd : wc ≠ wd := fun h =>
    Finset.disjoint_left.mp (hDisj c d hcd) hwc_mem (h ▸ hwd_mem)
  have hu_eq_wd : u = cellAnchor hG (hL23 a) wd := heq
  have hwc_cn : wc ∈ G.neighborFinset u ∩ G.neighborFinset v :=
    Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (cellAnchor_adj hG (hL23 a) hwc_not_a).symm,
       (SimpleGraph.mem_neighborFinset G _ _).mpr (cellAnchor_adj hG (hL23 c) hv_not_c)⟩
  have hwd_cn : wd ∈ G.neighborFinset u ∩ G.neighborFinset v :=
    Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
          (by rw [hu_eq_wd]; exact (cellAnchor_adj hG (hL23 a) hwd_not_a).symm),
       (SimpleGraph.mem_neighborFinset G _ _).mpr (cellAnchor_adj hG (hL23 d) hv_not_d)⟩
  have hu_ne_v : u ≠ v := fun h => Finset.disjoint_left.mp (hDisj a b hab) hu_mem (h ▸ hv)
  by_cases huv : G.Adj u v
  · have h1 := hG.srg.adj_common huv
    have hsub : ({wc, wd} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset v := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hwc_ne_wd, h1] at hle
    omega
  · have h2 := hG.srg.nonadj_common hu_ne_v huv
    have hu_not_b : u ∉ H b := Finset.disjoint_left.mp (hDisj a b hab) hu_mem
    have hv_not_a : v ∉ H a := Finset.disjoint_right.mp (hDisj a b hab) hv
    let x := cellAnchor hG (hL23 b) u
    let y := cellAnchor hG (hL23 a) v
    have hx_mem : x ∈ H b := cellAnchor_mem hG (hL23 b) hu_not_b
    have hy_mem : y ∈ H a := cellAnchor_mem hG (hL23 a) hv_not_a
    have hax : cellAnchor hG (hL23 a) x = u :=
      cellAnchor_eq_of_adj hG (hL23 a) (Finset.disjoint_right.mp (hDisj a b hab) hx_mem)
        hu_mem (cellAnchor_adj hG (hL23 b) hu_not_b).symm
    have hx_ne_v : x ≠ v := fun h =>
      huv (h ▸ cellAnchor_adj hG (hL23 b) hu_not_b)
    have hanti := hAnti_ab x hx_mem v hv hx_ne_v
    rw [hax] at hanti
    have hex3 : ∃ z ∈ G.neighborFinset u ∩ G.neighborFinset v, z ≠ wc ∧ z ≠ wd := by
      by_cases hxv : G.Adj x v
      · refine ⟨x, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (cellAnchor_adj hG (hL23 b) hu_not_b),
           (SimpleGraph.mem_neighborFinset G _ _).mpr hxv.symm⟩, ?_, ?_⟩
        · intro h; exact Finset.disjoint_left.mp (hDisj c b hcb) hwc_mem (h ▸ hx_mem)
        · intro h; exact Finset.disjoint_left.mp (hDisj d b hdb) hwd_mem (h ▸ hx_mem)
      · have huy : G.Adj u y := hanti.mpr hxv
        refine ⟨y, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr huy,
           (SimpleGraph.mem_neighborFinset G _ _).mpr (cellAnchor_adj hG (hL23 a) hv_not_a)⟩,
          ?_, ?_⟩
        · intro h; exact Finset.disjoint_left.mp (hDisj c a hca) hwc_mem (h ▸ hy_mem)
        · intro h; exact Finset.disjoint_left.mp (hDisj d a hda) hwd_mem (h ▸ hy_mem)
    obtain ⟨z, hz_cn, hzwc, hzwd⟩ := hex3
    have hsub : ({z, wc, wd} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset v := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hzwc, hzwd]), Finset.card_pair hwc_ne_wd, h2] at hle
    omega

/-- **Headline Zero-Symmetry Conway-99 Obstruction (`k ≥ 7`):**
No Conway-99 graph `srg(99, 14, 1, 2)` (with NO automorphism hypothesis whatsoever!) can contain
`k ≥ 7` pairwise disjoint induced `L₂(3)` subgraphs whose pairwise tight-subgraph matchings are
all anti-automorphisms. -/
theorem conway99_no_pure_antiAut_l23_family (hG : IsConway99 G) {k : ℕ} (hk : 7 ≤ k)
    (H : Fin k → Finset V)
    (hL23 : ∀ a : Fin k, IsInducedL23 G (H a))
    (hDisj : ∀ a b : Fin k, a ≠ b → Disjoint (H a) (H b))
    (hAnti : ∀ a b : Fin k, a ≠ b → IsAntiAutMatching hG (hL23 a) (hL23 b)) :
    False := by
  have hiso : ∀ a : Fin k, Nonempty (rook3Z ≃g G.induce (H a : Set V)) := fun a =>
    (inducedL23_iso_rook3 (hL23 a)).map fun iso => rook3IsoRook3Z.symm.trans iso
  let e : ∀ a : Fin k, rook3Z ≃g G.induce (H a : Set V) := fun a => (hiso a).some
  let P : Fin k → Fin k → Equiv.Perm Vec2 := fun a b =>
    if h : a ≠ b then
      (e b).toEquiv.trans ((tightBijection hG (hL23 a) (hL23 b) (hDisj a b h)).trans (e a).toEquiv.symm)
    else 1
  have hP_def : ∀ {a b : Fin k} (hab : a ≠ b),
      P a b = (e b).toEquiv.trans
        ((tightBijection hG (hL23 a) (hL23 b) (hDisj a b hab)).trans (e a).toEquiv.symm) :=
    fun {a b} hab => dite_eq_left_of_eq_true (eq_true hab)
  have hP_apply : ∀ {a b : Fin k} (hab : a ≠ b) (v : Vec2),
      (e a (P a b v)).1 = cellAnchor hG (hL23 a) (e b v).1 := fun {a b} hab v => by
    rw [hP_def hab]
    simp only [Equiv.trans_apply]
    change ((e a).toEquiv ((e a).toEquiv.symm
      (tightBijection hG (hL23 a) (hL23 b) (hDisj a b hab) ((e b).toEquiv v)))).1 = _
    rw [(e a).toEquiv.apply_symm_apply]
    rfl
  refine no_pure_antiAut_l23_family hk P ?_ ?_ ?_
  · intro a b hab u v
    have h1 : rook3Z.Adj (P a b u) (P a b v) ↔ G.Adj (e a (P a b u)).1 (e a (P a b v)).1 :=
      (e a).map_rel_iff.symm
    have h2 : rook3Z.Adj u v ↔ G.Adj (e b u).1 (e b v).1 :=
      (e b).map_rel_iff.symm
    rw [h1, h2, hP_apply hab u, hP_apply hab v]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : (e b u).1 ≠ (e b v).1 := fun h => huv ((e b).injective (Subtype.ext h))
      have hma := hAnti a b hab (e b u).1 (e b u).2 (e b v).1 (e b v).2 hne
      exact hma.trans ⟨fun h => ⟨huv, h⟩, fun h => h.2⟩
  · intro a b hab
    apply Equiv.ext
    intro v
    rw [hP_def hab.symm, hP_def hab]
    simp only [Equiv.Perm.inv_def, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
    rfl
  · intro a b c d hab hca hcb hda hdb hcd v heq
    have hval := congrArg (fun x => (e a x).1) heq
    rw [hP_apply hca.symm, hP_apply hcb, hP_apply hda.symm, hP_apply hdb] at hval
    exact conway99_disjoint_l23_antiAut_disjoint_products hG H hL23 hDisj hab hca hcb hda hdb hcd
      (hAnti a b hab) (e b v).2 hval

/-- **Conway-99 `k = 7` Corollary:** No Conway-99 graph contains `7` pairwise disjoint induced
`L₂(3)` subgraphs with pure-`AntiAut` tight matchings. -/
theorem conway99_no_seven_pure_antiAut_l23 (hG : IsConway99 G)
    (H : Fin 7 → Finset V)
    (hL23 : ∀ a : Fin 7, IsInducedL23 G (H a))
    (hDisj : ∀ a b : Fin 7, a ≠ b → Disjoint (H a) (H b))
    (hAnti : ∀ a b : Fin 7, a ≠ b → IsAntiAutMatching hG (hL23 a) (hL23 b)) :
    False :=
  conway99_no_pure_antiAut_l23_family hG (le_refl 7) H hL23 hDisj hAnti

/-- **Conway-99 `11 × L₂(3)` Partition Corollary:** No Conway-99 graph admits an `11 × L₂(3)`
partition into `11` pairwise disjoint induced `L₂(3)` subgraphs with pure-`AntiAut` tight
matchings (even with `|Aut(G)| = 1`). -/
theorem conway99_no_eleven_pure_antiAut_l23 (hG : IsConway99 G)
    (H : Fin 11 → Finset V)
    (hL23 : ∀ a : Fin 11, IsInducedL23 G (H a))
    (hDisj : ∀ a b : Fin 11, a ≠ b → Disjoint (H a) (H b))
    (hAnti : ∀ a b : Fin 11, a ≠ b → IsAntiAutMatching hG (hL23 a) (hL23 b)) :
    False :=
  conway99_no_pure_antiAut_l23_family hG (by decide : 7 ≤ 11) H hL23 hDisj hAnti

end Conway99Corollaries

end L23AntiAut

end Graphs.Conway99
