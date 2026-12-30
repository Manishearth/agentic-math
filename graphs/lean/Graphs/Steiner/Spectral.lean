import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Zify

/-!
# Universal Spectral Obstruction for Steiner Moore Spread Systems

This module formalizes the universal spectral integrality obstruction for a Moore spread
system on any Steiner system `S(2, q + 1, (q + 1)(q^2 + 1))` with `q ≥ 2`.

## Main Results

- `SteinerSystem`: axiomatization of a Steiner system `S(2, q + 1, (q + 1)(q^2 + 1))` (`q ≥ 2`),
  with derived point-degree `q^2 + q + 1` and block count `(q^2 + 1)(q^2 + q + 1)`.
- `SteinerSystem.skewMat_sq_eq`: the skew-block adjacency matrix `S` over `ℚ` satisfies the
  strongly regular quadratic matrix identity
  `S^2 + (q^2 - q) • S = q^3 • I + q^3(q - 1) • J`.
- `MooreSpreadSystem`: a `{2, 1, 0}` spread intersection system assigning a spread `spread b`
  to every block `b`.
- `MooreSpreadSystem.adjMat_sq_add_adjMat_sub`: the block adjacency matrix `A` satisfies
  `A^2 + A - q^2 • I = S`.
- `MooreSpreadSystem.E_q`, `MooreSpreadSystem.E_q_idempotent`: explicit construction of all
  five orthogonal spectral idempotents over `ℚ`, in particular the `A = q` projector `E_q`.
- `MooreSpreadSystem.two_q_add_one_mul_rank_E_q`:
  `(2 * q + 1) * rank(E_q) = q * (q^2 + 1) * (q^2 + q + 1)`.
- `steiner_moore_dvd_15`: `(2 * q + 1) ∣ 15`.
- `steiner_moore_q_eq_2_or_7`: `q = 2 ∨ q = 7`.
-/

namespace Graphs.Steiner

open scoped BigOperators Matrix

/-! ### Trace of an Idempotent Matrix over `ℚ` -/

/-- For any idempotent rational matrix `E` (`E * E = E`), its trace equals the `ℚ`-dimension
(rank) of the range of `E.mulVecLin`, hence is a natural number. -/
theorem trace_idempotent_eq_finrank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℚ) (hE : E * E = E) :
    E.trace = (Module.finrank ℚ (LinearMap.range E.mulVecLin) : ℚ) := by
  classical
  set f : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) := E.mulVecLin
  have hff : ∀ x : ι → ℚ, f (f x) = f x := by
    intro x
    change E.mulVecLin (E.mulVecLin x) = E.mulVecLin x
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hE]
  have hcompl : IsCompl (LinearMap.range f) (LinearMap.ker f) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxR hxK
      rcases hxR with ⟨y, rfl⟩
      rw [LinearMap.mem_ker] at hxK
      rw [← hff y, hxK]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have h1 : f x ∈ LinearMap.range f := ⟨x, rfl⟩
      have h2 : x - f x ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, map_sub, hff x, sub_self]
      have hsum : f x + (x - f x) = x := add_sub_cancel _ _
      rw [← hsum]
      exact Submodule.add_mem_sup h1 h2
  set r := Module.finrank ℚ (LinearMap.range f)
  set k := Module.finrank ℚ (LinearMap.ker f)
  let b₁ : Module.Basis (Fin r) ℚ (LinearMap.range f) := Module.finBasis ℚ (LinearMap.range f)
  let b₂ : Module.Basis (Fin k) ℚ (LinearMap.ker f) := Module.finBasis ℚ (LinearMap.ker f)
  let e : (LinearMap.range f × LinearMap.ker f) ≃ₗ[ℚ] (ι → ℚ) :=
    Submodule.prodEquivOfIsCompl (LinearMap.range f) (LinearMap.ker f) hcompl
  let b : Module.Basis (Fin r ⊕ Fin k) ℚ (ι → ℚ) := (b₁.prod b₂).map e
  have htrace_std : LinearMap.trace ℚ (ι → ℚ) f = E.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ ι) f]
    congr 1
    ext i j
    simp [f, Matrix.mulVec, dotProduct, Pi.single_apply]
  have htrace_b : LinearMap.trace ℚ (ι → ℚ) f = (LinearMap.toMatrix b b f).trace :=
    LinearMap.trace_eq_matrix_trace ℚ b f
  rw [← htrace_std, htrace_b, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sum_type]
  have hleft : ∀ i : Fin r, (LinearMap.toMatrix b b f) (Sum.inl i) (Sum.inl i) = 1 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hmem : b (Sum.inl i) ∈ LinearMap.range f := by
      simp [b, e, Module.Basis.prod_apply]
    rcases hmem with ⟨y, hy⟩
    have hfix : f (b (Sum.inl i)) = b (Sum.inl i) := by
      rw [← hy, hff y]
    rw [hfix, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hright : ∀ j : Fin k, (LinearMap.toMatrix b b f) (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    rw [LinearMap.toMatrix_apply]
    have hmem : b (Sum.inr j) ∈ LinearMap.ker f := by
      simp [b, e, Module.Basis.prod_apply]
    rw [LinearMap.mem_ker] at hmem
    rw [hmem, map_zero, zero_apply]
  simp [hleft, hright]

/-! ### Steiner Systems `S(2, q + 1, (q + 1)(q^2 + 1))` -/

/-- A Steiner system `S(2, q + 1, (q + 1)(q^2 + 1))` with `q ≥ 2`. -/
structure SteinerSystem (q : ℕ) where
  hq : 2 ≤ q
  P : Type*
  [fintypeP : Fintype P]
  [decEqP : DecidableEq P]
  B : Type*
  [fintypeB : Fintype B]
  [decEqB : DecidableEq B]
  pts : B → Finset P
  card_P : Fintype.card P = (q + 1) * (q ^ 2 + 1)
  card_pts : ∀ b : B, (pts b).card = q + 1
  unique_block : ∀ {x y : P}, x ≠ y → ∃! b : B, x ∈ pts b ∧ y ∈ pts b

attribute [instance] SteinerSystem.fintypeP SteinerSystem.decEqP
  SteinerSystem.fintypeB SteinerSystem.decEqB

namespace SteinerSystem

variable {q : ℕ} (D : SteinerSystem q)

/-- Two blocks are skew iff their point sets are disjoint. -/
def Skew (b₁ b₂ : D.B) : Prop :=
  Disjoint (D.pts b₁) (D.pts b₂)

instance : DecidableRel D.Skew :=
  fun b₁ b₂ => inferInstanceAs (Decidable (Disjoint (D.pts b₁) (D.pts b₂)))

lemma skew_symm {b₁ b₂ : D.B} (h : D.Skew b₁ b₂) : D.Skew b₂ b₁ :=
  h.symm

lemma not_skew_self (b : D.B) : ¬ D.Skew b b := by
  intro h
  have hempty : D.pts b = ∅ := Finset.bot_eq_empty ▸ disjoint_self.mp h
  have hcard := D.card_pts b
  rw [hempty, Finset.card_empty] at hcard
  omega

lemma eq_of_two_pts_mem {b₁ b₂ : D.B} {x y : D.P} (hxy : x ≠ y)
    (hx₁ : x ∈ D.pts b₁) (hy₁ : y ∈ D.pts b₁)
    (hx₂ : x ∈ D.pts b₂) (hy₂ : y ∈ D.pts b₂) : b₁ = b₂ := by
  obtain ⟨b, _, huniq⟩ := D.unique_block hxy
  exact (huniq b₁ ⟨hx₁, hy₁⟩).trans (huniq b₂ ⟨hx₂, hy₂⟩).symm

/-- Non-disjoint distinct blocks intersect in a unique point. -/
lemma exists_unique_inter_of_not_skew {b₁ b₂ : D.B} (hne : b₁ ≠ b₂) (h : ¬ D.Skew b₁ b₂) :
    ∃! x : D.P, x ∈ D.pts b₁ ∧ x ∈ D.pts b₂ := by
  rw [Skew, Finset.not_disjoint_iff] at h
  obtain ⟨x, hx₁, hx₂⟩ := h
  refine ⟨x, ⟨hx₁, hx₂⟩, ?_⟩
  intro y ⟨hy₁, hy₂⟩
  by_contra hyx
  exact hne (D.eq_of_two_pts_mem hyx hy₁ hx₁ hy₂ hx₂)

/-- Every point lies in exactly `q^2 + q + 1` blocks. -/
lemma card_blocks_through (x : D.P) :
    (Finset.univ.filter fun b : D.B => x ∈ D.pts b).card = q ^ 2 + q + 1 := by
  set Bx := Finset.univ.filter fun b : D.B => x ∈ D.pts b
  have hbi : Bx.biUnion (fun b => (D.pts b).erase x) = Finset.univ.erase x := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Bx]
    constructor
    · rintro ⟨b, _, hyx, _⟩
      exact ⟨hyx, trivial⟩
    · rintro ⟨hyx, _⟩
      obtain ⟨b, ⟨hx, hy⟩, _⟩ := D.unique_block hyx.symm
      exact ⟨b, hx, hyx, hy⟩
  have hdisj : Set.PairwiseDisjoint (Bx : Set D.B) (fun b => (D.pts b).erase x) := by
    intro b₁ hb₁ b₂ hb₂ hne
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Bx] at hb₁ hb₂
    change Disjoint ((D.pts b₁).erase x) ((D.pts b₂).erase x)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rw [Finset.mem_erase] at hy₁ hy₂
    exact hne (D.eq_of_two_pts_mem hy₁.1 hy₁.2 hb₁ hy₂.2 hb₂)
  have hcard_union : (Finset.univ.erase x).card = ∑ b ∈ Bx, ((D.pts b).erase x).card := by
    rw [← hbi, Finset.card_biUnion hdisj]
  have hsum : ∑ b ∈ Bx, ((D.pts b).erase x).card = Bx.card * q := by
    have hterm : ∀ b ∈ Bx, ((D.pts b).erase x).card = q := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bx] at hb
      rw [Finset.card_erase_of_mem hb, D.card_pts b]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hlhs : (Finset.univ.erase x).card = q * (q ^ 2 + q + 1) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, D.card_P]
    have : (q + 1) * (q ^ 2 + 1) = q * (q ^ 2 + q + 1) + 1 := by ring
    omega
  rw [hsum, hlhs] at hcard_union
  have hqpos : 0 < q := by have := D.hq; omega
  nlinarith

/-- Total number of blocks in `S(2, q + 1, (q + 1)(q^2 + 1))` is `(q^2 + 1)(q^2 + q + 1)`. -/
lemma card_B : Fintype.card D.B = (q ^ 2 + 1) * (q ^ 2 + q + 1) := by
  have hdouble :
      ∑ b : D.B, (D.pts b).card =
        ∑ x : D.P, (Finset.univ.filter fun b : D.B => x ∈ D.pts b).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  have hlhs : ∑ b : D.B, (D.pts b).card = Fintype.card D.B * (q + 1) := by
    simp [D.card_pts]
  have hrhs :
      ∑ x : D.P, (Finset.univ.filter fun b : D.B => x ∈ D.pts b).card =
        (q + 1) * (q ^ 2 + 1) * (q ^ 2 + q + 1) := by
    simp [D.card_blocks_through, D.card_P]
  rw [hlhs, hrhs] at hdouble
  have hpos : 0 < q + 1 := Nat.succ_pos q
  nlinarith

/-- Number of blocks intersecting a given block `b` (including `b` itself). -/
lemma card_blocks_meeting (b : D.B) :
    (Finset.univ.filter fun c : D.B => ¬ D.Skew b c).card = q ^ 3 + 2 * q ^ 2 + q + 1 := by
  set M := Finset.univ.filter fun c : D.B => ¬ D.Skew b c
  have hbM : b ∈ M := by
    simp [M, D.not_skew_self]
  set M' := M.erase b
  have hbi : (D.pts b).biUnion
      (fun x => (Finset.univ.filter fun c : D.B => x ∈ D.pts c).erase b) = M' := by
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and, M', M, Skew, Finset.not_disjoint_iff]
    constructor
    · rintro ⟨x, hxb, hcb, hxc⟩
      exact ⟨hcb, x, hxb, hxc⟩
    · rintro ⟨hcb, x, hxb, hxc⟩
      exact ⟨x, hxb, hcb, hxc⟩
  have hdisj : Set.PairwiseDisjoint (D.pts b : Set D.P)
      (fun x => (Finset.univ.filter fun c : D.B => x ∈ D.pts c).erase b) := by
    intro x hx y hy hxy
    change Disjoint ((Finset.univ.filter fun c : D.B => x ∈ D.pts c).erase b)
      ((Finset.univ.filter fun c : D.B => y ∈ D.pts c).erase b)
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    exact hc₁.1 (D.eq_of_two_pts_mem hxy hc₁.2 hc₂.2 hx hy)
  have hM'_card : M'.card = (q + 1) * (q ^ 2 + q) := by
    rw [← hbi, Finset.card_biUnion hdisj]
    have hterm : ∀ x ∈ D.pts b,
        ((Finset.univ.filter fun c : D.B => x ∈ D.pts c).erase b).card = q ^ 2 + q := by
      intro x hx
      rw [Finset.card_erase_of_mem (by simp [hx]), D.card_blocks_through x]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, D.card_pts b]
  have hM_card : M.card = M'.card + 1 := (Finset.card_erase_add_one hbM).symm
  rw [hM_card, hM'_card]
  ring

/-- Every block is skew to exactly `q^4` blocks. -/
lemma card_skew (b : D.B) :
    (Finset.univ.filter fun c : D.B => D.Skew b c).card = q ^ 4 := by
  have hpart :
      (Finset.univ.filter fun c : D.B => D.Skew b c).card +
        (Finset.univ.filter fun c : D.B => ¬ D.Skew b c).card = Fintype.card D.B := by
    simpa [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.B))
        (p := fun c => D.Skew b c)
  rw [D.card_blocks_meeting b, D.card_B] at hpart
  have : (q ^ 2 + 1) * (q ^ 2 + q + 1) = q ^ 4 + (q ^ 3 + 2 * q ^ 2 + q + 1) := by ring
  omega

/-- Number of blocks meeting BOTH `b₁` and `b₂` when `b₁ ≠ b₂` intersect. -/
lemma card_blocks_meeting_both_of_inter {b₁ b₂ : D.B} (hne : b₁ ≠ b₂) (hinter : ¬ D.Skew b₁ b₂) :
    (Finset.univ.filter fun c : D.B => ¬ D.Skew b₁ c ∧ ¬ D.Skew b₂ c).card = 2 * q ^ 2 + q + 1 := by
  obtain ⟨x, ⟨hx₁, hx₂⟩, huniq⟩ := D.exists_unique_inter_of_not_skew hne hinter
  set Both := Finset.univ.filter fun c : D.B => ¬ D.Skew b₁ c ∧ ¬ D.Skew b₂ c
  set ThroughX := Finset.univ.filter fun c : D.B => x ∈ D.pts c
  set AvoidX := Both.filter fun c : D.B => x ∉ D.pts c
  have hsub : ThroughX ⊆ Both := by
    intro c hc
    simp only [ThroughX, Both, Finset.mem_filter, Finset.mem_univ, true_and, Skew,
      Finset.not_disjoint_iff] at hc ⊢
    exact ⟨⟨x, hx₁, hc⟩, ⟨x, hx₂, hc⟩⟩
  have hpart : Both.card = ThroughX.card + AvoidX.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Both) (p := fun c => x ∈ D.pts c)
    have h2 : Both.filter (fun c => x ∈ D.pts c) = ThroughX := by
      ext c
      simp only [Finset.mem_filter, ThroughX, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hsub (by simpa [ThroughX] using h), h⟩⟩
    rw [h2] at h1
    change ThroughX.card + AvoidX.card = Both.card at h1
    omega
  have hAvoid : AvoidX.card = q ^ 2 := by
    set S₁ := (D.pts b₁).erase x
    set S₂ := (D.pts b₂).erase x
    have hcard_prod : (S₁ ×ˢ S₂).card = q ^ 2 := by
      rw [Finset.card_product, Finset.card_erase_of_mem hx₁, Finset.card_erase_of_mem hx₂,
        D.card_pts b₁, D.card_pts b₂, Nat.add_sub_cancel, sq]
    rw [← hcard_prod]
    symm
    have hne_pair : ∀ p ∈ S₁ ×ˢ S₂, p.1 ≠ p.2 := by
      intro p hp heq
      have hp' := Finset.mem_product.mp hp
      have h1 : p.1 ∈ D.pts b₁ := Finset.mem_of_mem_erase hp'.1
      have h2 : p.1 ∈ D.pts b₂ := heq ▸ Finset.mem_of_mem_erase hp'.2
      exact (Finset.ne_of_mem_erase hp'.1) (huniq p.1 ⟨h1, h2⟩)
    refine Finset.card_bij (fun p hp => (D.unique_block (hne_pair p hp)).choose) ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_product.mp hp
      set c := (D.unique_block (hne_pair p hp)).choose
      have hc : p.1 ∈ D.pts c ∧ p.2 ∈ D.pts c := (D.unique_block (hne_pair p hp)).choose_spec.1
      have hxn : x ∉ D.pts c := by
        intro hxc
        have hcb1 : c = b₁ :=
          D.eq_of_two_pts_mem (Finset.ne_of_mem_erase hp'.1) hc.1 hxc
            (Finset.mem_of_mem_erase hp'.1) hx₁
        have hp2_in_b1 : p.2 ∈ D.pts b₁ := hcb1 ▸ hc.2
        exact (Finset.ne_of_mem_erase hp'.2)
          (huniq p.2 ⟨hp2_in_b1, Finset.mem_of_mem_erase hp'.2⟩)
      simp only [AvoidX, Both, Finset.mem_filter, Finset.mem_univ, true_and, Skew,
        Finset.not_disjoint_iff]
      exact ⟨⟨⟨p.1, Finset.mem_of_mem_erase hp'.1, hc.1⟩,
        ⟨p.2, Finset.mem_of_mem_erase hp'.2, hc.2⟩⟩, hxn⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' := Finset.mem_product.mp hp₁
      have hp₂' := Finset.mem_product.mp hp₂
      set c := (D.unique_block (hne_pair p₁ hp₁)).choose
      have hc₁ : p₁.1 ∈ D.pts c ∧ p₁.2 ∈ D.pts c := (D.unique_block (hne_pair p₁ hp₁)).choose_spec.1
      have hc₂ : p₂.1 ∈ D.pts c ∧ p₂.2 ∈ D.pts c := by
        simpa [c, heq] using (D.unique_block (hne_pair p₂ hp₂)).choose_spec.1
      have hcb1 : c ≠ b₁ := by
        intro h
        have : p₁.2 ∈ D.pts b₁ := h ▸ hc₁.2
        exact (Finset.ne_of_mem_erase hp₁'.2)
          (huniq p₁.2 ⟨this, Finset.mem_of_mem_erase hp₁'.2⟩)
      have hcb2 : c ≠ b₂ := by
        intro h
        have : p₁.1 ∈ D.pts b₂ := h ▸ hc₁.1
        exact (Finset.ne_of_mem_erase hp₁'.1)
          (huniq p₁.1 ⟨Finset.mem_of_mem_erase hp₁'.1, this⟩)
      have h1 : p₁.1 = p₂.1 := by
        by_contra h
        exact hcb1 (D.eq_of_two_pts_mem h hc₁.1 hc₂.1
          (Finset.mem_of_mem_erase hp₁'.1) (Finset.mem_of_mem_erase hp₂'.1))
      have h2 : p₁.2 = p₂.2 := by
        by_contra h
        exact hcb2 (D.eq_of_two_pts_mem h hc₁.2 hc₂.2
          (Finset.mem_of_mem_erase hp₁'.2) (Finset.mem_of_mem_erase hp₂'.2))
      exact Prod.ext h1 h2
    · intro c hc
      simp only [AvoidX, Both, Finset.mem_filter, Finset.mem_univ, true_and, Skew,
        Finset.not_disjoint_iff] at hc
      obtain ⟨⟨⟨u, hub1, huc⟩, ⟨v, hvb2, hvc⟩⟩, hxn⟩ := hc
      have hux : u ≠ x := fun h => hxn (h ▸ huc)
      have hvx : v ≠ x := fun h => hxn (h ▸ hvc)
      have huv : u ≠ v := fun h => hux (huniq u ⟨hub1, h ▸ hvb2⟩)
      refine ⟨(u, v), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hux, hub1⟩,
        Finset.mem_erase.mpr ⟨hvx, hvb2⟩⟩, ?_⟩
      exact ((D.unique_block huv).choose_spec.2 c ⟨huc, hvc⟩).symm
  rw [hpart, D.card_blocks_through x, hAvoid]
  ring

/-- Number of blocks meeting BOTH `b₁` and `b₂` when `b₁` and `b₂` are skew. -/
lemma card_blocks_meeting_both_of_skew {b₁ b₂ : D.B} (hskew : D.Skew b₁ b₂) :
    (Finset.univ.filter fun c : D.B => ¬ D.Skew b₁ c ∧ ¬ D.Skew b₂ c).card = (q + 1) ^ 2 := by
  set Both := Finset.univ.filter fun c : D.B => ¬ D.Skew b₁ c ∧ ¬ D.Skew b₂ c
  have hcard_prod : (D.pts b₁ ×ˢ D.pts b₂).card = (q + 1) ^ 2 := by
    rw [Finset.card_product, D.card_pts b₁, D.card_pts b₂, sq]
  rw [← hcard_prod]
  symm
  have hne_pair : ∀ p ∈ D.pts b₁ ×ˢ D.pts b₂, p.1 ≠ p.2 := by
    intro p hp heq
    have hp' := Finset.mem_product.mp hp
    exact Finset.disjoint_left.mp hskew hp'.1 (heq ▸ hp'.2)
  refine Finset.card_bij (fun p hp => (D.unique_block (hne_pair p hp)).choose) ?_ ?_ ?_
  · intro p hp
    have hp' := Finset.mem_product.mp hp
    have hc := (D.unique_block (hne_pair p hp)).choose_spec.1
    simp only [Both, Finset.mem_filter, Finset.mem_univ, true_and, Skew, Finset.not_disjoint_iff]
    exact ⟨⟨p.1, hp'.1, hc.1⟩, ⟨p.2, hp'.2, hc.2⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' := Finset.mem_product.mp hp₁
    have hp₂' := Finset.mem_product.mp hp₂
    set c := (D.unique_block (hne_pair p₁ hp₁)).choose
    have hc₁ := (D.unique_block (hne_pair p₁ hp₁)).choose_spec.1
    have hc₂ : p₂.1 ∈ D.pts c ∧ p₂.2 ∈ D.pts c := by
      simpa [c, heq] using (D.unique_block (hne_pair p₂ hp₂)).choose_spec.1
    have hcb1 : c ≠ b₁ := by
      intro h
      exact Finset.disjoint_left.mp hskew (h ▸ hc₁.2) hp₁'.2
    have hcb2 : c ≠ b₂ := by
      intro h
      exact Finset.disjoint_left.mp hskew hp₁'.1 (h ▸ hc₁.1)
    have h1 : p₁.1 = p₂.1 := by
      by_contra h
      exact hcb1 (D.eq_of_two_pts_mem h hc₁.1 hc₂.1 hp₁'.1 hp₂'.1)
    have h2 : p₁.2 = p₂.2 := by
      by_contra h
      exact hcb2 (D.eq_of_two_pts_mem h hc₁.2 hc₂.2 hp₁'.2 hp₂'.2)
    exact Prod.ext h1 h2
  · intro c hc
    simp only [Both, Finset.mem_filter, Finset.mem_univ, true_and, Skew,
      Finset.not_disjoint_iff] at hc
    obtain ⟨⟨u, hub1, huc⟩, ⟨v, hvb2, hvc⟩⟩ := hc
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hskew hub1 (h ▸ hvb2)
    refine ⟨(u, v), Finset.mem_product.mpr ⟨hub1, hvb2⟩, ?_⟩
    exact ((D.unique_block huv).choose_spec.2 c ⟨huc, hvc⟩).symm

/-- Inclusion-exclusion for common skew neighbors of two blocks `b₁, b₂`. -/
private lemma card_common_skew_eq (b₁ b₂ : D.B) :
    (Finset.univ.filter fun c : D.B => D.Skew b₁ c ∧ D.Skew b₂ c).card +
      (Finset.univ.filter fun c : D.B => ¬ D.Skew b₁ c).card +
      (Finset.univ.filter fun c : D.B => ¬ D.Skew b₂ c).card =
      Fintype.card D.B +
        (Finset.univ.filter fun c : D.B => ¬ D.Skew b₁ c ∧ ¬ D.Skew b₂ c).card := by
  set M₁ := Finset.univ.filter fun c : D.B => ¬ D.Skew b₁ c
  set M₂ := Finset.univ.filter fun c : D.B => ¬ D.Skew b₂ c
  have hu : (M₁ ∪ M₂).card + (M₁ ∩ M₂).card = M₁.card + M₂.card :=
    Finset.card_union_add_card_inter M₁ M₂
  have hinter : M₁ ∩ M₂ = Finset.univ.filter fun c : D.B => ¬ D.Skew b₁ c ∧ ¬ D.Skew b₂ c := by
    ext c; simp [M₁, M₂]
  have hcompl : (Finset.univ.filter fun c : D.B => D.Skew b₁ c ∧ D.Skew b₂ c).card +
      (M₁ ∪ M₂).card = Fintype.card D.B := by
    have hdisj : Disjoint (Finset.univ.filter fun c : D.B => D.Skew b₁ c ∧ D.Skew b₂ c)
        (M₁ ∪ M₂) := by
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, M₁, M₂] at hc₁ hc₂
      tauto
    have hunion : (Finset.univ.filter fun c : D.B => D.Skew b₁ c ∧ D.Skew b₂ c) ∪ (M₁ ∪ M₂) =
        Finset.univ := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, M₁, M₂]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  rw [hinter] at hu
  omega

private lemma q_pow_bounds (D : SteinerSystem q) : q ^ 3 ≤ q ^ 4 ∧ q ^ 3 + q ^ 2 ≤ q ^ 4 := by
  have hq := D.hq
  have h1 : q ^ 2 ≤ q ^ 3 := by
    calc q ^ 2 = 1 * q ^ 2 := (one_mul _).symm
    _ ≤ q * q ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = q ^ 3 := by ring
  have h2 : 2 * q ^ 3 ≤ q ^ 4 := by
    calc 2 * q ^ 3 ≤ q * q ^ 3 := Nat.mul_le_mul_right _ hq
    _ = q ^ 4 := by ring
  omega

/-- Number of blocks skew to both `b₁` and `b₂` when `b₁ ≠ b₂` intersect. -/
lemma card_common_skew_of_inter {b₁ b₂ : D.B} (hne : b₁ ≠ b₂) (hinter : ¬ D.Skew b₁ b₂) :
    (Finset.univ.filter fun c : D.B => D.Skew b₁ c ∧ D.Skew b₂ c).card = q ^ 4 - q ^ 3 := by
  have hie := D.card_common_skew_eq b₁ b₂
  rw [D.card_blocks_meeting b₁, D.card_blocks_meeting b₂, D.card_B,
    D.card_blocks_meeting_both_of_inter hne hinter] at hie
  have hge := D.q_pow_bounds.1
  have halg : (q ^ 2 + 1) * (q ^ 2 + q + 1) + (2 * q ^ 2 + q + 1) =
      (q ^ 4 - q ^ 3) + (q ^ 3 + 2 * q ^ 2 + q + 1) + (q ^ 3 + 2 * q ^ 2 + q + 1) := by
    zify [hge]; ring
  omega

/-- Number of blocks skew to both `b₁` and `b₂` when `b₁` and `b₂` are skew. -/
lemma card_common_skew_of_skew {b₁ b₂ : D.B} (hskew : D.Skew b₁ b₂) :
    (Finset.univ.filter fun c : D.B => D.Skew b₁ c ∧ D.Skew b₂ c).card =
      q ^ 4 - q ^ 3 - q ^ 2 + q := by
  have hie := D.card_common_skew_eq b₁ b₂
  rw [D.card_blocks_meeting b₁, D.card_blocks_meeting b₂, D.card_B,
    D.card_blocks_meeting_both_of_skew hskew] at hie
  have ⟨hge1, hge12⟩ := D.q_pow_bounds
  have hge2 : q ^ 2 ≤ q ^ 4 - q ^ 3 := by omega
  have halg : (q ^ 2 + 1) * (q ^ 2 + q + 1) + (q + 1) ^ 2 =
      (q ^ 4 - q ^ 3 - q ^ 2 + q) + (q ^ 3 + 2 * q ^ 2 + q + 1) + (q ^ 3 + 2 * q ^ 2 + q + 1) := by
    zify [hge1, hge2]; ring
  omega

/-! ### Skew-Block Adjacency Matrix and Quadratic Matrix Equation -/

/-- The skew-block adjacency matrix `S` over `ℚ`: `S b₁ b₂ = 1` iff `b₁` and `b₂` are skew. -/
def skewMat : Matrix D.B D.B ℚ :=
  fun b₁ b₂ => if D.Skew b₁ b₂ then 1 else 0

/-- The all-ones matrix `J` on `D.B × D.B` over `ℚ`. -/
def allOnesMat : Matrix D.B D.B ℚ :=
  fun _ _ => 1

lemma skewMat_apply (b₁ b₂ : D.B) :
    D.skewMat b₁ b₂ = if D.Skew b₁ b₂ then 1 else 0 := rfl

lemma skewMat_diag (b : D.B) : D.skewMat b b = 0 := by
  simp [skewMat, D.not_skew_self]

lemma skewMat_trace : D.skewMat.trace = 0 := by
  simp [Matrix.trace, D.skewMat_diag]

lemma allOnesMat_mul_allOnesMat :
    D.allOnesMat * D.allOnesMat = ((q ^ 2 + 1) * (q ^ 2 + q + 1) : ℚ) • D.allOnesMat := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, allOnesMat, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul, D.card_B]
  push_cast
  ring

lemma skewMat_mul_allOnesMat :
    D.skewMat * D.allOnesMat = ((q : ℚ) ^ 4) • D.allOnesMat := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, skewMat, allOnesMat, mul_one, Finset.sum_boole,
    Matrix.smul_apply, smul_eq_mul]
  rw [D.card_skew b₁]
  push_cast
  ring

lemma allOnesMat_mul_skewMat :
    D.allOnesMat * D.skewMat = ((q : ℚ) ^ 4) • D.allOnesMat := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, skewMat, allOnesMat, one_mul, Finset.sum_boole,
    Matrix.smul_apply, smul_eq_mul]
  have hsym : (Finset.univ.filter fun x : D.B => D.Skew x b₂) =
      (Finset.univ.filter fun x : D.B => D.Skew b₂ x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => D.skew_symm h, fun h => D.skew_symm h⟩
  rw [hsym, D.card_skew b₂]
  push_cast
  ring

/-- The quadratic matrix equation for the skew-block adjacency matrix `S` of any Steiner system
`S(2, q + 1, (q + 1)(q^2 + 1))`:
`S^2 + (q^2 - q) • S = q^3 • I + q^3(q - 1) • J`. -/
theorem skewMat_sq_eq :
    D.skewMat * D.skewMat + ((q : ℚ) ^ 2 - (q : ℚ)) • D.skewMat =
      ((q : ℚ) ^ 3) • (1 : Matrix D.B D.B ℚ) +
        ((q : ℚ) ^ 3 * ((q : ℚ) - 1)) • D.allOnesMat := by
  ext b₁ b₂
  have hmul : (D.skewMat * D.skewMat) b₁ b₂ =
      ((Finset.univ.filter fun c : D.B => D.Skew b₁ c ∧ D.Skew b₂ c).card : ℚ) := by
    simp only [Matrix.mul_apply, skewMat]
    have hterm : ∀ c : D.B,
        (if D.Skew b₁ c then (1 : ℚ) else 0) * (if D.Skew c b₂ then 1 else 0) =
          if D.Skew b₁ c ∧ D.Skew b₂ c then 1 else 0 := by
      intro c
      by_cases h1 : D.Skew b₁ c <;> by_cases h2 : D.Skew b₂ c
      · have h2' : D.Skew c b₂ := D.skew_symm h2
        simp [h1, h2, h2']
      · have h2' : ¬ D.Skew c b₂ := fun h => h2 (D.skew_symm h)
        simp [h1, h2, h2']
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hterm, Finset.sum_boole]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnesMat, smul_eq_mul, hmul]
  by_cases heq : b₁ = b₂
  · subst heq
    have hfilt : (Finset.univ.filter fun c : D.B => D.Skew b₁ c ∧ D.Skew b₁ c) =
        Finset.univ.filter fun c : D.B => D.Skew b₁ c := by
      ext c; simp
    rw [hfilt, D.card_skew b₁, D.skewMat_diag b₁]
    simp only [↓reduceIte, mul_zero, add_zero, mul_one]
    push_cast
    ring
  · by_cases hskew : D.Skew b₁ b₂
    · rw [D.card_common_skew_of_skew hskew, D.skewMat_apply]
      simp only [hskew, ↓reduceIte, heq, mul_one, mul_zero, zero_add]
      have ⟨hge1, hge12⟩ := D.q_pow_bounds
      have hge2 : q ^ 2 ≤ q ^ 4 - q ^ 3 := by omega
      have hnat : (q ^ 4 - q ^ 3 - q ^ 2 + q) + q ^ 3 + q ^ 2 = q ^ 4 + q := by omega
      have hcast : ((q ^ 4 - q ^ 3 - q ^ 2 + q : ℕ) : ℚ) =
          (q : ℚ) ^ 4 - (q : ℚ) ^ 3 - (q : ℚ) ^ 2 + (q : ℚ) := by
        have hq' : (((q ^ 4 - q ^ 3 - q ^ 2 + q) + q ^ 3 + q ^ 2 : ℕ) : ℚ) =
            ((q ^ 4 + q : ℕ) : ℚ) := congrArg (fun n : ℕ => (n : ℚ)) hnat
        simp only [Nat.cast_add, Nat.cast_pow] at hq' ⊢
        linarith
      rw [hcast]
      ring
    · rw [D.card_common_skew_of_inter heq hskew, D.skewMat_apply]
      simp only [hskew, ↓reduceIte, heq, mul_zero, add_zero, zero_add]
      have hge := D.q_pow_bounds.1
      have hnat : (q ^ 4 - q ^ 3) + q ^ 3 = q ^ 4 := by omega
      have hcast : ((q ^ 4 - q ^ 3 : ℕ) : ℚ) = (q : ℚ) ^ 4 - (q : ℚ) ^ 3 := by
        have hq' : (((q ^ 4 - q ^ 3) + q ^ 3 : ℕ) : ℚ) = ((q ^ 4 : ℕ) : ℚ) :=
          congrArg (fun n : ℕ => (n : ℚ)) hnat
        simp only [Nat.cast_add, Nat.cast_pow] at hq' ⊢
        linarith
      rw [hcast]
      ring

/-! ### Spectral Projectors of the Skew-Block Matrix `S` -/

lemma q_pos_rat (D : SteinerSystem q) : (0 : ℚ) < (q : ℚ) := by
  have := D.hq; exact_mod_cast (by omega : 0 < q)

lemma denom_ne_zero (D : SteinerSystem q) :
    (q : ℚ) ≠ 0 ∧ (q : ℚ) + 1 ≠ 0 ∧ (q : ℚ) ^ 2 + 1 ≠ 0 ∧
      (q : ℚ) ^ 2 + (q : ℚ) + 1 ≠ 0 ∧ 2 * (q : ℚ) + 1 ≠ 0 := by
  have hq : (0 : ℚ) < q := D.q_pos_rat
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith, by linarith⟩

/-- The rank-1 projector `E_{q^2} = (1 / n) • J` onto the all-ones eigenspace. -/
noncomputable def E_qsq : Matrix D.B D.B ℚ :=
  (((q : ℚ) ^ 2 + 1) * ((q : ℚ) ^ 2 + (q : ℚ) + 1))⁻¹ • D.allOnesMat

/-- The orthogonal projector `P_Sq` onto the `S = q` eigenspace of `S` (inside `1^⊥`). -/
noncomputable def P_Sq : Matrix D.B D.B ℚ :=
  (((q : ℚ) * ((q : ℚ) + 1))⁻¹) •
    (D.skewMat + ((q : ℚ) ^ 2) • (1 : Matrix D.B D.B ℚ) -
      (((q : ℚ) ^ 2) / ((q : ℚ) ^ 2 + (q : ℚ) + 1)) • D.allOnesMat)

/-- The orthogonal projector `P_Sneg` onto the `S = -q^2` eigenspace of `S` (inside `1^⊥`). -/
noncomputable def P_Sneg : Matrix D.B D.B ℚ :=
  (1 : Matrix D.B D.B ℚ) - D.E_qsq - D.P_Sq

lemma P_Sq_mul_allOnesMat : D.P_Sq * D.allOnesMat = 0 := by
  have ⟨_, _, _, hq3, _⟩ := D.denom_ne_zero
  simp only [P_Sq, Matrix.smul_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul,
    D.skewMat_mul_allOnesMat, D.allOnesMat_mul_allOnesMat, smul_smul]
  rw [← add_smul, ← sub_smul]
  have hcoeff :
      (q : ℚ) ^ 4 + (q : ℚ) ^ 2 -
        (q : ℚ) ^ 2 / ((q : ℚ) ^ 2 + (q : ℚ) + 1) *
          (((q : ℚ) ^ 2 + 1) * ((q : ℚ) ^ 2 + (q : ℚ) + 1)) = 0 := by
    field_simp
    ring
  rw [hcoeff, zero_smul, smul_zero]

lemma allOnesMat_mul_P_Sq : D.allOnesMat * D.P_Sq = 0 := by
  have ⟨_, _, _, hq3, _⟩ := D.denom_ne_zero
  simp only [P_Sq, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
    D.allOnesMat_mul_skewMat, D.allOnesMat_mul_allOnesMat, smul_smul]
  rw [← add_smul, ← sub_smul]
  have hcoeff :
      (q : ℚ) ^ 4 + (q : ℚ) ^ 2 -
        (q : ℚ) ^ 2 / ((q : ℚ) ^ 2 + (q : ℚ) + 1) *
          (((q : ℚ) ^ 2 + 1) * ((q : ℚ) ^ 2 + (q : ℚ) + 1)) = 0 := by
    field_simp
    ring
  rw [hcoeff, zero_smul, smul_zero]

lemma skewMat_mul_P_Sq : D.skewMat * D.P_Sq = (q : ℚ) • D.P_Sq := by
  have ⟨hq0, hq1, _, hq3, _⟩ := D.denom_ne_zero
  have hS2 : D.skewMat * D.skewMat =
      ((q : ℚ) ^ 3) • (1 : Matrix D.B D.B ℚ) +
        ((q : ℚ) ^ 3 * ((q : ℚ) - 1)) • D.allOnesMat -
        ((q : ℚ) ^ 2 - (q : ℚ)) • D.skewMat := by
    have h := D.skewMat_sq_eq
    calc
      D.skewMat * D.skewMat =
          (D.skewMat * D.skewMat + ((q : ℚ) ^ 2 - (q : ℚ)) • D.skewMat) -
            ((q : ℚ) ^ 2 - (q : ℚ)) • D.skewMat := by abel
      _ = _ := by rw [h]
  simp only [P_Sq, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
    D.skewMat_mul_allOnesMat, hS2, smul_smul]
  ext b₁ b₂
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    SteinerSystem.allOnesMat, smul_eq_mul]
  field_simp
  ring

lemma P_Sq_idempotent : D.P_Sq * D.P_Sq = D.P_Sq := by
  have ⟨hq0, hq1, _, _, _⟩ := D.denom_ne_zero
  conv_lhs => arg 1; rw [P_Sq]
  simp only [Matrix.smul_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul,
    D.skewMat_mul_P_Sq, D.allOnesMat_mul_P_Sq, smul_zero, sub_zero]
  rw [← add_smul, smul_smul]
  have hcoeff : ((q : ℚ) * ((q : ℚ) + 1))⁻¹ * ((q : ℚ) + (q : ℚ) ^ 2) = 1 := by
    field_simp
    ring
  rw [hcoeff, one_smul]

/-- Exact trace computation for `P_Sq`: `tr(P_Sq) = q^2 (q^2 + 1)`. -/
lemma trace_P_Sq : D.P_Sq.trace = (q : ℚ) ^ 2 * ((q : ℚ) ^ 2 + 1) := by
  have ⟨hq0, hq1, _, hq3, _⟩ := D.denom_ne_zero
  have htr1 : (1 : Matrix D.B D.B ℚ).trace = ((q : ℚ) ^ 2 + 1) * ((q : ℚ) ^ 2 + (q : ℚ) + 1) := by
    simp [Matrix.trace, D.card_B]
  have htrJ : D.allOnesMat.trace = ((q : ℚ) ^ 2 + 1) * ((q : ℚ) ^ 2 + (q : ℚ) + 1) := by
    simp [Matrix.trace, SteinerSystem.allOnesMat, D.card_B]
  simp only [P_Sq, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add,
    D.skewMat_trace, htr1, htrJ, smul_eq_mul]
  field_simp
  ring

end SteinerSystem

/-! ### Moore Spread Systems and Orthogonal Spectral Idempotents -/

/-- A Moore spread system on a Steiner system `S(2, q + 1, (q + 1)(q^2 + 1))` assigns to each
block `b` a spread `spread b` of `q^2 + 1` pairwise-skew blocks containing `b`, satisfying the
`{2, 1, 0}` spread intersection law. -/
structure MooreSpreadSystem {q : ℕ} (D : SteinerSystem q) where
  spread : D.B → Finset D.B
  mem_spread_self : ∀ b : D.B, b ∈ spread b
  card_spread : ∀ b : D.B, (spread b).card = q ^ 2 + 1
  spread_pairwise_skew : ∀ b : D.B, ∀ b₁ ∈ spread b, ∀ b₂ ∈ spread b, b₁ ≠ b₂ → D.Skew b₁ b₂
  inter_eq_two : ∀ {b₁ b₂ : D.B}, b₁ ≠ b₂ → b₂ ∈ spread b₁ → (spread b₁ ∩ spread b₂).card = 2
  inter_eq_one : ∀ {b₁ b₂ : D.B}, b₁ ≠ b₂ → b₂ ∉ spread b₁ → D.Skew b₁ b₂ →
    (spread b₁ ∩ spread b₂).card = 1
  inter_eq_zero : ∀ {b₁ b₂ : D.B}, b₁ ≠ b₂ → ¬ D.Skew b₁ b₂ → (spread b₁ ∩ spread b₂).card = 0

namespace MooreSpreadSystem

variable {q : ℕ} {D : SteinerSystem q} (M : MooreSpreadSystem D)

lemma skew_of_mem_spread {b₁ b₂ : D.B} (hne : b₁ ≠ b₂) (hmem : b₂ ∈ M.spread b₁) :
    D.Skew b₁ b₂ :=
  M.spread_pairwise_skew b₁ b₁ (M.mem_spread_self b₁) b₂ hmem hne

/-- The `{2, 1, 0}` intersection law forces spread membership to be symmetric. -/
lemma mem_spread_symm {b₁ b₂ : D.B} (hmem : b₂ ∈ M.spread b₁) : b₁ ∈ M.spread b₂ := by
  by_cases heq : b₁ = b₂
  · subst heq; exact M.mem_spread_self b₁
  · have h2 : (M.spread b₁ ∩ M.spread b₂).card = 2 := M.inter_eq_two heq hmem
    have hskew : D.Skew b₂ b₁ := (M.skew_of_mem_spread heq hmem).symm
    by_contra hnot
    have h1 : (M.spread b₂ ∩ M.spread b₁).card = 1 := M.inter_eq_one (Ne.symm heq) hnot hskew
    rw [Finset.inter_comm] at h1
    omega

/-- The block adjacency matrix `A` of the Moore spread system: `A b₁ b₂ = 1` iff `b₁ ≠ b₂` and
`b₂ ∈ spread b₁`. -/
def adjMat : Matrix D.B D.B ℚ :=
  fun b₁ b₂ => if b₁ ≠ b₂ ∧ b₂ ∈ M.spread b₁ then 1 else 0

lemma adjMat_apply (b₁ b₂ : D.B) :
    M.adjMat b₁ b₂ = if b₁ ≠ b₂ ∧ b₂ ∈ M.spread b₁ then 1 else 0 := rfl

lemma adjMat_diag (b : D.B) : M.adjMat b b = 0 := by
  simp [adjMat]

lemma adjMat_trace : M.adjMat.trace = 0 := by
  simp [Matrix.trace, M.adjMat_diag]

lemma adjMat_mul_allOnesMat :
    M.adjMat * D.allOnesMat = ((q : ℚ) ^ 2) • D.allOnesMat := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, adjMat, SteinerSystem.allOnesMat, mul_one, Finset.sum_boole,
    Matrix.smul_apply, smul_eq_mul]
  have hfilt : (Finset.univ.filter fun x : D.B => b₁ ≠ x ∧ x ∈ M.spread b₁) =
      (M.spread b₁).erase b₁ := by
    ext x
    simp [Finset.mem_erase, ne_comm]
  rw [hfilt, Finset.card_erase_of_mem (M.mem_spread_self b₁), M.card_spread b₁]
  simp

lemma allOnesMat_mul_adjMat :
    D.allOnesMat * M.adjMat = ((q : ℚ) ^ 2) • D.allOnesMat := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, adjMat, SteinerSystem.allOnesMat, one_mul, Finset.sum_boole,
    Matrix.smul_apply, smul_eq_mul]
  have hfilt : (Finset.univ.filter fun x : D.B => x ≠ b₂ ∧ b₂ ∈ M.spread x) =
      (M.spread b₂).erase b₂ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, M.mem_spread_symm h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, M.mem_spread_symm h2⟩⟩
  rw [hfilt, Finset.card_erase_of_mem (M.mem_spread_self b₂), M.card_spread b₂]
  simp

/-- The fundamental matrix identity linking the block adjacency matrix `A` to the skew-block
matrix `S`: `A^2 + A - q^2 • I = S`. -/
theorem adjMat_sq_add_adjMat_sub :
    M.adjMat * M.adjMat + M.adjMat - ((q : ℚ) ^ 2) • (1 : Matrix D.B D.B ℚ) = D.skewMat := by
  ext b₁ b₂
  have hmul : (M.adjMat * M.adjMat) b₁ b₂ =
      ((((M.spread b₁ ∩ M.spread b₂).erase b₁).erase b₂).card : ℚ) := by
    simp only [Matrix.mul_apply, adjMat]
    have hterm : ∀ c : D.B,
        (if b₁ ≠ c ∧ c ∈ M.spread b₁ then (1 : ℚ) else 0) *
          (if c ≠ b₂ ∧ b₂ ∈ M.spread c then 1 else 0) =
          if c ∈ ((M.spread b₁ ∩ M.spread b₂).erase b₁).erase b₂ then 1 else 0 := by
      intro c
      have hiff : (b₁ ≠ c ∧ c ∈ M.spread b₁) ∧ (c ≠ b₂ ∧ b₂ ∈ M.spread c) ↔
          c ∈ ((M.spread b₁ ∩ M.spread b₂).erase b₁).erase b₂ := by
        simp only [Finset.mem_erase, Finset.mem_inter]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          exact ⟨h3, h1.symm, h2, M.mem_spread_symm h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨⟨h2.symm, h3⟩, ⟨h1, M.mem_spread_symm h4⟩⟩
      by_cases hA : b₁ ≠ c ∧ c ∈ M.spread b₁
      · by_cases hB : c ≠ b₂ ∧ b₂ ∈ M.spread c
        · have hC := hiff.mp ⟨hA, hB⟩
          simp [hA, hB, hC]
        · have hC : c ∉ ((M.spread b₁ ∩ M.spread b₂).erase b₁).erase b₂ :=
            fun h => hB (hiff.mpr h).2
          simp [hA, hB, hC]
      · have hC : c ∉ ((M.spread b₁ ∩ M.spread b₂).erase b₁).erase b₂ :=
          fun h => hA (hiff.mpr h).1
        simp [hA, hC]
    simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, hmul]
  by_cases heq : b₁ = b₂
  · subst heq
    rw [Finset.inter_self, Finset.erase_idem, Finset.card_erase_of_mem (M.mem_spread_self b₁),
      M.card_spread b₁, M.adjMat_diag b₁, D.skewMat_diag b₁]
    simp
  · simp only [heq, ↓reduceIte, mul_zero, sub_zero]
    by_cases hmem : b₂ ∈ M.spread b₁
    · have hmem' : b₁ ∈ M.spread b₂ := M.mem_spread_symm hmem
      have hskew : D.Skew b₁ b₂ := M.skew_of_mem_spread heq hmem
      have hb1_in : b₁ ∈ M.spread b₁ ∩ M.spread b₂ :=
        Finset.mem_inter.mpr ⟨M.mem_spread_self b₁, hmem'⟩
      have hb2_in : b₂ ∈ (M.spread b₁ ∩ M.spread b₂).erase b₁ :=
        Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_inter.mpr ⟨hmem, M.mem_spread_self b₂⟩⟩
      rw [Finset.card_erase_of_mem hb2_in, Finset.card_erase_of_mem hb1_in,
        M.inter_eq_two heq hmem, M.adjMat_apply, D.skewMat_apply]
      simp [heq, hmem, hskew]
    · have hmem' : b₁ ∉ M.spread b₂ := fun h => hmem (M.mem_spread_symm h)
      have hb1_not : b₁ ∉ M.spread b₁ ∩ M.spread b₂ := by simp [hmem']
      have hb2_not : b₂ ∉ (M.spread b₁ ∩ M.spread b₂).erase b₁ := by simp [hmem]
      rw [Finset.erase_eq_of_notMem hb2_not, Finset.erase_eq_of_notMem hb1_not, M.adjMat_apply]
      simp only [hmem, and_false, ↓reduceIte, add_zero]
      by_cases hskew : D.Skew b₁ b₂
      · rw [M.inter_eq_one heq hmem hskew, D.skewMat_apply]
        simp [hskew]
      · rw [M.inter_eq_zero heq hskew, D.skewMat_apply]
        simp [hskew]

lemma adjMat_mul_skewMat_trace :
    (M.adjMat * D.skewMat).trace = (q : ℚ) ^ 2 * ((q ^ 2 + 1) * (q ^ 2 + q + 1) : ℚ) := by
  have hdiag : ∀ b : D.B, (M.adjMat * D.skewMat) b b = (q : ℚ) ^ 2 := by
    intro b
    simp only [Matrix.mul_apply, adjMat, SteinerSystem.skewMat]
    have hterm : ∀ c : D.B,
        (if b ≠ c ∧ c ∈ M.spread b then (1 : ℚ) else 0) * (if D.Skew c b then 1 else 0) =
          if c ∈ (M.spread b).erase b then 1 else 0 := by
      intro c
      by_cases hc : b ≠ c ∧ c ∈ M.spread b
      · have hsk : D.Skew c b := (M.skew_of_mem_spread hc.1 hc.2).symm
        have hmem : c ∈ (M.spread b).erase b := Finset.mem_erase.mpr ⟨hc.1.symm, hc.2⟩
        simp [hc, hsk, hmem]
      · have hnot : c ∉ (M.spread b).erase b := by
          intro h
          rw [Finset.mem_erase] at h
          exact hc ⟨h.1.symm, h.2⟩
        simp [hc, hnot]
    simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_erase_of_mem (M.mem_spread_self b), M.card_spread b]
    simp
  simp only [Matrix.trace, Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, D.card_B]
  push_cast
  ring

lemma adjMat_comm_skewMat : M.adjMat * D.skewMat = D.skewMat * M.adjMat := by
  rw [← M.adjMat_sq_add_adjMat_sub]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

lemma adjMat_comm_P_Sq : M.adjMat * D.P_Sq = D.P_Sq * M.adjMat := by
  simp only [SteinerSystem.P_Sq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    M.adjMat_comm_skewMat, M.adjMat_mul_allOnesMat, M.allOnesMat_mul_adjMat]

/-- The spectral idempotent `E_q` for the joint eigenspace `(S = q, A = q)`. -/
noncomputable def E_q : Matrix D.B D.B ℚ :=
  ((2 * (q : ℚ) + 1)⁻¹) • ((M.adjMat + ((q : ℚ) + 1) • (1 : Matrix D.B D.B ℚ)) * D.P_Sq)

/-- The spectral idempotent `E_neg_q1` for `(S = q, A = -(q + 1))`. -/
noncomputable def E_neg_q1 : Matrix D.B D.B ℚ :=
  ((2 * (q : ℚ) + 1)⁻¹) • ((((q : ℚ) • (1 : Matrix D.B D.B ℚ)) - M.adjMat) * D.P_Sq)

/-- The spectral idempotent `E_0` for `(S = -q^2, A = 0)`. -/
noncomputable def E_0 : Matrix D.B D.B ℚ :=
  (M.adjMat + (1 : Matrix D.B D.B ℚ)) * D.P_Sneg

/-- The spectral idempotent `E_neg1` for `(S = -q^2, A = -1)`. -/
noncomputable def E_neg1 : Matrix D.B D.B ℚ :=
  (-M.adjMat) * D.P_Sneg

/-- On the `S = q` eigenspace, `(A + (q + 1) I)(q I - A) P_Sq = 0`. -/
lemma adjMat_poly_P_Sq :
    (M.adjMat + ((q : ℚ) + 1) • (1 : Matrix D.B D.B ℚ)) *
      (((q : ℚ) • (1 : Matrix D.B D.B ℚ)) - M.adjMat) * D.P_Sq = 0 := by
  have hS : D.skewMat = M.adjMat * M.adjMat + M.adjMat - ((q : ℚ) ^ 2) • (1 : Matrix D.B D.B ℚ) :=
    M.adjMat_sq_add_adjMat_sub.symm
  have hSP : (D.skewMat - (q : ℚ) • (1 : Matrix D.B D.B ℚ)) * D.P_Sq = 0 := by
    rw [Matrix.sub_mul, D.skewMat_mul_P_Sq, Matrix.smul_mul, Matrix.one_mul, sub_self]
  have hfac :
      (M.adjMat + ((q : ℚ) + 1) • (1 : Matrix D.B D.B ℚ)) *
        (((q : ℚ) • (1 : Matrix D.B D.B ℚ)) - M.adjMat) =
        -(D.skewMat - (q : ℚ) • (1 : Matrix D.B D.B ℚ)) := by
    rw [hS]
    simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    ext b₁ b₂
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    ring
  rw [hfac, Matrix.neg_mul, hSP, neg_zero]

/-- The five spectral idempotents sum to the identity matrix `1`. -/
theorem spectral_idempotents_sum :
    D.E_qsq + M.E_q + M.E_neg_q1 + M.E_0 + M.E_neg1 = 1 := by
  have ⟨_, _, _, _, h2q1⟩ := D.denom_ne_zero
  have hsum_q : M.E_q + M.E_neg_q1 = D.P_Sq := by
    simp only [E_q, E_neg_q1, ← smul_add, ← Matrix.add_mul]
    have hlin : (M.adjMat + ((q : ℚ) + 1) • (1 : Matrix D.B D.B ℚ)) +
        (((q : ℚ) • (1 : Matrix D.B D.B ℚ)) - M.adjMat) =
        (2 * (q : ℚ) + 1) • (1 : Matrix D.B D.B ℚ) := by
      ext b₁ b₂
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      ring
    rw [hlin, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ h2q1, one_smul]
  have hsum_neg : M.E_0 + M.E_neg1 = D.P_Sneg := by
    simp only [E_0, E_neg1, ← Matrix.add_mul]
    have hlin : (M.adjMat + (1 : Matrix D.B D.B ℚ)) + (-M.adjMat) = 1 := by abel
    rw [hlin, Matrix.one_mul]
  calc
    D.E_qsq + M.E_q + M.E_neg_q1 + M.E_0 + M.E_neg1
        = D.E_qsq + (M.E_q + M.E_neg_q1) + (M.E_0 + M.E_neg1) := by abel
    _ = D.E_qsq + D.P_Sq + D.P_Sneg := by rw [hsum_q, hsum_neg]
    _ = 1 := by simp only [SteinerSystem.P_Sneg]; abel

/-- `E_q` and `E_neg_q1` are mutually orthogonal: `E_q * E_neg_q1 = 0`. -/
lemma E_q_mul_E_neg_q1 : M.E_q * M.E_neg_q1 = 0 := by
  simp only [E_q, E_neg_q1, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hcomm : D.P_Sq * (((q : ℚ) • (1 : Matrix D.B D.B ℚ)) - M.adjMat) =
      (((q : ℚ) • (1 : Matrix D.B D.B ℚ)) - M.adjMat) * D.P_Sq := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, M.adjMat_comm_P_Sq]
  have hinner :
      (M.adjMat + ((q : ℚ) + 1) • (1 : Matrix D.B D.B ℚ)) *
        (D.P_Sq * ((((q : ℚ) • (1 : Matrix D.B D.B ℚ)) - M.adjMat) * D.P_Sq)) = 0 := by
    rw [← Matrix.mul_assoc D.P_Sq, hcomm, Matrix.mul_assoc, D.P_Sq_idempotent,
      ← Matrix.mul_assoc, M.adjMat_poly_P_Sq]
  rw [hinner, smul_zero, smul_zero]

/-- `E_q` is an idempotent matrix over `ℚ`: `E_q * E_q = E_q`. -/
theorem E_q_idempotent : M.E_q * M.E_q = M.E_q := by
  have ⟨_, _, _, _, h2q1⟩ := D.denom_ne_zero
  have hsum_q : M.E_q + M.E_neg_q1 = D.P_Sq := by
    simp only [E_q, E_neg_q1, ← smul_add, ← Matrix.add_mul]
    have hlin : (M.adjMat + ((q : ℚ) + 1) • (1 : Matrix D.B D.B ℚ)) +
        (((q : ℚ) • (1 : Matrix D.B D.B ℚ)) - M.adjMat) =
        (2 * (q : ℚ) + 1) • (1 : Matrix D.B D.B ℚ) := by
      ext b₁ b₂
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      ring
    rw [hlin, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ h2q1, one_smul]
  have hEP : M.E_q * D.P_Sq = M.E_q := by
    simp only [E_q, Matrix.smul_mul, Matrix.mul_assoc, D.P_Sq_idempotent]
  calc
    M.E_q * M.E_q = M.E_q * (M.E_q + M.E_neg_q1) := by
      rw [Matrix.mul_add, M.E_q_mul_E_neg_q1, add_zero]
    _ = M.E_q * D.P_Sq := by rw [hsum_q]
    _ = M.E_q := hEP

/-- Exact trace computation for `A * P_Sq`: `tr(A * P_Sq) = q (q^2 + 1)`. -/
lemma trace_adjMat_mul_P_Sq : (M.adjMat * D.P_Sq).trace = (q : ℚ) * ((q : ℚ) ^ 2 + 1) := by
  have ⟨hq0, hq1, _, hq3, _⟩ := D.denom_ne_zero
  have htrJ : D.allOnesMat.trace = ((q : ℚ) ^ 2 + 1) * ((q : ℚ) ^ 2 + (q : ℚ) + 1) := by
    simp [Matrix.trace, SteinerSystem.allOnesMat, D.card_B]
  simp only [SteinerSystem.P_Sq, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
    M.adjMat_mul_allOnesMat, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add,
    M.adjMat_mul_skewMat_trace, M.adjMat_trace, htrJ, smul_eq_mul]
  field_simp
  ring

/-- Exact rational trace identity:
`(2q + 1) * tr(E_q) = q (q^2 + 1)(q^2 + q + 1)`. -/
theorem two_q_add_one_mul_trace_E_q :
    (2 * (q : ℚ) + 1) * M.E_q.trace =
      (q : ℚ) * ((q : ℚ) ^ 2 + 1) * ((q : ℚ) ^ 2 + (q : ℚ) + 1) := by
  have ⟨_, _, _, _, h2q1⟩ := D.denom_ne_zero
  have htr : M.E_q.trace =
      (2 * (q : ℚ) + 1)⁻¹ * ((M.adjMat * D.P_Sq).trace + ((q : ℚ) + 1) * D.P_Sq.trace) := by
    simp only [E_q, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  rw [htr, M.trace_adjMat_mul_P_Sq, D.trace_P_Sq, ← mul_assoc, mul_inv_cancel₀ h2q1, one_mul]
  ring

/-- Exact natural-number rank identity:
`(2q + 1) * rank(E_q) = q (q^2 + 1)(q^2 + q + 1)`. -/
theorem two_q_add_one_mul_rank_E_q :
    (2 * q + 1) * Module.finrank ℚ (LinearMap.range M.E_q.mulVecLin) =
      q * (q ^ 2 + 1) * (q ^ 2 + q + 1) := by
  have hrat := M.two_q_add_one_mul_trace_E_q
  rw [trace_idempotent_eq_finrank M.E_q M.E_q_idempotent] at hrat
  exact_mod_cast hrat

/-- Divisibility obstruction: `(2q + 1) ∣ q (q^2 + 1)(q^2 + q + 1)`. -/
theorem two_q_add_one_dvd_poly (M : MooreSpreadSystem D) :
    (2 * q + 1) ∣ q * (q ^ 2 + 1) * (q ^ 2 + q + 1) :=
  ⟨Module.finrank ℚ (LinearMap.range M.E_q.mulVecLin), M.two_q_add_one_mul_rank_E_q.symm⟩

end MooreSpreadSystem

/-! ### Universal Arithmetic Obstruction: `q = 2 ∨ q = 7` -/

/-- Pure arithmetic lemma: `(2q + 1) ∣ q(q^2 + 1)(q^2 + q + 1)` implies `(2q + 1) ∣ 15`. -/
theorem steiner_moore_dvd_15_of_dvd {q : ℕ}
    (hdvd : (2 * q + 1) ∣ q * (q ^ 2 + 1) * (q ^ 2 + q + 1)) :
    (2 * q + 1) ∣ 15 := by
  have h32 : (2 * q + 1) ∣ 32 * (q * (q ^ 2 + 1) * (q ^ 2 + q + 1)) :=
    dvd_mul_of_dvd_right hdvd 32
  have hsum : (2 * q + 1) ∣ 32 * (q * (q ^ 2 + 1) * (q ^ 2 + q + 1)) + 15 := by
    refine ⟨16 * q ^ 4 + 8 * q ^ 3 + 28 * q ^ 2 + 2 * q + 15, ?_⟩
    ring
  exact (Nat.dvd_add_right h32).mp hsum

/-- Universal spectral obstruction: if a Steiner system `S(2, q + 1, (q + 1)(q^2 + 1))`
admits a Moore spread system, then `(2q + 1) ∣ 15`. -/
theorem steiner_moore_dvd_15 {q : ℕ} {D : SteinerSystem q} (M : MooreSpreadSystem D) :
    (2 * q + 1) ∣ 15 :=
  steiner_moore_dvd_15_of_dvd M.two_q_add_one_dvd_poly

/-- Universal classification of admissible orders `q ≥ 2`:
any Steiner system `S(2, q + 1, (q + 1)(q^2 + 1))` admitting a Moore spread system must have
`q = 2` (Hoffman–Singleton) or `q = 7` (the open degree-57 Moore graph). -/
theorem steiner_moore_q_eq_2_or_7 {q : ℕ} {D : SteinerSystem q} (M : MooreSpreadSystem D) :
    q = 2 ∨ q = 7 := by
  have hdvd : (2 * q + 1) ∣ 15 := steiner_moore_dvd_15 M
  have hle : 2 * q + 1 ≤ 15 := Nat.le_of_dvd (by decide) hdvd
  have hq : 2 ≤ q := D.hq
  have hqle : q ≤ 7 := by omega
  rcases hdvd with ⟨k, hk⟩
  interval_cases q <;> omega

end Graphs.Steiner
