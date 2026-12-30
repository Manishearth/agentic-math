import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Rat.Defs
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Zify

/-!
# Conway-99 Family, Adjacency Algebra, and Spectral Projections

This module defines the Conway strongly regular graph family `srg(v, k, 1, 2)` and the
specific Conway-99 parameters `srg(99, 14, 1, 2)`.

Main results:
* `adjMatrix_sq_add_adjMatrix`: the quadratic identity `A^2 + A - (k - 2)I = 2J` over any
  commutative ring `R`.
* `card_formula`: `2 * |V| = k^2 + 2` for any nonempty `srg(v, k, 1, 2)`.
* `conway_family_params`: purely over `ℚ`, any nonempty `srg(v, k, 1, 2)` with `k > 2`
  satisfies `2 * |V| = k^2 + 2` and `k ∈ {4, 14, 22, 112, 994}`, with `4 < k < 16 ↔ k = 14`.
* Explicit rational spectral idempotents `E3` and `Em4` for Conway-99 (`k = 14, v = 99`),
  their orthogonality/completeness, and the trace formula
  `tr(T_g E3) = (4 a0(g) + a1(g) - 18) / 7`.
* Integrality of `tr(T_g E3)` for automorphisms `g` of order dividing `2` or `3`, yielding
  the divisibility constraint `7 ∣ (4 * a0(g) + a1(g) - 18)`.
-/

open scoped BigOperators Matrix
open Matrix SimpleGraph

namespace Graphs.Conway99

/-- A finite simple graph belongs to the Conway family `srg(v, k, 1, 2)` if it is
`k`-regular, every adjacent pair has exactly `1` common neighbor, and every distinct
non-adjacent pair has exactly `2` common neighbors. -/
structure IsConwayFamily {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop where
  deg : ∀ v : V, (G.neighborFinset v).card = k
  adj_common : ∀ ⦃u v : V⦄, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = 1
  nonadj_common : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
    (G.neighborFinset u ∩ G.neighborFinset v).card = 2

/-- A Conway-99 graph is an `srg(99, 14, 1, 2)`. -/
structure IsConway99 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  card_eq : Fintype.card V = 99
  srg : IsConwayFamily G 14

/-- The all-ones matrix `J` over a ring `R`. -/
def allOnesMatrix (V : Type*) (R : Type*) [One R] : Matrix V V R :=
  Matrix.of (fun _ _ => (1 : R))

@[simp]
lemma allOnesMatrix_apply {V R : Type*} [One R] (u v : V) :
    allOnesMatrix V R u v = 1 := rfl

section AdjacencyAlgebra

variable {V : Type*} [Fintype V]

lemma allOnes_mul_allOnes (R : Type*) [CommRing R] :
    allOnesMatrix V R * allOnesMatrix V R = (Fintype.card V : R) • allOnesMatrix V R := by
  ext u v
  simp [Matrix.mul_apply, allOnesMatrix]

lemma trace_allOnesMatrix (R : Type*) [CommRing R] :
    (allOnesMatrix V R).trace = (Fintype.card V : R) := by
  simp [Matrix.trace, Matrix.diag, allOnesMatrix]

variable {G : SimpleGraph V} [DecidableRel G.Adj]

lemma trace_adjMatrix (R : Type*) [CommRing R] :
    (G.adjMatrix R).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, SimpleGraph.adjMatrix_apply]

variable [DecidableEq V]

lemma adjMatrix_mul_adjMatrix_apply (R : Type*) [CommRing R] (u v : V) :
    (G.adjMatrix R * G.adjMatrix R) u v =
      ((G.neighborFinset u ∩ G.neighborFinset v).card : R) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ w : V,
      G.adjMatrix R u w * G.adjMatrix R w v =
        if w ∈ G.neighborFinset u ∩ G.neighborFinset v then (1 : R) else 0 := by
    intro w
    simp only [SimpleGraph.adjMatrix_apply, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    by_cases hu : G.Adj u w <;> by_cases hv : G.Adj v w
    · have hwv : G.Adj w v := G.adj_symm hv
      simp [hu, hv, hwv]
    · have hwv : ¬ G.Adj w v := fun h => hv (G.adj_symm h)
      simp [hu, hv, hwv]
    · simp [hu]
    · simp [hu]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  congr 2
  ext w
  simp

/-- Fundamental quadratic adjacency identity `A^2 + A - (k - 2)I = 2J` for `srg(v, k, 1, 2)`
over any commutative ring `R`. -/
theorem adjMatrix_sq_add_adjMatrix (R : Type*) [CommRing R] {k : ℕ}
    (hG : IsConwayFamily G k) :
    G.adjMatrix R * G.adjMatrix R + G.adjMatrix R - ((k : R) - 2) • (1 : Matrix V V R) =
      (2 : R) • allOnesMatrix V R := by
  ext u v
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply, mul_one, adjMatrix_mul_adjMatrix_apply]
  by_cases huv : u = v
  · subst huv
    simp only [Finset.inter_self, hG.deg u, SimpleGraph.adjMatrix_apply,
      SimpleGraph.irrefl, ↓reduceIte, Matrix.one_apply_eq, mul_one]
    ring
  · simp only [Matrix.one_apply_ne huv, mul_zero, sub_zero]
    by_cases hadj : G.Adj u v
    · rw [hG.adj_common hadj]
      simp [SimpleGraph.adjMatrix_apply, hadj]
      ring
    · rw [hG.nonadj_common huv hadj]
      simp [SimpleGraph.adjMatrix_apply, hadj]

lemma adjMatrix_mul_allOnes (R : Type*) [CommRing R] {k : ℕ}
    (hG : IsConwayFamily G k) :
    G.adjMatrix R * allOnesMatrix V R = (k : R) • allOnesMatrix V R := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [allOnesMatrix_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ w : V, G.adjMatrix R u w = if w ∈ G.neighborFinset u then (1 : R) else 0 := by
    intro w
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborFinset]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hfilter : Finset.univ.filter (fun w => w ∈ G.neighborFinset u) = G.neighborFinset u := by
    ext w; simp
  rw [hfilter, hG.deg u]

lemma allOnes_mul_adjMatrix (R : Type*) [CommRing R] {k : ℕ}
    (hG : IsConwayFamily G k) :
    allOnesMatrix V R * G.adjMatrix R = (k : R) • allOnesMatrix V R := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [allOnesMatrix_apply, one_mul, Matrix.smul_apply, smul_eq_mul, mul_one]
  have hterm : ∀ w : V, G.adjMatrix R w v = if w ∈ G.neighborFinset v then (1 : R) else 0 := by
    intro w
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborFinset, adj_comm]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hfilter : Finset.univ.filter (fun w => w ∈ G.neighborFinset v) = G.neighborFinset v := by
    ext w; simp
  rw [hfilter, hG.deg v]

/-- Vertex-count relation `2 * |V| = k^2 + 2` for any nonempty `srg(v, k, 1, 2)`. -/
theorem card_formula [Nonempty V] {k : ℕ} (hG : IsConwayFamily G k) :
    2 * Fintype.card V = k ^ 2 + 2 := by
  have hquad := adjMatrix_sq_add_adjMatrix ℤ hG
  have hmul := congrArg (fun M => M * allOnesMatrix V ℤ) hquad
  rw [sub_mul, add_mul, Matrix.mul_assoc, adjMatrix_mul_allOnes ℤ hG,
    Matrix.mul_smul, adjMatrix_mul_allOnes ℤ hG, smul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, allOnes_mul_allOnes ℤ, smul_smul] at hmul
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hentry := congrArg (fun M => M v₀ v₀) hmul
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply, mul_one] at hentry
  zify
  linarith

end AdjacencyAlgebra

/-! ### Elementary Rational Trace Lemmas -/

section RationalTrace

private lemma trace_mulVecLin {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℚ) :
    LinearMap.trace ℚ (V → ℚ) M.mulVecLin = M.trace := by
  let b := Pi.basisFun ℚ V
  rw [LinearMap.trace_eq_matrix_trace ℚ b]
  congr 1
  ext u v
  rw [LinearMap.toMatrix_apply]
  simp [b]

/-- Trace of a linear endomorphism on a product decomposes as the sum of the traces of its
diagonal blocks. -/
private lemma trace_prod_eq_add {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module ℚ M₁] [Module.Finite ℚ M₁]
    [AddCommGroup M₂] [Module ℚ M₂] [Module.Finite ℚ M₂]
    (f : M₁ × M₂ →ₗ[ℚ] M₁ × M₂) :
    LinearMap.trace ℚ (M₁ × M₂) f =
      LinearMap.trace ℚ M₁ ((LinearMap.fst ℚ M₁ M₂).comp (f.comp (LinearMap.inl ℚ M₁ M₂))) +
      LinearMap.trace ℚ M₂ ((LinearMap.snd ℚ M₁ M₂).comp (f.comp (LinearMap.inr ℚ M₁ M₂))) := by
  let b₁ := Module.finBasis ℚ M₁
  let b₂ := Module.finBasis ℚ M₂
  let b := b₁.prod b₂
  rw [LinearMap.trace_eq_matrix_trace ℚ b,
      LinearMap.trace_eq_matrix_trace ℚ b₁,
      LinearMap.trace_eq_matrix_trace ℚ b₂]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp [b, b₁, b₂, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
  · apply Finset.sum_congr rfl
    intro j _
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp [b, b₁, b₂, Module.Basis.prod_apply, Module.Basis.prod_repr_inr]

private lemma isCompl_range_ker_of_idempotent {M : Type*}
    [AddCommGroup M] [Module ℚ M]
    (e : M →ₗ[ℚ] M) (he : e.comp e = e) :
    IsCompl (LinearMap.range e) (LinearMap.ker e) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro x ⟨y, rfl⟩ hx
    rw [LinearMap.mem_ker] at hx
    have hxy : e (e y) = e y := LinearMap.congr_fun he y
    rw [← hxy, hx]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : x = e x + (x - e x) := by abel
    rw [hx]
    refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
    have hxx : e (e x) = e x := LinearMap.congr_fun he x
    rw [LinearMap.mem_ker, map_sub, hxx, sub_self]

/-- For an idempotent linear map `e` on a finite-dimensional `ℚ`-vector space, its trace
equals the dimension of its range. -/
theorem linearMap_trace_idempotent {M : Type*}
    [AddCommGroup M] [Module ℚ M] [Module.Finite ℚ M]
    (e : M →ₗ[ℚ] M) (he : e.comp e = e) :
    LinearMap.trace ℚ M e = (Module.finrank ℚ (LinearMap.range e) : ℚ) := by
  have hcompl := isCompl_range_ker_of_idempotent e he
  let equiv : (LinearMap.range e × LinearMap.ker e) ≃ₗ[ℚ] M :=
    Submodule.prodEquivOfIsCompl (LinearMap.range e) (LinearMap.ker e) hcompl
  let f : (LinearMap.range e × LinearMap.ker e) →ₗ[ℚ] (LinearMap.range e × LinearMap.ker e) :=
    (equiv.symm.toLinearMap.comp e).comp equiv.toLinearMap
  have hconj : LinearMap.trace ℚ M e =
      LinearMap.trace ℚ (LinearMap.range e × LinearMap.ker e) f := by
    dsimp only [f]
    rw [LinearMap.comp_assoc]
    exact (LinearMap.trace_conj' e equiv.symm).symm
  rw [hconj, trace_prod_eq_add]
  have hfst : (LinearMap.fst ℚ (LinearMap.range e) (LinearMap.ker e)).comp
      (f.comp (LinearMap.inl ℚ (LinearMap.range e) (LinearMap.ker e))) = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨x, y, hy⟩
    have hex : e x = x := by
      rw [← hy]
      exact LinearMap.congr_fun he y
    have hfe : f (⟨x, y, hy⟩, 0) = (⟨x, y, hy⟩, 0) := by
      apply equiv.injective
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply]
      simp [equiv, hex]
    simp [hfe]
  have hsnd : (LinearMap.snd ℚ (LinearMap.range e) (LinearMap.ker e)).comp
      (f.comp (LinearMap.inr ℚ (LinearMap.range e) (LinearMap.ker e))) = 0 := by
    apply LinearMap.ext; rintro ⟨x, hx⟩
    rw [LinearMap.mem_ker] at hx
    have hfe : f (0, ⟨x, hx⟩) = 0 := by
      apply equiv.injective
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply]
      simp [equiv, hx]
    simp [hfe]
  rw [hfst, hsnd, LinearMap.trace_id, map_zero, add_zero]

/-- For an idempotent rational matrix `E`, `E.trace` is a natural number (the rank of `E`). -/
theorem matrix_trace_idempotent {V : Type*} [Fintype V] [DecidableEq V]
    (E : Matrix V V ℚ) (hE : E * E = E) :
    ∃ r : ℕ, E.trace = (r : ℚ) := by
  let e : (V → ℚ) →ₗ[ℚ] (V → ℚ) := E.mulVecLin
  have he : e.comp e = e := by
    rw [← Matrix.mulVecLin_mul, hE]
  refine ⟨Module.finrank ℚ (LinearMap.range e), ?_⟩
  rw [← trace_mulVecLin E, linearMap_trace_idempotent e he]

/-- If `T : M →ₗ[ℚ] M` satisfies `T^2 = c • id` where `c` is not a square in `ℚ`, then
`dim_ℚ M` is even and `tr(T) = 0`. -/
theorem trace_zero_of_sq_eq_nonsquare :
    ∀ (n : ℕ) {M : Type*} [AddCommGroup M] [Module ℚ M] [Module.Finite ℚ M]
      (T : M →ₗ[ℚ] M) (c : ℚ),
      Module.finrank ℚ M = n →
      T.comp T = c • LinearMap.id →
      (∀ q : ℚ, q ^ 2 ≠ c) →
      ∃ m : ℕ, n = 2 * m ∧ LinearMap.trace ℚ M T = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M _ _ _ T c hdim hsq hnsq
    by_cases hn : n = 0
    · refine ⟨0, by omega, ?_⟩
      have : Subsingleton M := Module.finrank_zero_iff.mp (hdim.trans hn)
      have hT0 : T = 0 := Subsingleton.elim T 0
      rw [hT0, map_zero]
    · have hnt : Nontrivial M := by
        rw [← Module.finrank_pos_iff (R := ℚ)]
        omega
      obtain ⟨v, hv⟩ := exists_ne (0 : M)
      have hTTv : T (T v) = c • v := LinearMap.congr_fun hsq v
      have hli : LinearIndependent ℚ ![v, T v] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
        by_cases hg1 : g 1 = 0
        · simp only [hg1, zero_smul, add_zero] at hg
          have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hv
          intro i; fin_cases i <;> assumption
        · exfalso
          have hTv : T v = (-(g 0 / g 1)) • v := by
            have h1 : g 1 • T v = -(g 0 • v) := eq_neg_of_add_eq_zero_right hg
            calc T v = (g 1)⁻¹ • (g 1 • T v) := by rw [inv_smul_smul₀ hg1]
              _ = (g 1)⁻¹ • (-(g 0 • v)) := by rw [h1]
              _ = (-(g 0 / g 1)) • v := by
                rw [smul_neg, smul_smul, ← neg_smul]; congr 1; ring
          have hTTv' : T (T v) = c • v := hTTv
          rw [hTv, map_smul, hTv, smul_smul] at hTTv'
          have hsub : ((-(g 0 / g 1)) ^ 2 - c) • v = 0 := by
            rw [sub_smul, sq, hTTv', sub_self]
          have hq : (-(g 0 / g 1)) ^ 2 - c = 0 := (smul_eq_zero.mp hsub).resolve_right hv
          exact hnsq (-(g 0 / g 1)) (sub_eq_zero.mp hq)
      let U : Submodule ℚ M := Submodule.span ℚ (Set.range ![v, T v])
      have hU_inv : ∀ u ∈ U, T u ∈ U := by
        intro u hu
        rw [Submodule.mem_span_range_iff_exists_fun] at hu
        obtain ⟨a, rfl⟩ := hu
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_add, map_smul, hTTv]
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨![c * a 1, a 0], ?_⟩
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [mul_smul, add_comm, smul_comm]
      have hU_dim : Module.finrank ℚ U = 2 := by
        dsimp only [U]
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl U
      have hdim_add : Module.finrank ℚ U + Module.finrank ℚ W = n := by
        rw [← hdim]
        exact Submodule.finrank_add_eq_of_isCompl hcompl
      have hW_lt : Module.finrank ℚ W < n := by omega
      let equiv : (U × W) ≃ₗ[ℚ] M := Submodule.prodEquivOfIsCompl U W hcompl
      let f : (U × W) →ₗ[ℚ] (U × W) := (equiv.symm.toLinearMap.comp T).comp equiv.toLinearMap
      let f₁ : U →ₗ[ℚ] U := (LinearMap.fst ℚ U W).comp (f.comp (LinearMap.inl ℚ U W))
      let f₂ : W →ₗ[ℚ] W := (LinearMap.snd ℚ U W).comp (f.comp (LinearMap.inr ℚ U W))
      have hconj : LinearMap.trace ℚ M T = LinearMap.trace ℚ (U × W) f := by
        dsimp only [f]
        rw [LinearMap.comp_assoc]
        exact (LinearMap.trace_conj' T equiv.symm).symm
      have hf_inl : ∀ u : U, f (u, 0) = (⟨T u.1, hU_inv u.1 u.2⟩, 0) := by
        intro u
        apply equiv.injective
        simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply]
        simp [equiv]
      have htr1 : LinearMap.trace ℚ U f₁ = 0 := by
        let bU : Module.Basis (Fin 2) ℚ U := Module.Basis.span hli
        rw [LinearMap.trace_eq_matrix_trace ℚ bU]
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, LinearMap.toMatrix_apply]
        have hb0 : (bU 0 : M) = v := congrArg Subtype.val (Module.Basis.span_apply hli 0)
        have hb1 : (bU 1 : M) = T v := congrArg Subtype.val (Module.Basis.span_apply hli 1)
        have hf1_0 : f₁ (bU 0) = bU 1 := by
          apply Subtype.ext
          have h := congrArg Prod.fst (hf_inl (bU 0))
          simpa [f₁, hb0, hb1] using congrArg Subtype.val h
        have hf1_1 : f₁ (bU 1) = c • bU 0 := by
          apply Subtype.ext
          have h := congrArg Prod.fst (hf_inl (bU 1))
          simpa [f₁, hb0, hb1, hTTv] using congrArg Subtype.val h
        rw [hf1_0, hf1_1, bU.repr_self, map_smul, bU.repr_self]
        simp
      have hf2_sq : f₂.comp f₂ = c • LinearMap.id := by
        apply LinearMap.ext; intro w
        have hff : f (f (0, w)) = c • (0, w) := by
          apply equiv.injective
          simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearEquiv.apply_symm_apply, map_smul]
          exact LinearMap.congr_fun hsq (equiv (0, w))
        rcases hfw : f (0, w) with ⟨u', w'⟩
        have hdecomp : f (u', w') = f (u', 0) + f (0, w') := by
          rw [← map_add]; simp
        rw [hfw, hdecomp, hf_inl u'] at hff
        have hsnd := congrArg Prod.snd hff
        simp only [Prod.snd_add, zero_add, Prod.smul_snd] at hsnd
        have hw' : (f (0, w)).2 = w' := by rw [hfw]
        change (f (0, (f (0, w)).2)).2 = c • w
        rw [hw', hsnd]
      obtain ⟨m', hm'W, htr2⟩ := ih (Module.finrank ℚ W) hW_lt f₂ c rfl hf2_sq hnsq
      refine ⟨m' + 1, by omega, ?_⟩
      rw [hconj, trace_prod_eq_add, htr1, htr2, add_zero]

/-- Restricting a commuting linear map `S` to the range of an idempotent `P` preserves
the trace of `S ∘ P`. -/
private lemma trace_mul_idempotent_eq_restrict {M : Type*}
    [AddCommGroup M] [Module ℚ M] [Module.Finite ℚ M]
    (S P : M →ₗ[ℚ] M) (hP : P.comp P = P) (_hcomm : S.comp P = P.comp S)
    (hmaps : ∀ x ∈ LinearMap.range P, S x ∈ LinearMap.range P) :
    LinearMap.trace ℚ M (S.comp P) =
      LinearMap.trace ℚ (LinearMap.range P) (S.restrict hmaps) := by
  let W := LinearMap.range P
  have hcompl := isCompl_range_ker_of_idempotent P hP
  let equiv : (W × LinearMap.ker P) ≃ₗ[ℚ] M :=
    Submodule.prodEquivOfIsCompl W (LinearMap.ker P) hcompl
  let f : (W × LinearMap.ker P) →ₗ[ℚ] (W × LinearMap.ker P) :=
    (equiv.symm.toLinearMap.comp (S.comp P)).comp equiv.toLinearMap
  have hconj : LinearMap.trace ℚ M (S.comp P) =
      LinearMap.trace ℚ (W × LinearMap.ker P) f := by
    dsimp only [f]
    rw [LinearMap.comp_assoc]
    exact (LinearMap.trace_conj' (S.comp P) equiv.symm).symm
  rw [hconj, trace_prod_eq_add]
  have hfst : (LinearMap.fst ℚ W (LinearMap.ker P)).comp
      (f.comp (LinearMap.inl ℚ W (LinearMap.ker P))) = S.restrict hmaps := by
    apply LinearMap.ext; rintro ⟨x, y, hy⟩
    have hPx : P x = x := by rw [← hy]; exact LinearMap.congr_fun hP y
    have hfe : f (⟨x, y, hy⟩, 0) = (⟨S x, hmaps x ⟨y, hy⟩⟩, 0) := by
      apply equiv.injective
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply]
      simp [equiv, hPx]
    exact congrArg Prod.fst hfe
  have hsnd : (LinearMap.snd ℚ W (LinearMap.ker P)).comp
      (f.comp (LinearMap.inr ℚ W (LinearMap.ker P))) = 0 := by
    apply LinearMap.ext; rintro ⟨x, hx⟩
    rw [LinearMap.mem_ker] at hx
    have hfe : f (0, ⟨x, hx⟩) = 0 := by
      apply equiv.injective
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply]
      simp [equiv, hx]
    simp [hfe]
  rw [hfst, hsnd, map_zero, add_zero]

/-- An involutive linear map `T^2 = id` on a finite-dimensional `ℚ`-vector space has
integer trace. -/
theorem trace_int_of_order_two {M : Type*}
    [AddCommGroup M] [Module ℚ M] [Module.Finite ℚ M]
    (T : M →ₗ[ℚ] M) (hT2 : T.comp T = LinearMap.id) :
    ∃ z : ℤ, LinearMap.trace ℚ M T = (z : ℚ) := by
  let Pplus : M →ₗ[ℚ] M := (1 / 2 : ℚ) • (LinearMap.id + T)
  let Pminus : M →ₗ[ℚ] M := (1 / 2 : ℚ) • (LinearMap.id - T)
  have hPp : Pplus.comp Pplus = Pplus := by
    apply LinearMap.ext; intro x
    have hx : T (T x) = x := LinearMap.congr_fun hT2 x
    dsimp only [Pplus]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_smul, map_add, hx]
    module
  have hPm : Pminus.comp Pminus = Pminus := by
    apply LinearMap.ext; intro x
    have hx : T (T x) = x := LinearMap.congr_fun hT2 x
    dsimp only [Pminus]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_smul, map_sub, hx]
    module
  have hT_sub : T = Pplus - Pminus := by
    apply LinearMap.ext; intro x
    dsimp only [Pplus, Pminus]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
    module
  refine ⟨(Module.finrank ℚ (LinearMap.range Pplus) : ℤ) -
    (Module.finrank ℚ (LinearMap.range Pminus) : ℤ), ?_⟩
  rw [hT_sub, LinearMap.map_sub, linearMap_trace_idempotent Pplus hPp,
    linearMap_trace_idempotent Pminus hPm]
  push_cast
  rfl

/-- An order-3 linear map `T^3 = id` on a finite-dimensional `ℚ`-vector space has
integer trace. -/
theorem trace_int_of_order_three {M : Type*}
    [AddCommGroup M] [Module ℚ M] [Module.Finite ℚ M]
    (T : M →ₗ[ℚ] M) (hT3 : (T.comp T).comp T = LinearMap.id) :
    ∃ z : ℤ, LinearMap.trace ℚ M T = (z : ℚ) := by
  let Q : M →ₗ[ℚ] M := (1 / 3 : ℚ) • (LinearMap.id + T + T.comp T)
  have hQ_idem : Q.comp Q = Q := by
    apply LinearMap.ext; intro x
    have h1 : T (T (T x)) = x := LinearMap.congr_fun hT3 x
    dsimp only [Q]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_smul, map_add, h1]
    module
  have hTQ : T.comp Q = Q := by
    apply LinearMap.ext; intro x
    have h1 : T (T (T x)) = x := LinearMap.congr_fun hT3 x
    dsimp only [Q]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_smul, map_add, h1]
    module
  have hQT : Q.comp T = Q := by
    apply LinearMap.ext; intro x
    have h1 : T (T (T x)) = x := LinearMap.congr_fun hT3 x
    dsimp only [Q]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, h1]
    module
  have hcompl := isCompl_range_ker_of_idempotent Q hQ_idem
  let equiv : (LinearMap.range Q × LinearMap.ker Q) ≃ₗ[ℚ] M :=
    Submodule.prodEquivOfIsCompl (LinearMap.range Q) (LinearMap.ker Q) hcompl
  let f : (LinearMap.range Q × LinearMap.ker Q) →ₗ[ℚ] (LinearMap.range Q × LinearMap.ker Q) :=
    (equiv.symm.toLinearMap.comp T).comp equiv.toLinearMap
  have hT_ker : ∀ x ∈ LinearMap.ker Q, T x ∈ LinearMap.ker Q := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    calc Q (T x) = (Q.comp T) x := rfl
      _ = Q x := by rw [hQT]
      _ = 0 := hx
  let Tker : LinearMap.ker Q →ₗ[ℚ] LinearMap.ker Q := T.restrict hT_ker
  let Jop : LinearMap.ker Q →ₗ[ℚ] LinearMap.ker Q := (2 : ℚ) • Tker + LinearMap.id
  have hJop_sq : Jop.comp Jop = (-3 : ℚ) • LinearMap.id := by
    apply LinearMap.ext; rintro ⟨x, hx⟩
    apply Subtype.ext
    rw [LinearMap.mem_ker] at hx
    have hsum : x + T x + T (T x) = 0 := by
      have h3 : (3 : ℚ) • Q x = 0 := by rw [hx, smul_zero]
      dsimp only [Q] at h3
      rw [LinearMap.smul_apply, smul_smul] at h3
      norm_num at h3
      exact h3
    have hTT : T (T x) = -(x + T x) := eq_neg_of_add_eq_zero_right hsum
    change (2 : ℚ) • T ((2 : ℚ) • T x + x) + ((2 : ℚ) • T x + x) = (-3 : ℚ) • x
    rw [map_add, map_smul, hTT]
    module
  have hnsq_neg3 : ∀ q : ℚ, q ^ 2 ≠ (-3 : ℚ) := by
    intro q
    have h0 : (0 : ℚ) ≤ q ^ 2 := sq_nonneg q
    linarith
  obtain ⟨m, hm_dim, htr_Jop⟩ := trace_zero_of_sq_eq_nonsquare
    (Module.finrank ℚ (LinearMap.ker Q)) Jop (-3) rfl hJop_sq hnsq_neg3
  have htr_Tker : LinearMap.trace ℚ (LinearMap.ker Q) Tker = -(m : ℚ) := by
    have h1 : (2 : ℚ) * LinearMap.trace ℚ (LinearMap.ker Q) Tker +
        (Module.finrank ℚ (LinearMap.ker Q) : ℚ) = 0 := by
      have := htr_Jop
      dsimp only [Jop] at this
      rw [LinearMap.map_add, LinearMap.map_smul, LinearMap.trace_id, smul_eq_mul] at this
      exact this
    rw [hm_dim] at h1
    push_cast at h1
    linarith
  refine ⟨(Module.finrank ℚ (LinearMap.range Q) : ℤ) - (m : ℤ), ?_⟩
  have hconj : LinearMap.trace ℚ M T =
      LinearMap.trace ℚ (LinearMap.range Q × LinearMap.ker Q) f := by
    dsimp only [f]
    rw [LinearMap.comp_assoc]
    exact (LinearMap.trace_conj' T equiv.symm).symm
  rw [hconj, trace_prod_eq_add]
  have hfst : (LinearMap.fst ℚ (LinearMap.range Q) (LinearMap.ker Q)).comp
      (f.comp (LinearMap.inl ℚ (LinearMap.range Q) (LinearMap.ker Q))) = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨x, y, hy⟩
    have hTx : T x = x := by
      rw [← hy]
      exact LinearMap.congr_fun hTQ y
    have hfe : f (⟨x, y, hy⟩, 0) = (⟨x, y, hy⟩, 0) := by
      apply equiv.injective
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply]
      simp [equiv, hTx]
    exact congrArg Prod.fst hfe
  have hsnd : (LinearMap.snd ℚ (LinearMap.range Q) (LinearMap.ker Q)).comp
      (f.comp (LinearMap.inr ℚ (LinearMap.range Q) (LinearMap.ker Q))) = Tker := by
    apply LinearMap.ext; rintro ⟨x, hx⟩
    have hfe : f (0, ⟨x, hx⟩) = (0, ⟨T x, hT_ker x hx⟩) := by
      apply equiv.injective
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply]
      simp [equiv]
    exact congrArg Prod.snd hfe
  rw [hfst, hsnd, LinearMap.trace_id, htr_Tker]
  push_cast
  ring

end RationalTrace

/-! ### Classification of the Conway Family `srg(v, k, 1, 2)` -/

section FamilyClassification

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma divisors_of_63 :
    ∀ n ∈ Finset.Icc 1 63, n ∣ 63 →
      n = 1 ∨ n = 3 ∨ n = 7 ∨ n = 9 ∨ n = 21 ∨ n = 63 := by
  decide

/-- Purely rational proof of the Conway family parameter classification:
any nonempty `srg(v, k, 1, 2)` with `k > 2` has `2|V| = k^2 + 2` and
`k ∈ {4, 14, 22, 112, 994}`. -/
theorem conway_family_params [Nonempty V] {k : ℕ}
    (hG : IsConwayFamily G k) (hk : 2 < k) :
    2 * Fintype.card V = k ^ 2 + 2 ∧
      (k = 4 ∨ k = 14 ∨ k = 22 ∨ k = 112 ∨ k = 994) := by
  have hcard : 2 * Fintype.card V = k ^ 2 + 2 := card_formula hG
  refine ⟨hcard, ?_⟩
  set v : ℕ := Fintype.card V
  have hv_pos : 0 < v := Fintype.card_pos
  have hv_ne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
  let A : Matrix V V ℚ := G.adjMatrix ℚ
  let J : Matrix V V ℚ := allOnesMatrix V ℚ
  let P : Matrix V V ℚ := 1 - (1 / (v : ℚ)) • J
  have hA2 : A * A + A - ((k : ℚ) - 2) • (1 : Matrix V V ℚ) = (2 : ℚ) • J :=
    adjMatrix_sq_add_adjMatrix ℚ hG
  have hAJ : A * J = (k : ℚ) • J := adjMatrix_mul_allOnes ℚ hG
  have hJA : J * A = (k : ℚ) • J := allOnes_mul_adjMatrix ℚ hG
  have hJJ : J * J = (v : ℚ) • J := allOnes_mul_allOnes ℚ
  have hPJ : P * J = 0 := by
    dsimp [P]
    rw [sub_mul, Matrix.one_mul, Matrix.smul_mul, hJJ, smul_smul,
      one_div_mul_cancel hv_ne, one_smul, sub_self]
  have hJP : J * P = 0 := by
    dsimp [P]
    rw [mul_sub, Matrix.mul_one, Matrix.mul_smul, hJJ, smul_smul,
      one_div_mul_cancel hv_ne, one_smul, sub_self]
  have hPP : P * P = P := by
    dsimp [P]
    rw [mul_sub, Matrix.mul_one, Matrix.mul_smul]
    have hPJ' : (1 - (1 / (v : ℚ)) • J) * J = 0 := hPJ
    rw [hPJ', smul_zero, sub_zero]
  have hAP_comm : A * P = P * A := by
    dsimp [P]
    rw [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
      hAJ, hJA]
  have hquadP : (A * A + A - ((k : ℚ) - 2) • (1 : Matrix V V ℚ)) * P = 0 := by
    rw [hA2, Matrix.smul_mul, hJP, smul_zero]
  have hAP2 : A * A * P = ((k : ℚ) - 2) • P - A * P := by
    have h1 := hquadP
    rw [sub_mul, add_mul, Matrix.smul_mul, Matrix.one_mul] at h1
    exact eq_sub_of_add_eq (sub_eq_zero.mp h1)
  have htrP : P.trace = (v : ℚ) - 1 := by
    dsimp [P]
    rw [Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, trace_allOnesMatrix,
      smul_eq_mul, one_div_mul_cancel hv_ne]
  have htrAP : (A * P).trace = -(k : ℚ) := by
    dsimp [P]
    rw [mul_sub, Matrix.mul_one, Matrix.mul_smul, hAJ, smul_smul,
      Matrix.trace_sub, trace_adjMatrix, Matrix.trace_smul, trace_allOnesMatrix, smul_eq_mul]
    field_simp [hv_ne]
    ring
  -- Step 1: Show `4k - 7` is a square in `ℚ`
  have hsq_rat : ∃ q : ℚ, q ^ 2 = (4 * (k : ℚ) - 7) := by
    by_contra hnsq
    push Not at hnsq
    let M2 : Matrix V V ℚ := (2 : ℚ) • A + 1
    let B : Matrix V V ℚ := M2 * P
    have hM2P_comm : P * M2 = M2 * P := by
      dsimp only [M2]
      rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hAP_comm.symm,
        Matrix.mul_one, Matrix.one_mul]
    have hM2_sq : M2 * M2 = (4 : ℚ) • (A * A) + (4 : ℚ) • A + 1 := by
      dsimp only [M2]
      rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      ext u v'
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hB_sq : B * B = (4 * (k : ℚ) - 7) • P := by
      have hB_calc : B * B = (4 : ℚ) • (A * A * P) + (4 : ℚ) • (A * P) + P := by
        calc B * B = M2 * (P * M2) * P := by simp only [B, Matrix.mul_assoc]
          _ = M2 * (M2 * P) * P := by rw [hM2P_comm]
          _ = (M2 * M2) * (P * P) := by simp only [Matrix.mul_assoc]
          _ = (M2 * M2) * P := by rw [hPP]
          _ = (4 : ℚ) • (A * A * P) + (4 : ℚ) • (A * P) + P := by
                rw [hM2_sq, add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
      rw [hB_calc, hAP2]
      ext u v'
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    let pLin : (V → ℚ) →ₗ[ℚ] (V → ℚ) := P.mulVecLin
    let mLin : (V → ℚ) →ₗ[ℚ] (V → ℚ) := M2.mulVecLin
    have hP_idem : pLin.comp pLin = pLin := by rw [← Matrix.mulVecLin_mul, hPP]
    have hcomm : mLin.comp pLin = pLin.comp mLin := by
      rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hM2P_comm]
    have hmaps : ∀ x ∈ LinearMap.range pLin, mLin x ∈ LinearMap.range pLin := by
      rintro x ⟨y, rfl⟩
      exact ⟨mLin y, (LinearMap.congr_fun hcomm y).symm⟩
    let W := LinearMap.range pLin
    let T : W →ₗ[ℚ] W := mLin.restrict hmaps
    have hT_sq : T.comp T = (4 * (k : ℚ) - 7) • LinearMap.id := by
      apply LinearMap.ext; rintro ⟨x, y, rfl⟩
      apply Subtype.ext
      have hB_lin : (mLin.comp pLin).comp (mLin.comp pLin) = (4 * (k : ℚ) - 7) • pLin := by
        rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul]
        change (B * B).mulVecLin = (4 * (k : ℚ) - 7) • pLin
        rw [hB_sq]
        apply LinearMap.ext; intro z
        simp [pLin]
      have hPy : pLin (pLin y) = pLin y := LinearMap.congr_fun hP_idem y
      have hxy : mLin (mLin (pLin y)) = (4 * (k : ℚ) - 7) • pLin y := by
        have h1 := LinearMap.congr_fun hB_lin y
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1
        have h2 : pLin (mLin (pLin y)) = mLin (pLin (pLin y)) :=
          (LinearMap.congr_fun hcomm (pLin y)).symm
        rw [h2, hPy] at h1
        exact h1
      exact hxy
    have htr_B_eq_T : B.trace = LinearMap.trace ℚ W T := by
      rw [← trace_mulVecLin B]
      change LinearMap.trace ℚ (V → ℚ) (M2 * P).mulVecLin = _
      rw [Matrix.mulVecLin_mul]
      exact trace_mul_idempotent_eq_restrict mLin pLin hP_idem hcomm hmaps
    obtain ⟨_, _, htrT⟩ := trace_zero_of_sq_eq_nonsquare (Module.finrank ℚ W) T
      (4 * (k : ℚ) - 7) rfl hT_sq hnsq
    have htrB : B.trace = (v : ℚ) - 1 - 2 * (k : ℚ) := by
      dsimp [B, M2]
      rw [add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, htrAP, htrP]
      ring
    have hv_eq : (v : ℚ) - 1 - 2 * (k : ℚ) = 0 := by linarith
    have hcard_q : (2 : ℚ) * (v : ℚ) = (k : ℚ) ^ 2 + 2 := by exact_mod_cast hcard
    have hk_eq : (k : ℚ) * ((k : ℚ) - 4) = 0 := by linarith
    have hk4 : k = 4 := by
      rcases mul_eq_zero.mp hk_eq with hk0 | hk4'
      · exfalso
        have : k = 0 := by exact_mod_cast hk0
        omega
      · have : (k : ℚ) = 4 := sub_eq_zero.mp hk4'
        exact_mod_cast this
    subst hk4
    exact hnsq 3 (by norm_num)
  -- Step 2: Extract positive integer `d` with `d^2 = 4k - 7`
  obtain ⟨q, hq⟩ := hsq_rat
  have hq_den : q.den = 1 := by
    have h1 : (q.num : ℚ) ^ 2 = (4 * (k : ℚ) - 7) * (q.den : ℚ) ^ 2 := by
      have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hqr : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      rw [hqr, div_pow] at hq
      exact (div_eq_iff (pow_ne_zero 2 hqd)).mp hq
    have h1_int : q.num ^ 2 = (4 * (k : ℤ) - 7) * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
    have hdvd : (q.den : ℤ) ∣ q.num ^ 2 := by
      refine ⟨(4 * (k : ℤ) - 7) * (q.den : ℤ), ?_⟩
      linarith
    have hcop_nat : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
    have hcop_z : IsCoprime (q.den : ℤ) (q.num.natAbs : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr hcop_nat
    have hdvd_abs : (q.den : ℤ) ∣ (q.num.natAbs : ℤ) ^ 2 := by
      have hsq_abs : (q.num.natAbs : ℤ) ^ 2 = q.num ^ 2 := Int.natAbs_sq q.num
      rwa [hsq_abs]
    have hdvd1 : (q.den : ℤ) ∣ 1 := by
      have hcop_sq : IsCoprime (q.den : ℤ) ((q.num.natAbs : ℤ) ^ 2) := hcop_z.pow_right
      exact hcop_sq.dvd_of_dvd_mul_left (by simpa using hdvd_abs)
    have hden_le : q.den ≤ 1 := by
      have := Int.le_of_dvd (by norm_num) hdvd1
      omega
    have hden_pos : 0 < q.den := q.pos
    omega
  set d : ℕ := q.num.natAbs with hd_def
  have hd_sq_z : (d : ℤ) ^ 2 = 4 * (k : ℤ) - 7 := by
    have hq_int : (q.num : ℚ) ^ 2 = 4 * (k : ℚ) - 7 := by
      have hqr : q = (q.num : ℚ) := by
        calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
          _ = (q.num : ℚ) := by simp [hq_den]
      rwa [← hqr]
    have hq_z : q.num ^ 2 = 4 * (k : ℤ) - 7 := by exact_mod_cast hq_int
    rw [hd_def, Int.natAbs_sq, hq_z]
  have hd_sq : d ^ 2 + 7 = 4 * k := by
    have h1 : ((d ^ 2 : ℕ) : ℤ) = 4 * (k : ℤ) - 7 := by simpa using hd_sq_z
    omega
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0] at hd_sq
    omega
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  -- Step 3: Build the rational spectral idempotent `Er` and use `trace(Er) ∈ ℕ`
  let s : ℚ := -(((d : ℚ) + 1) / 2)
  let Ms : Matrix V V ℚ := A - s • (1 : Matrix V V ℚ)
  let Er : Matrix V V ℚ := (1 / (d : ℚ)) • (Ms * P)
  have hEr_idem : Er * Er = Er := by
    have hd_q : (d : ℚ) ^ 2 + 7 = 4 * (k : ℚ) := by exact_mod_cast hd_sq
    have hcomm : P * Ms = Ms * P := by
      have h1 : P * (A - s • (1 : Matrix V V ℚ)) = P * A - s • P := by
        rw [mul_sub, Matrix.mul_smul, Matrix.mul_one]
      have h2 : (A - s • (1 : Matrix V V ℚ)) * P = A * P - s • P := by
        rw [sub_mul, Matrix.smul_mul, Matrix.one_mul]
      change P * (A - s • (1 : Matrix V V ℚ)) = (A - s • (1 : Matrix V V ℚ)) * P
      rw [h1, h2, hAP_comm]
    have hMs_sq : Ms * Ms = A * A - (2 * s) • A + (s ^ 2) • (1 : Matrix V V ℚ) := by
      change (A - s • (1 : Matrix V V ℚ)) * (A - s • (1 : Matrix V V ℚ)) = _
      rw [sub_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        smul_smul]
      ext u v'
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hmul : (Ms * P) * (Ms * P) = (d : ℚ) • (Ms * P) := by
      have h1 : (Ms * P) * (Ms * P) = A * A * P - (2 * s) • (A * P) + (s ^ 2) • P := by
        calc (Ms * P) * (Ms * P)
            = Ms * (P * Ms) * P := by simp only [Matrix.mul_assoc]
          _ = Ms * (Ms * P) * P := by rw [hcomm]
          _ = (Ms * Ms) * (P * P) := by simp only [Matrix.mul_assoc]
          _ = (Ms * Ms) * P := by rw [hPP]
          _ = A * A * P - (2 * s) • (A * P) + (s ^ 2) • P := by
                rw [hMs_sq, add_mul, sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
      rw [h1, hAP2, show Ms * P = A * P - s • P by
        change (A - s • (1 : Matrix V V ℚ)) * P = _
        rw [sub_mul, Matrix.smul_mul, Matrix.one_mul]]
      ext u v'
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hs1 : -(1 : ℚ) - 2 * s = (d : ℚ) := by dsimp [s]; ring
      have hs2 : ((k : ℚ) - 2) + s ^ 2 = -(d : ℚ) * s := by
        dsimp [s]; linarith
      linear_combination (A * P) u v' * hs1 + P u v' * hs2
    dsimp [Er]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul, smul_smul]
    have hinv : (1 / (d : ℚ)) * (1 / (d : ℚ)) * (d : ℚ) = 1 / (d : ℚ) := by
      field_simp [hd_ne]
    rw [hinv]
  obtain ⟨r, hr⟩ := matrix_trace_idempotent Er hEr_idem
  have htrEr : Er.trace = (1 / (d : ℚ)) * (-(k : ℚ) - s * ((v : ℚ) - 1)) := by
    dsimp [Er, Ms]
    rw [Matrix.trace_smul, smul_eq_mul, sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htrAP, htrP]
  -- Step 4: Deduce `d ∣ 63` from `tr(Er) = r ∈ ℕ`
  have hd_dvd_63 : d ∣ 63 := by
    have h1 : (r : ℚ) * (d : ℚ) = -(k : ℚ) - s * ((v : ℚ) - 1) := by
      rw [← hr, htrEr]
      field_simp [hd_ne]
    have hcard_q : (2 : ℚ) * (v : ℚ) = (k : ℚ) ^ 2 + 2 := by exact_mod_cast hcard
    have hd_q : (d : ℚ) ^ 2 + 7 = 4 * (k : ℚ) := by exact_mod_cast hd_sq
    have h63_q : (63 : ℚ) =
        (d : ℚ) * (16 * (k : ℚ) ^ 2 + (d : ℚ) ^ 3 - 2 * (d : ℚ) - 64 * (r : ℚ)) := by
      dsimp [s] at h1
      nlinarith [h1, hcard_q, hd_q]
    have h63_z : (63 : ℤ) =
        (d : ℤ) * (16 * (k : ℤ) ^ 2 + (d : ℤ) ^ 3 - 2 * (d : ℤ) - 64 * (r : ℤ)) := by
      exact_mod_cast h63_q
    have hdvd_z : (d : ℤ) ∣ 63 :=
      ⟨16 * (k : ℤ) ^ 2 + (d : ℤ) ^ 3 - 2 * (d : ℤ) - 64 * (r : ℤ), h63_z⟩
    exact Int.ofNat_dvd.mp hdvd_z
  have hd_le : d ≤ 63 := Nat.le_of_dvd (by norm_num) hd_dvd_63
  have hd_cases := divisors_of_63 d (Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩) hd_dvd_63
  rcases hd_cases with h1 | h3 | h7 | h9 | h21 | h63
  · rw [h1] at hd_sq; omega
  · rw [h3] at hd_sq; omega
  · rw [h7] at hd_sq; omega
  · rw [h9] at hd_sq; omega
  · rw [h21] at hd_sq; omega
  · rw [h63] at hd_sq; omega

/-- Among feasible Conway-family parameters (`k > 2`), `k = 14` is the unique value in `(4, 16)`. -/
theorem conway_family_unique_in_range [Nonempty V] {k : ℕ}
    (hG : IsConwayFamily G k) (hk : 2 < k) :
    (4 < k ∧ k < 16) ↔ k = 14 := by
  have ⟨_, hcases⟩ := conway_family_params hG hk
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega

end FamilyClassification

/-! ### Conway-99 Rational Spectral Projections and Automorphism Trace Law -/

section SpectralProjections

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Rational spectral idempotent onto the `3`-eigenspace (`dim = 54`) of Conway-99:
`E3 = (1/77) (44I + 11A - 2J)`. -/
def E3 : Matrix V V ℚ :=
  (1 / 77 : ℚ) • ((44 : ℚ) • (1 : Matrix V V ℚ) + (11 : ℚ) • G.adjMatrix ℚ -
    (2 : ℚ) • allOnesMatrix V ℚ)

/-- Rational spectral idempotent onto the `(-4)`-eigenspace (`dim = 44`) of Conway-99:
`Em4 = (1/63) (27I - 9A + J)`. -/
def Em4 : Matrix V V ℚ :=
  (1 / 63 : ℚ) • ((27 : ℚ) • (1 : Matrix V V ℚ) - (9 : ℚ) • G.adjMatrix ℚ +
    allOnesMatrix V ℚ)

/-- Rational spectral idempotent onto the `14`-eigenspace (`dim = 1`) of Conway-99:
`E14 = (1/99) J`. -/
def E14 (V : Type*) : Matrix V V ℚ :=
  (1 / 99 : ℚ) • allOnesMatrix V ℚ

variable {G}

lemma E3_add_Em4_add_E14 :
    E3 G + Em4 G + E14 V = 1 := by
  ext u v
  simp only [E3, Em4, E14, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply]
  ring

lemma E3_mul_E3 (hG : IsConway99 G) :
    E3 G * E3 G = E3 G := by
  have hA2 : G.adjMatrix ℚ * G.adjMatrix ℚ =
      (12 : ℚ) • (1 : Matrix V V ℚ) - G.adjMatrix ℚ + (2 : ℚ) • allOnesMatrix V ℚ := by
    have h := adjMatrix_sq_add_adjMatrix ℚ hG.srg
    ext u v
    have huv := congrArg (fun M => M u v) h
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Nat.cast_ofNat] at huv ⊢
    linarith
  have hAJ : G.adjMatrix ℚ * allOnesMatrix V ℚ = (14 : ℚ) • allOnesMatrix V ℚ := by
    simpa using adjMatrix_mul_allOnes ℚ hG.srg
  have hJA : allOnesMatrix V ℚ * G.adjMatrix ℚ = (14 : ℚ) • allOnesMatrix V ℚ := by
    simpa using allOnes_mul_adjMatrix ℚ hG.srg
  have hJJ : allOnesMatrix V ℚ * allOnesMatrix V ℚ = (99 : ℚ) • allOnesMatrix V ℚ := by
    rw [allOnes_mul_allOnes, hG.card_eq]; norm_num
  dsimp [E3]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [sub_mul, add_mul, mul_sub, mul_sub, mul_sub, mul_add, mul_add, mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
    hA2, hAJ, hJA, hJJ]
  ext u v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply]
  ring

lemma Em4_mul_Em4 (hG : IsConway99 G) :
    Em4 G * Em4 G = Em4 G := by
  have hA2 : G.adjMatrix ℚ * G.adjMatrix ℚ =
      (12 : ℚ) • (1 : Matrix V V ℚ) - G.adjMatrix ℚ + (2 : ℚ) • allOnesMatrix V ℚ := by
    have h := adjMatrix_sq_add_adjMatrix ℚ hG.srg
    ext u v
    have huv := congrArg (fun M => M u v) h
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Nat.cast_ofNat] at huv ⊢
    linarith
  have hAJ : G.adjMatrix ℚ * allOnesMatrix V ℚ = (14 : ℚ) • allOnesMatrix V ℚ := by
    simpa using adjMatrix_mul_allOnes ℚ hG.srg
  have hJA : allOnesMatrix V ℚ * G.adjMatrix ℚ = (14 : ℚ) • allOnesMatrix V ℚ := by
    simpa using allOnes_mul_adjMatrix ℚ hG.srg
  have hJJ : allOnesMatrix V ℚ * allOnesMatrix V ℚ = (99 : ℚ) • allOnesMatrix V ℚ := by
    rw [allOnes_mul_allOnes, hG.card_eq]; norm_num
  dsimp [Em4]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [add_mul, sub_mul, mul_add, mul_add, mul_add, mul_sub, mul_sub, mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
    hA2, hAJ, hJA, hJJ]
  ext u v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply]
  ring

lemma trace_E3 (hG : IsConway99 G) : (E3 G).trace = 54 := by
  dsimp [E3]
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, trace_adjMatrix,
    trace_allOnesMatrix, hG.card_eq]
  norm_num

lemma trace_Em4 (hG : IsConway99 G) : (Em4 G).trace = 44 := by
  dsimp [Em4]
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one, trace_adjMatrix, trace_allOnesMatrix, hG.card_eq]
  norm_num

/-- Permutation matrix `T_g` of an automorphism `g ∈ Aut(G)`: `(T_g)_{u, v} = 1` iff `u = g v`. -/
def permMatrix (g : G ≃g G) : Matrix V V ℚ :=
  Matrix.of (fun u v => if u = g v then 1 else 0)

/-- Number of fixed vertices `a_0(g)` of an automorphism `g`. -/
def a0 (g : G ≃g G) : ℕ :=
  (Finset.univ.filter (fun v : V => g v = v)).card

/-- Number of vertices mapped to an adjacent vertex `a_1(g)` of an automorphism `g`. -/
def a1 (g : G ≃g G) : ℕ :=
  (Finset.univ.filter (fun v : V => G.Adj v (g v))).card

lemma permMatrix_refl : permMatrix (Iso.refl (G := G)) = 1 := by
  ext u v
  simp [permMatrix, Matrix.one_apply]

lemma permMatrix_trans (g h : G ≃g G) :
    permMatrix (h.trans g) = permMatrix g * permMatrix h := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [permMatrix, Matrix.of_apply, RelIso.trans_apply]
  rw [Finset.sum_eq_single (h v)]
  · simp
  · intro w _ hw
    simp [hw]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

lemma permMatrix_comm_adjMatrix (g : G ≃g G) :
    permMatrix g * G.adjMatrix ℚ = G.adjMatrix ℚ * permMatrix g := by
  ext u v
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [permMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (g.symm u), Finset.sum_eq_single (g v)]
  · simp only [SimpleGraph.adjMatrix_apply, g.apply_symm_apply, ↓reduceIte, one_mul, mul_one]
    have hiff : G.Adj (g.symm u) v ↔ G.Adj u (g v) := by
      simpa using (g.map_rel_iff (a := g.symm u) (b := v)).symm
    simp [hiff]
  · intro w _ hw; simp [hw]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro w _ hw
    have hne : u ≠ g w := fun h => hw (by rw [h, g.symm_apply_apply])
    simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

lemma permMatrix_comm_allOnes (g : G ≃g G) :
    permMatrix g * allOnesMatrix V ℚ = allOnesMatrix V ℚ * permMatrix g := by
  ext u v
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [permMatrix, allOnesMatrix_apply, Matrix.of_apply, mul_one, one_mul]
  rw [Finset.sum_eq_single (g.symm u), Finset.sum_eq_single (g v)]
  · simp
  · intro w _ hw; simp [hw]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro w _ hw
    have hne : u ≠ g w := fun h => hw (by rw [h, g.symm_apply_apply])
    simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

lemma permMatrix_comm_E3 (g : G ≃g G) :
    permMatrix g * E3 G = E3 G * permMatrix g := by
  dsimp [E3]
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [mul_sub, sub_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, permMatrix_comm_adjMatrix, permMatrix_comm_allOnes]

lemma trace_permMatrix (g : G ≃g G) :
    (permMatrix g).trace = (a0 g : ℚ) := by
  simp only [Matrix.trace, Matrix.diag, permMatrix, Matrix.of_apply, a0]
  rw [Finset.sum_boole]
  congr 2
  ext v
  simp [eq_comm]

lemma trace_permMatrix_mul_adjMatrix (g : G ≃g G) :
    (permMatrix g * G.adjMatrix ℚ).trace = (a1 g : ℚ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, permMatrix, Matrix.of_apply, a1]
  have hterm : ∀ v : V,
      ∑ w : V, (if v = g w then (1 : ℚ) else 0) * G.adjMatrix ℚ w v =
        if G.Adj v (g v) then (1 : ℚ) else 0 := by
    intro v
    rw [Finset.sum_eq_single (g.symm v)]
    · simp only [g.apply_symm_apply, ↓reduceIte, one_mul, SimpleGraph.adjMatrix_apply]
      have hiff : G.Adj (g.symm v) v ↔ G.Adj v (g v) := by
        simpa using (g.map_rel_iff (a := g.symm v) (b := v)).symm
      simp [hiff]
    · intro w _ hw
      have hne : v ≠ g w := fun h => hw (by rw [h, g.symm_apply_apply])
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hterm]
  rw [Finset.sum_boole]

lemma trace_permMatrix_mul_allOnes (g : G ≃g G) :
    (permMatrix g * allOnesMatrix V ℚ).trace = (Fintype.card V : ℚ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, permMatrix, Matrix.of_apply,
    allOnesMatrix_apply, mul_one]
  have hterm : ∀ v : V, ∑ w : V, (if v = g w then (1 : ℚ) else 0) = (1 : ℚ) := by
    intro v
    rw [Finset.sum_eq_single (g.symm v)]
    · simp
    · intro w _ hw
      have hne : v ≠ g w := fun h => hw (by rw [h, g.symm_apply_apply])
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp [hterm]

/-- Character formula on the `3`-eigenspace of Conway-99:
`tr(T_g E3) = (4 a_0(g) + a_1(g) - 18) / 7`. -/
theorem trace_permMatrix_mul_E3 (hG : IsConway99 G) (g : G ≃g G) :
    (permMatrix g * E3 G).trace = (4 * (a0 g : ℚ) + (a1 g : ℚ) - 18) / 7 := by
  dsimp [E3]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    mul_sub, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    trace_permMatrix, trace_permMatrix_mul_adjMatrix, trace_permMatrix_mul_allOnes, hG.card_eq]
  ring

/-- Character formula on the `(-4)`-eigenspace of Conway-99:
`tr(T_g Em4) = (3 a_0(g) - a_1(g) + 11) / 7`. -/
theorem trace_permMatrix_mul_Em4 (hG : IsConway99 G) (g : G ≃g G) :
    (permMatrix g * Em4 G).trace = (3 * (a0 g : ℚ) - (a1 g : ℚ) + 11) / 7 := by
  dsimp [Em4]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    mul_add, mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul,
    trace_permMatrix, trace_permMatrix_mul_adjMatrix, trace_permMatrix_mul_allOnes, hG.card_eq]
  ring

/-- For an automorphism `g` with `∀ v, g (g v) = v`, `tr(T_g E3) ∈ ℤ`, hence
`7 ∣ (4 a_0(g) + a_1(g) - 18)`. -/
theorem dvd_seven_of_order_two (hG : IsConway99 G) (g : G ≃g G)
    (hg2 : ∀ v : V, g (g v) = v) :
    (7 : ℤ) ∣ 4 * (a0 g : ℤ) + (a1 g : ℤ) - 18 := by
  have hg_trans : g.trans g = Iso.refl := by
    ext v; exact hg2 v
  let S : (V → ℚ) →ₗ[ℚ] (V → ℚ) := (permMatrix g).mulVecLin
  let P : (V → ℚ) →ₗ[ℚ] (V → ℚ) := (E3 G).mulVecLin
  have hP : P.comp P = P := by rw [← Matrix.mulVecLin_mul, E3_mul_E3 hG]
  have hcomm : S.comp P = P.comp S := by
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, permMatrix_comm_E3]
  have hS2 : S.comp S = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, ← permMatrix_trans, hg_trans, permMatrix_refl,
      Matrix.mulVecLin_one]
  have hmaps : ∀ x ∈ LinearMap.range P, S x ∈ LinearMap.range P := by
    rintro x ⟨y, rfl⟩
    exact ⟨S y, (LinearMap.congr_fun hcomm y).symm⟩
  let T : LinearMap.range P →ₗ[ℚ] LinearMap.range P := S.restrict hmaps
  have hT2 : T.comp T = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨x, hx⟩
    apply Subtype.ext
    exact LinearMap.congr_fun hS2 x
  obtain ⟨z, hz⟩ := trace_int_of_order_two T hT2
  have htr_int : (permMatrix g * E3 G).trace = (z : ℚ) := by
    rw [← trace_mulVecLin, Matrix.mulVecLin_mul]
    change LinearMap.trace ℚ (V → ℚ) (S.comp P) = _
    rw [trace_mul_idempotent_eq_restrict S P hP hcomm hmaps]
    exact hz
  rw [trace_permMatrix_mul_E3 hG g] at htr_int
  refine ⟨z, ?_⟩
  have hq : (4 * (a0 g : ℚ) + (a1 g : ℚ) - 18) = 7 * (z : ℚ) := by linarith
  exact_mod_cast hq

/-- For an automorphism `g` with `∀ v, g (g (g v)) = v`, `tr(T_g E3) ∈ ℤ`, hence
`7 ∣ (4 a_0(g) + a_1(g) - 18)`. -/
theorem dvd_seven_of_order_three (hG : IsConway99 G) (g : G ≃g G)
    (hg3 : ∀ v : V, g (g (g v)) = v) :
    (7 : ℤ) ∣ 4 * (a0 g : ℤ) + (a1 g : ℤ) - 18 := by
  have hg_trans : g.trans (g.trans g) = Iso.refl := by
    ext v; exact hg3 v
  let S : (V → ℚ) →ₗ[ℚ] (V → ℚ) := (permMatrix g).mulVecLin
  let P : (V → ℚ) →ₗ[ℚ] (V → ℚ) := (E3 G).mulVecLin
  have hP : P.comp P = P := by rw [← Matrix.mulVecLin_mul, E3_mul_E3 hG]
  have hcomm : S.comp P = P.comp S := by
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, permMatrix_comm_E3]
  have hS3 : (S.comp S).comp S = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, ← permMatrix_trans, ← permMatrix_trans,
      hg_trans, permMatrix_refl, Matrix.mulVecLin_one]
  have hmaps : ∀ x ∈ LinearMap.range P, S x ∈ LinearMap.range P := by
    rintro x ⟨y, rfl⟩
    exact ⟨S y, (LinearMap.congr_fun hcomm y).symm⟩
  let T : LinearMap.range P →ₗ[ℚ] LinearMap.range P := S.restrict hmaps
  have hT3 : (T.comp T).comp T = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨x, hx⟩
    apply Subtype.ext
    exact LinearMap.congr_fun hS3 x
  obtain ⟨z, hz⟩ := trace_int_of_order_three T hT3
  have htr_int : (permMatrix g * E3 G).trace = (z : ℚ) := by
    rw [← trace_mulVecLin, Matrix.mulVecLin_mul]
    change LinearMap.trace ℚ (V → ℚ) (S.comp P) = _
    rw [trace_mul_idempotent_eq_restrict S P hP hcomm hmaps]
    exact hz
  rw [trace_permMatrix_mul_E3 hG g] at htr_int
  refine ⟨z, ?_⟩
  have hq : (4 * (a0 g : ℚ) + (a1 g : ℚ) - 18) = 7 * (z : ℚ) := by linarith
  exact_mod_cast hq

end SpectralProjections

end Graphs.Conway99
