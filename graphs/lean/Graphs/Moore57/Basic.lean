import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Order.Group.End
import Graphs.Common.TraceRank

/-!
# Moore Graphs, Hoffman–Singleton Degree Restriction, and Moore-57 Spectral Projectors

This module defines girth-5 Moore graphs `IsMooreGraph G d` (`srg(d^2 + 1, d, 0, 1)`) and
specializes to `IsMoore57 G := IsMooreGraph G 57`.

## Main results

* `Graphs.Moore57.IsMooreGraph.card_eq`: any Moore graph of degree `d` has `d ^ 2 + 1` vertices.
* `Graphs.Moore57.moore_adjMatrix_sq`: quadratic adjacency identity `A^2 + A = (d - 1)I + J`
  over any commutative ring `R`.
* `Graphs.Moore57.moore_degree_mem`: **Hoffman–Singleton Theorem** — for any `d ≥ 2`, if a
  Moore graph of degree `d` exists, then `d ∈ {2, 3, 7, 57}` (direct rational proof).
* `Graphs.Moore57.projNeg8Away`, `Graphs.Moore57.projPos7Away`: spectral idempotents
  `E_{-8} = (1/975)(455 I - 65 A + J)` over `Localization.Away 975` and
  `E_7 = (1/750)(400 I + 50 A - J)` over `Localization.Away 750`.
* `Graphs.Moore57.trace_perm_mul_projNeg8Rat`, `Graphs.Moore57.trace_perm_mul_projPos7Rat`:
  exact trace formulas `(7 a₀ - a₁ + 50) / 15` and `(8 a₀ + a₁ - 65) / 15`.
-/

namespace Graphs.Moore57

open scoped Matrix BigOperators
open Graphs.Common

/-- A girth-5 Moore graph of degree `d` (`srg(d^2 + 1, d, 0, 1)`): nonempty, `d`-regular,
triangle-free, and every pair of distinct non-adjacent vertices has a unique common neighbor. -/
structure IsMooreGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop where
  nonempty : Nonempty V
  regular : G.IsRegularOfDegree d
  triangle_free : ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w
  unique_common_neighbor :
    ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃! w : V, G.Adj u w ∧ G.Adj v w

/-- A Moore graph of degree 57 (`srg(3250, 57, 0, 1)`). -/
abbrev IsMoore57 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsMooreGraph G 57

section MooreCombinatorics

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- In a Moore graph, any two distinct vertices have at most one common neighbor (no triangles, no 4-cycles). -/
lemma IsMooreGraph.common_neighbor_unique (hG : IsMooreGraph G d)
    {u v w₁ w₂ : V} (huv : u ≠ v)
    (h1u : G.Adj u w₁) (h1v : G.Adj v w₁)
    (h2u : G.Adj u w₂) (h2v : G.Adj v w₂) : w₁ = w₂ := by
  by_cases hadj : G.Adj u v
  · exact (hG.triangle_free u v w₁ hadj h1v h1u).elim
  · obtain ⟨w, _, huniq⟩ := hG.unique_common_neighbor u v huv hadj
    exact (huniq w₁ ⟨h1u, h1v⟩).trans (huniq w₂ ⟨h2u, h2v⟩).symm

/-- Every Moore graph of degree `d` has exactly `d ^ 2 + 1` vertices. -/
theorem IsMooreGraph.card_eq (hG : IsMooreGraph G d) : Fintype.card V = d ^ 2 + 1 := by
  obtain ⟨v₀⟩ := hG.nonempty
  let N : Finset V := G.neighborFinset v₀
  let D2 : Finset V := Finset.univ.filter (fun w : V => w ≠ v₀ ∧ ¬ G.Adj v₀ w)
  have hN_card : N.card = d := hG.regular v₀
  have hdisj1 : Disjoint ({v₀} : Finset V) N := by
    rw [Finset.disjoint_singleton_left]
    simp [N, SimpleGraph.mem_neighborFinset]
  have hdisj2 : Disjoint (insert v₀ N) D2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_filter] at hw2
    rcases Finset.mem_insert.mp hw1 with rfl | hwN
    · exact hw2.2.1 rfl
    · exact hw2.2.2 ((SimpleGraph.mem_neighborFinset G v₀ w).mp hwN)
  have hunion : insert v₀ N ∪ D2 = Finset.univ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true, N, D2, SimpleGraph.mem_neighborFinset]
    by_cases h1 : w = v₀
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : G.Adj v₀ w
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h1, h2⟩
  have hcard_split : Fintype.card V = 1 + d + D2.card := by
    have h1 : (insert v₀ N ∪ D2).card = Fintype.card V := by rw [hunion, Finset.card_univ]
    rw [Finset.card_union_of_disjoint hdisj2,
        Finset.card_insert_of_notMem (by simp [N, SimpleGraph.mem_neighborFinset]), hN_card] at h1
    omega
  -- Map each `w ∈ D2` to its unique common neighbor with `v₀`, which lies in `N`.
  have hcn : ∀ w ∈ D2, ∃ u ∈ N, G.Adj u w := by
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨u, ⟨hu1, hu2⟩, _⟩ := hG.unique_common_neighbor v₀ w hw.2.1.symm hw.2.2
    exact ⟨u, (SimpleGraph.mem_neighborFinset G v₀ u).mpr hu1, hu2.symm⟩
  let g : V → V := fun w => if hw : w ∈ D2 then Classical.choose (hcn w hw) else v₀
  have hg_maps : ∀ w ∈ D2, g w ∈ N := fun w hw => by
    simp only [g, hw, ↓reduceDIte]
    exact (Classical.choose_spec (hcn w hw)).1
  have hg_adj : ∀ w ∈ D2, G.Adj (g w) w := fun w hw => by
    simp only [g, hw, ↓reduceDIte]
    exact (Classical.choose_spec (hcn w hw)).2
  have hD2_card : D2.card = ∑ u ∈ N, (D2.filter (fun w => g w = u)).card :=
    Finset.card_eq_sum_card_fiberwise hg_maps
  have hfiber : ∀ u ∈ N, D2.filter (fun w => g w = u) = (G.neighborFinset u).erase v₀ := by
    intro u hu
    have huv₀ : G.Adj v₀ u := (SimpleGraph.mem_neighborFinset G v₀ u).mp hu
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hwD2, rfl⟩
      have hw_ne : w ≠ v₀ := (Finset.mem_filter.mp hwD2).2.1
      exact ⟨hw_ne, hg_adj w hwD2⟩
    · rintro ⟨hw_ne, huw⟩
      have hnotadj : ¬ G.Adj v₀ w := hG.triangle_free v₀ u w huv₀ huw
      have hwD2 : w ∈ D2 := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_ne, hnotadj⟩
      refine ⟨hwD2, ?_⟩
      have hgu_v₀ : G.Adj v₀ (g w) := (SimpleGraph.mem_neighborFinset G v₀ (g w)).mp (hg_maps w hwD2)
      have hgu_w : G.Adj w (g w) := (hg_adj w hwD2).symm
      exact hG.common_neighbor_unique hw_ne.symm hgu_v₀ hgu_w huv₀ huw.symm
  have hfiber_card : ∀ u ∈ N, (D2.filter (fun w => g w = u)).card = d - 1 := by
    intro u hu
    rw [hfiber u hu]
    have hv₀_mem : v₀ ∈ G.neighborFinset u :=
      (SimpleGraph.mem_neighborFinset G u v₀).mpr ((SimpleGraph.mem_neighborFinset G v₀ u).mp hu).symm
    rw [Finset.card_erase_of_mem hv₀_mem, G.card_neighborFinset_eq_degree, hG.regular u]
  rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, hN_card, smul_eq_mul] at hD2_card
  rw [hcard_split, hD2_card]
  cases d with
  | zero => simp
  | succ k => simp only [add_tsub_cancel_right]; ring

lemma IsMoore57.card_eq (hG : IsMoore57 G) : Fintype.card V = 3250 := by
  have := IsMooreGraph.card_eq hG
  omega

end MooreCombinatorics

section MatrixAlgebra

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The all-ones matrix `J` on `V` over a ring `R`. -/
def allOnes (V : Type*) (R : Type*) [One R] : Matrix V V R :=
  Matrix.of fun _ _ => 1

omit [Fintype V] [DecidableEq V] in
@[simp]
lemma allOnes_apply (R : Type*) [One R] (i j : V) : allOnes V R i j = 1 := rfl

omit [Fintype V] [DecidableEq V] in
lemma allOnes_map {R S : Type*} [One R] [One S] [Zero R] [Zero S]
    [Mul R] [Mul S] [Add R] [Add S] {F : Type*} [FunLike F R S] [OneHomClass F R S] (f : F) :
    (allOnes V R).map f = allOnes V S := by
  ext i j
  simp [allOnes]

omit [DecidableEq V] in
lemma allOnes_mul_allOnes (R : Type*) [CommRing R] :
    allOnes V R * allOnes V R = (Fintype.card V : R) • allOnes V R := by
  ext i j
  simp [Matrix.mul_apply, allOnes]

omit [Fintype V] [DecidableEq V] in
lemma adjMatrix_map {G : SimpleGraph V} [DecidableRel G.Adj]
    {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    (G.adjMatrix R).map f = G.adjMatrix S := by
  ext i j
  by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]

omit [DecidableEq V] in
lemma adjMatrix_mul_allOnes {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (R : Type*) [CommRing R] :
    G.adjMatrix R * allOnes V R = (d : R) • allOnes V R := by
  ext i j
  simp only [Matrix.mul_apply, allOnes_apply, mul_one, Matrix.smul_apply, smul_eq_mul,
    SimpleGraph.adjMatrix_apply]
  have hfilt : Finset.univ.filter (fun k : V => G.Adj i k) = G.neighborFinset i := by
    ext k; simp [SimpleGraph.mem_neighborFinset]
  have h1 : (∑ k : V, if G.Adj i k then (1 : R) else 0) = ((G.neighborFinset i).card : R) := by
    rw [← hfilt, Finset.card_filter]
    push_cast
    rfl
  rw [h1, G.card_neighborFinset_eq_degree, hreg i]

omit [DecidableEq V] in
lemma allOnes_mul_adjMatrix {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (R : Type*) [CommRing R] :
    allOnes V R * G.adjMatrix R = (d : R) • allOnes V R := by
  ext i j
  simp only [Matrix.mul_apply, allOnes_apply, one_mul, Matrix.smul_apply, smul_eq_mul,
    SimpleGraph.adjMatrix_apply]
  have hfilt : Finset.univ.filter (fun k : V => G.Adj j k) = G.neighborFinset j := by
    ext k; simp [SimpleGraph.mem_neighborFinset]
  have h1 : (∑ k : V, if G.Adj k j then (1 : R) else 0) = ((G.neighborFinset j).card : R) := by
    rw [← hfilt, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : G.Adj j k
    · simp [h, h.symm]
    · have h' : ¬ G.Adj k j := fun hk => h hk.symm
      simp [h, h']
  rw [h1, G.card_neighborFinset_eq_degree, hreg j, mul_one]

/-- Quadratic adjacency identity for any Moore graph of degree `d` over any commutative ring `R`:
`A^2 + A = (d - 1) • I + J`. -/
theorem moore_adjMatrix_sq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : IsMooreGraph G d) (R : Type*) [CommRing R] :
    G.adjMatrix R * G.adjMatrix R + G.adjMatrix R =
      ((d : R) - 1) • (1 : Matrix V V R) + allOnes V R := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
    allOnes_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply]
  have hsq :
      (∑ k : V, (if G.Adj i k then (1 : R) else 0) * (if G.Adj k j then (1 : R) else 0)) =
        ((Finset.univ.filter (fun k : V => G.Adj i k ∧ G.Adj j k)).card : R) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : G.Adj i k <;> by_cases h2 : G.Adj j k
    · simp [h1, h2, h2.symm]
    · have h2' : ¬ G.Adj k j := fun hk => h2 hk.symm
      simp [h1, h2, h2']
    · simp [h1, h2]
    · simp [h1, h2]
  rw [hsq]
  by_cases hij : i = j
  · subst hij
    have hfilt : Finset.univ.filter (fun k : V => G.Adj i k ∧ G.Adj i k) = G.neighborFinset i := by
      ext k; simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, G.card_neighborFinset_eq_degree, hG.regular i]
    simp
  · by_cases hadj : G.Adj i j
    · have hfilt : Finset.univ.filter (fun k : V => G.Adj i k ∧ G.Adj j k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _ ⟨h1, h2⟩
        exact hG.triangle_free i j k hadj h2 h1
      rw [hfilt, Finset.card_empty]
      simp [hij, hadj]
    · obtain ⟨w, ⟨hw1, hw2⟩, huniq⟩ := hG.unique_common_neighbor i j hij hadj
      have hfilt : Finset.univ.filter (fun k : V => G.Adj i k ∧ G.Adj j k) = {w} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hk => huniq k hk, fun hk => hk ▸ ⟨hw1, hw2⟩⟩
      rw [hfilt, Finset.card_singleton]
      simp [hij, hadj]

omit [DecidableEq V] in
lemma trace_adjMatrix {G : SimpleGraph V} [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    Matrix.trace (G.adjMatrix R) = 0 := by
  simp [Matrix.trace, SimpleGraph.adjMatrix_apply]

end MatrixAlgebra

section HoffmanSingleton

/-- If a linear endomorphism `T` on a finite-dimensional `ℚ`-space `W` satisfies
`(T - lam1 • 1) * (T - lam2 • 1) = 0` with `lam1 ≠ lam2`, then `W` splits into the two
eigenspaces of dimensions `m₁, m₂` with `m₁ + m₂ = finrank ℚ W` and
`lam1 * m₁ + lam2 * m₂ = trace T`. -/
private lemma trace_eq_of_quad_split {W : Type*} [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W] (T : W →ₗ[ℚ] W) (lam1 lam2 : ℚ) (hdiff : lam1 - lam2 ≠ 0)
    (hfac : (T - lam1 • (1 : W →ₗ[ℚ] W)) * (T - lam2 • (1 : W →ₗ[ℚ] W)) = 0) :
    ∃ m₁ m₂ : ℕ, m₁ + m₂ = Module.finrank ℚ W ∧
      lam1 * (m₁ : ℚ) + lam2 * (m₂ : ℚ) = LinearMap.trace ℚ W T := by
  let s : ℚ := lam1 - lam2
  have hs_ne : s ≠ 0 := hdiff
  let E₁ : Submodule ℚ W := LinearMap.ker (T - lam1 • 1)
  let E₂ : Submodule ℚ W := LinearMap.ker (T - lam2 • 1)
  have hcompE : IsCompl E₁ E₂ := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro w ⟨hw1, hw2⟩
      rw [Submodule.mem_bot]
      have h1 : T w = lam1 • w := by
        have := LinearMap.mem_ker.mp hw1
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at this
        exact sub_eq_zero.mp this
      have h2 : T w = lam2 • w := by
        have := LinearMap.mem_ker.mp hw2
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at this
        exact sub_eq_zero.mp this
      have h3 : (lam1 - lam2) • w = 0 := by rw [sub_smul, ← h1, ← h2, sub_self]
      exact (smul_eq_zero.mp h3).resolve_left hs_ne
    · rw [codisjoint_iff, eq_top_iff]
      intro w _
      let w₁ : W := s⁻¹ • (T w - lam2 • w)
      let w₂ : W := (-s⁻¹) • (T w - lam1 • w)
      have hw1 : w₁ ∈ E₁ := by
        rw [LinearMap.mem_ker]
        simp only [w₁, map_smul]
        have h0 := LinearMap.congr_fun hfac w
        simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
          one_apply_eq_self, LinearMap.zero_apply] at h0 ⊢
        rw [h0, smul_zero]
      have hw2 : w₂ ∈ E₂ := by
        rw [LinearMap.mem_ker]
        simp only [w₂, map_smul]
        have hcomm : (T - lam2 • (1 : W →ₗ[ℚ] W)) * (T - lam1 • (1 : W →ₗ[ℚ] W)) =
            (T - lam1 • (1 : W →ₗ[ℚ] W)) * (T - lam2 • (1 : W →ₗ[ℚ] W)) := by
          apply LinearMap.ext; intro u
          simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
            one_apply_eq_self, map_sub, map_smul, smul_sub, smul_smul, mul_comm]
          abel
        have h0 := LinearMap.congr_fun (hcomm.trans hfac) w
        simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
          one_apply_eq_self, LinearMap.zero_apply] at h0 ⊢
        rw [h0, smul_zero]
      have hsum : w = w₁ + w₂ := by
        have hcalc : w₁ + w₂ = (s⁻¹ * (lam1 - lam2)) • w := by
          dsimp only [w₁, w₂]
          rw [smul_sub, neg_smul, smul_sub, smul_smul, smul_smul, mul_sub, sub_smul]
          abel
        rw [hcalc]
        change w = (s⁻¹ * s) • w
        rw [inv_mul_cancel₀ hs_ne, one_smul]
      rw [hsum]
      exact Submodule.add_mem_sup hw1 hw2
  have hT_E1 : ∀ w ∈ E₁, T w ∈ E₁ := fun w hw => by
    have h1 : T w = lam1 • w := sub_eq_zero.mp (by simpa using LinearMap.mem_ker.mp hw)
    rw [h1]; exact Submodule.smul_mem _ _ hw
  have hT_E2 : ∀ w ∈ E₂, T w ∈ E₂ := fun w hw => by
    have h2 : T w = lam2 • w := sub_eq_zero.mp (by simpa using LinearMap.mem_ker.mp hw)
    rw [h2]; exact Submodule.smul_mem _ _ hw
  let T1 : E₁ →ₗ[ℚ] E₁ := T.restrict hT_E1
  let T2 : E₂ →ₗ[ℚ] E₂ := T.restrict hT_E2
  have hT1_eq : T1 = lam1 • LinearMap.id := by
    apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext
    dsimp only [T1, LinearMap.restrict_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.coe_smul_of_tower]
    exact sub_eq_zero.mp (by simpa using LinearMap.mem_ker.mp hw)
  have hT2_eq : T2 = lam2 • LinearMap.id := by
    apply LinearMap.ext; rintro ⟨w, hw⟩; apply Subtype.ext
    dsimp only [T2, LinearMap.restrict_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.coe_smul_of_tower]
    exact sub_eq_zero.mp (by simpa using LinearMap.mem_ker.mp hw)
  refine ⟨Module.finrank ℚ E₁, Module.finrank ℚ E₂,
    Submodule.finrank_add_eq_of_isCompl hcompE, ?_⟩
  let eE : (E₁ × E₂) ≃ₗ[ℚ] W := Submodule.prodEquivOfIsCompl E₁ E₂ hcompE
  have hconj : (eE.symm.toLinearMap ∘ₗ T) ∘ₗ eE.toLinearMap = LinearMap.prodMap T1 T2 := by
    apply LinearMap.ext
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    apply eE.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.prodMap_apply]
    exact map_add T x y
  have htr_eq : LinearMap.trace ℚ W T =
      LinearMap.trace ℚ (E₁ × E₂) (LinearMap.prodMap T1 T2) := by
    rw [← hconj]
    simpa [LinearEquiv.conj_apply] using (LinearMap.trace_conj' T eE.symm).symm
  have htr_prod :
      LinearMap.trace ℚ (E₁ × E₂) (LinearMap.prodMap T1 T2) =
        LinearMap.trace ℚ E₁ T1 + LinearMap.trace ℚ E₂ T2 := by
    let b1 := Module.finBasis ℚ E₁
    let b2 := Module.finBasis ℚ E₂
    let b := b1.prod b2
    rw [LinearMap.trace_eq_matrix_trace ℚ b, LinearMap.trace_eq_matrix_trace ℚ b1,
      LinearMap.trace_eq_matrix_trace ℚ b2]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [b, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [b, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
  rw [htr_eq, htr_prod, hT1_eq, hT2_eq, map_smul, map_smul, LinearMap.trace_id,
    LinearMap.trace_id]
  simp [smul_eq_mul]

/-- If `P = X^2 + X - C c` is irreducible over `ℚ` and `T : W →ₗ[ℚ] W` satisfies
`T^2 + T - c • 1 = 0`, then `finrank ℚ W = 2 * m` and `trace T = -m`. -/
private lemma trace_eq_of_quad_irred {W : Type*} [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W] (T : W →ₗ[ℚ] W) (c : ℚ)
    (hP_irred : Irreducible (Polynomial.X ^ 2 + Polynomial.X - Polynomial.C c : Polynomial ℚ))
    (hquad : T ^ 2 + T - c • (1 : W →ₗ[ℚ] W) = 0) :
    ∃ m : ℕ, Module.finrank ℚ W = 2 * m ∧ LinearMap.trace ℚ W T = -(m : ℚ) := by
  let P : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.X - Polynomial.C c
  have hP_deg : P.natDegree = 2 := by
    have h1 : (Polynomial.X ^ 2 : Polynomial ℚ).natDegree = 2 := Polynomial.natDegree_X_pow 2
    have h2 : (Polynomial.X - Polynomial.C c : Polynomial ℚ).natDegree < 2 := by
      have hx : (Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by simp
      have hc : (Polynomial.C c : Polynomial ℚ).natDegree ≤ 1 := by simp [Polynomial.natDegree_C]
      exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (by omega)
    have hP_eq : P = Polynomial.X ^ 2 + (Polynomial.X - Polynomial.C c) := by
      simp [P, add_sub_assoc]
    rw [hP_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have : Fact (Irreducible P) := ⟨hP_irred⟩
  have hP_eval : Polynomial.aeval T P = 0 := by
    simp only [P, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one]
    exact hquad
  let act : (Polynomial ℚ ⧸ Ideal.span ({P} : Set (Polynomial ℚ))) →+* Module.End ℚ W :=
    Ideal.Quotient.lift (Ideal.span ({P} : Set (Polynomial ℚ))) (Polynomial.aeval T).toRingHom
      (fun f hf => by
        rw [Ideal.mem_span_singleton] at hf
        rcases hf with ⟨q, rfl⟩
        simp [hP_eval])
  let _ : Module (AdjoinRoot P) W := Module.compHom W act
  have hsmul_rat : ∀ (q : ℚ) (w : W), (algebraMap ℚ (AdjoinRoot P) q) • w = q • w := by
    intro q w
    change act (Ideal.Quotient.mk (Ideal.span ({P} : Set (Polynomial ℚ))) (Polynomial.C q)) w = q • w
    simp [act, Ideal.Quotient.lift_mk]
  let _ : IsScalarTower ℚ (AdjoinRoot P) W := IsScalarTower.of_algebraMap_smul hsmul_rat
  have hroot_smul : ∀ w : W, (AdjoinRoot.root P) • w = T w := by
    intro w
    change act (Ideal.Quotient.mk (Ideal.span ({P} : Set (Polynomial ℚ))) Polynomial.X) w = T w
    simp [act, Ideal.Quotient.lift_mk]
  let pb : PowerBasis ℚ (AdjoinRoot P) := AdjoinRoot.powerBasis hP_irred.ne_zero
  have hpb_dim : pb.dim = 2 := by simp [pb, AdjoinRoot.powerBasis_dim, hP_deg]
  have hfinK : Module.finrank ℚ (AdjoinRoot P) = 2 := by rw [pb.finrank, hpb_dim]
  have : FiniteDimensional (AdjoinRoot P) W := FiniteDimensional.right ℚ (AdjoinRoot P) W
  let m := Module.finrank (AdjoinRoot P) W
  refine ⟨m, ?_, ?_⟩
  · have hmul := Module.finrank_mul_finrank ℚ (AdjoinRoot P) W
    rw [hfinK] at hmul
    exact hmul.symm
  · let bW : Module.Basis (Fin m) (AdjoinRoot P) W := Module.finBasis (AdjoinRoot P) W
    let bProd : Module.Basis (Fin pb.dim × Fin m) ℚ W := pb.basis.smulTower bW
    rw [LinearMap.trace_eq_matrix_trace ℚ bProd T, Matrix.trace]
    have hroot_sq : (AdjoinRoot.root P) ^ 2 =
        algebraMap ℚ (AdjoinRoot P) c - AdjoinRoot.root P := by
      have h0 : Polynomial.aeval (AdjoinRoot.root P) P = 0 := AdjoinRoot.eval₂_root P
      simp only [P, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h0
      exact eq_sub_of_add_eq (sub_eq_zero.mp h0)
    let j0 : Fin pb.dim := ⟨0, by omega⟩
    let j1 : Fin pb.dim := ⟨1, by omega⟩
    have hpb0 : pb.basis j0 = 1 := by simp [pb, AdjoinRoot.powerBasis_gen, j0]
    have hpb1 : pb.basis j1 = AdjoinRoot.root P := by simp [pb, AdjoinRoot.powerBasis_gen, j1]
    have hdiag0 : ∀ i : Fin m, LinearMap.toMatrix bProd bProd T (j0, i) (j0, i) = 0 := by
      intro i
      rw [LinearMap.toMatrix_apply]
      have h1 : bProd (j0, i) = pb.basis j0 • bW i := by simp [bProd, Module.Basis.smulTower_apply]
      rw [h1, ← hroot_smul, ← mul_smul, hpb0, mul_one, ← hpb1]
      have h2 : pb.basis j1 • bW i = bProd (j1, i) := by simp [bProd, Module.Basis.smulTower_apply]
      rw [h2, bProd.repr_self, Finsupp.single_apply]
      have hne : (j0, i) ≠ (j1, i) := by
        intro h; have := congrArg (fun x => x.1.val) h; simp [j0, j1] at this
      simp [hne]
    have hdiag1 : ∀ i : Fin m, LinearMap.toMatrix bProd bProd T (j1, i) (j1, i) = -1 := by
      intro i
      rw [LinearMap.toMatrix_apply]
      have h1 : bProd (j1, i) = pb.basis j1 • bW i := by simp [bProd, Module.Basis.smulTower_apply]
      rw [h1, ← hroot_smul, ← mul_smul, hpb1, ← pow_two, hroot_sq, sub_smul,
        hsmul_rat, ← hpb1]
      have h2 : pb.basis j1 • bW i = bProd (j1, i) := by simp [bProd, Module.Basis.smulTower_apply]
      have h0' : bW i = bProd (j0, i) := by
        have : bProd (j0, i) = pb.basis j0 • bW i := by simp [bProd, Module.Basis.smulTower_apply]
        rw [this, hpb0, one_smul]
      rw [h2, h0', map_sub, map_smul, sub_apply, smul_apply,
        bProd.repr_self, bProd.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      have hne : (j1, i) ≠ (j0, i) := by
        intro h; have := congrArg (fun x => x.1.val) h; simp [j0, j1] at this
      simp [hne]
    simp only [Matrix.diag_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin m,
        (∑ j : Fin pb.dim, LinearMap.toMatrix bProd bProd T (j, i) (j, i)) = -1 := by
      intro i
      have huniv : (Finset.univ : Finset (Fin pb.dim)) = {j0, j1} := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hj := j.isLt
        have : j.val = 0 ∨ j.val = 1 := by omega
        rcases this with h0 | h1
        · left; ext; exact h0
        · right; ext; exact h1
      have hne : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
      rw [huniv, Finset.sum_pair hne, hdiag0 i, hdiag1 i, zero_add]
    simp [hinner]

/-- **Hoffman–Singleton Theorem**: every girth-5 Moore graph of degree `d ≥ 2` has
`d ∈ {2, 3, 7, 57}`. Direct rational proof via eigenvalues and quadratic extensions. -/
theorem moore_degree_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hG : IsMooreGraph G d) (hd : 2 ≤ d) :
    d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 := by
  let A : Matrix V V ℚ := G.adjMatrix ℚ
  have hcard : Fintype.card V = d ^ 2 + 1 := hG.card_eq
  have hcard_pos : 0 < Fintype.card V := by omega
  have hcard_ne : (Fintype.card V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  -- Decompose `V → ℚ` into `L = span {1}` and `W = ker (∑)`.
  let ones : V → ℚ := fun _ => 1
  let sumLin : (V → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x => ∑ v : V, x v
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum] }
  let L : Submodule ℚ (V → ℚ) := Submodule.span ℚ {ones}
  let W : Submodule ℚ (V → ℚ) := LinearMap.ker sumLin
  have hcomp : IsCompl L W := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro x ⟨hxL, hxW⟩
      rw [Submodule.mem_bot]
      rcases Submodule.mem_span_singleton.mp hxL with ⟨c, rfl⟩
      have hsum0 : ∑ v : V, (c • ones) v = 0 := LinearMap.mem_ker.mp hxW
      simp only [Pi.smul_apply, ones, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at hsum0
      have hc0 : c = 0 := (mul_eq_zero.mp hsum0).resolve_left hcard_ne
      simp [hc0]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      let c : ℚ := (∑ v : V, x v) / (Fintype.card V : ℚ)
      have h1 : c • ones ∈ L := Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have h2 : x - c • ones ∈ W := by
        rw [LinearMap.mem_ker]
        change ∑ v : V, (x v - c * 1) = 0
        rw [Finset.sum_sub_distrib]
        simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
        field_simp [hcard_ne]
        ring
      have hsum : x = c • ones + (x - c • ones) := by abel
      rw [hsum]
      exact Submodule.add_mem_sup h1 h2
  have hA_ones : A *ᵥ ones = (d : ℚ) • ones := by
    funext i
    change (∑ j : V, G.adjMatrix ℚ i j * 1) = (d : ℚ) * 1
    have hmul := congrArg (fun M : Matrix V V ℚ => M i i) (adjMatrix_mul_allOnes hG.regular ℚ)
    simpa [Matrix.mul_apply, allOnes] using hmul
  have hA_L : ∀ x ∈ L, A.mulVecLin x ∈ L := by
    intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    change A *ᵥ (c • ones) ∈ L
    rw [Matrix.mulVec_smul, hA_ones, smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hA_W : ∀ x ∈ W, A.mulVecLin x ∈ W := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    change ∑ i : V, (A *ᵥ x) i = 0
    have hsum : (∑ i : V, (A *ᵥ x) i) = (d : ℚ) * ∑ j : V, x j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
      have hcol := congrArg (fun M : Matrix V V ℚ => M j j) (allOnes_mul_adjMatrix hG.regular ℚ)
      simp only [Matrix.mul_apply, allOnes_apply, one_mul, Matrix.smul_apply, smul_eq_mul,
        mul_one] at hcol
      rw [hcol]
    rw [hsum, show ∑ j : V, x j = 0 from hx, mul_zero]
  let T_L : L →ₗ[ℚ] L := A.mulVecLin.restrict hA_L
  let T_W : W →ₗ[ℚ] W := A.mulVecLin.restrict hA_W
  have hT_L_eq : T_L = (d : ℚ) • LinearMap.id := by
    ext ⟨x, hx⟩ v
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    change (A *ᵥ (c • ones)) v = ((d : ℚ) • (c • ones)) v
    rw [Matrix.mulVec_smul, hA_ones, smul_comm]
  have hdimL : Module.finrank ℚ L = 1 := by
    have hne : ones ≠ 0 := by
      intro h0
      obtain ⟨v₀⟩ := hG.nonempty
      have := congrFun h0 v₀
      simp [ones] at this
    exact finrank_span_singleton hne
  have hdimW : Module.finrank ℚ W = d ^ 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
    rw [hdimL, Module.finrank_fintype_fun_eq_card, hcard] at hsum
    omega
  -- Trace on `W` is `-d`.
  have htrW : LinearMap.trace ℚ W T_W = -(d : ℚ) := by
    let e : (L × W) ≃ₗ[ℚ] (V → ℚ) := Submodule.prodEquivOfIsCompl L W hcomp
    have hconj : (e.symm.toLinearMap ∘ₗ A.mulVecLin) ∘ₗ e.toLinearMap =
        LinearMap.prodMap T_L T_W := by
      apply LinearMap.ext
      rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      apply e.injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        LinearMap.prodMap_apply]
      exact map_add A.mulVecLin x y
    have htr0 : LinearMap.trace ℚ (V → ℚ) A.mulVecLin = 0 := by
      rw [Matrix.trace_mulVecLin_eq]
      exact trace_adjMatrix ℚ
    have htr_eq : LinearMap.trace ℚ (V → ℚ) A.mulVecLin =
        LinearMap.trace ℚ (L × W) (LinearMap.prodMap T_L T_W) := by
      rw [← hconj]
      simpa [LinearEquiv.conj_apply] using (LinearMap.trace_conj' A.mulVecLin e.symm).symm
    have htr_prod :
        LinearMap.trace ℚ (L × W) (LinearMap.prodMap T_L T_W) =
          LinearMap.trace ℚ L T_L + LinearMap.trace ℚ W T_W := by
      let b1 := Module.finBasis ℚ L
      let b2 := Module.finBasis ℚ W
      let b := b1.prod b2
      rw [LinearMap.trace_eq_matrix_trace ℚ b, LinearMap.trace_eq_matrix_trace ℚ b1,
        LinearMap.trace_eq_matrix_trace ℚ b2]
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [b, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [b, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
    rw [htr_eq, htr_prod, hT_L_eq, map_smul, LinearMap.trace_id, hdimL] at htr0
    simp only [Nat.cast_one, smul_eq_mul, mul_one] at htr0
    linarith
  -- Quadratic relation on `W`: `T_W ^ 2 + T_W - (d - 1) • 1 = 0`.
  have hquad : T_W ^ 2 + T_W - ((d : ℚ) - 1) • (1 : W →ₗ[ℚ] W) = 0 := by
    ext ⟨x, hx⟩ i
    have hJ : allOnes V ℚ *ᵥ x = 0 := by
      funext u
      simp only [Matrix.mulVec, dotProduct, allOnes_apply, one_mul, Pi.zero_apply]
      exact LinearMap.mem_ker.mp hx
    have hsq := congrArg (fun M : Matrix V V ℚ => (M *ᵥ x) i) (moore_adjMatrix_sq hG ℚ)
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hJ, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, add_zero, smul_eq_mul] at hsq
    change (A *ᵥ (A *ᵥ x)) i + (A *ᵥ x) i - ((d : ℚ) - 1) * x i = 0
    rw [Matrix.mulVec_mulVec]
    linarith
  -- Split according to whether `4 * d - 3` is a perfect square in `ℕ`.
  by_cases hsq_nat : ∃ s : ℕ, 4 * d - 3 = s ^ 2
  · rcases hsq_nat with ⟨s, hs⟩
    have hs_ge2 : 2 ≤ s := by
      by_contra hlt
      have h1 : s ≤ 1 := by omega
      have h2 : s ^ 2 ≤ 1 := by nlinarith
      omega
    have hs_ne : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let lam1 : ℚ := (-1 + (s : ℚ)) / 2
    let lam2 : ℚ := (-1 - (s : ℚ)) / 2
    have hdiff : lam1 - lam2 = (s : ℚ) := by simp [lam1, lam2]; ring
    have hsum_lam : lam1 + lam2 = -1 := by simp [lam1, lam2]; ring
    have hprod_lam : lam1 * lam2 = -((d : ℚ) - 1) := by
      have hsQ : 4 * (d : ℚ) - 3 = (s : ℚ) ^ 2 := by
        have h1 : 4 * d = s ^ 2 + 3 := by omega
        have h2 : (4 * d : ℚ) = ((s ^ 2 + 3 : ℕ) : ℚ) := by exact_mod_cast h1
        push_cast at h2
        linarith
      simp only [lam1, lam2]
      linarith
    have hfac : (T_W - lam1 • (1 : W →ₗ[ℚ] W)) * (T_W - lam2 • (1 : W →ₗ[ℚ] W)) = 0 := by
      apply LinearMap.ext; intro w
      have h0 := LinearMap.congr_fun hquad w
      simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply, pow_two] at h0 ⊢
      have hlin : T_W (T_W w - lam2 • w) - lam1 • (T_W w - lam2 • w) =
          T_W (T_W w) - (lam1 + lam2) • T_W w + (lam1 * lam2) • w := by
        rw [map_sub, map_smul, smul_sub, smul_smul, add_smul, sub_sub]
        abel
      rw [hlin, hsum_lam, hprod_lam]
      ext i
      have hi := congrFun (congrArg Subtype.val h0) i
      simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
        Submodule.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at hi ⊢
      linarith
    obtain ⟨m₁, m₂, hm_sum_W, hm_tr_W⟩ :=
      trace_eq_of_quad_split T_W lam1 lam2 (by rw [hdiff]; exact hs_ne) hfac
    have hm_sum : m₁ + m₂ = d ^ 2 := hm_sum_W.trans hdimW
    have hm_tr : lam1 * (m₁ : ℚ) + lam2 * (m₂ : ℚ) = -(d : ℚ) := hm_tr_W.trans htrW
    -- Algebraic elimination: `16 * s * (m₁ - m₂) = s^4 - 2*s^2 - 15`, so `s ∣ 15`.
    have hm_rel_Q : (s : ℚ) * ((m₁ : ℚ) - (m₂ : ℚ)) = (d : ℚ) ^ 2 - 2 * (d : ℚ) := by
      have hm_sum_Q : (m₁ : ℚ) + (m₂ : ℚ) = (d : ℚ) ^ 2 := by exact_mod_cast hm_sum
      simp only [lam1, lam2] at hm_tr
      linarith
    have hm_rel_Z : (s : ℤ) * ((m₁ : ℤ) - (m₂ : ℤ)) = (d : ℤ) ^ 2 - 2 * (d : ℤ) := by
      exact_mod_cast hm_rel_Q
    have h4d : 4 * (d : ℤ) = (s : ℤ) ^ 2 + 3 := by
      have hnat : 4 * d = s ^ 2 + 3 := by omega
      exact_mod_cast hnat
    have hdiv15_Z : (s : ℤ) ∣ 15 := by
      refine ⟨(s : ℤ) ^ 3 - 2 * (s : ℤ) - 16 * ((m₁ : ℤ) - (m₂ : ℤ)), ?_⟩
      nlinarith
    have hdiv15 : s ∣ 15 := Int.natCast_dvd_natCast.mp hdiv15_Z
    have hs_le : s ≤ 15 := Nat.le_of_dvd (by decide) hdiv15
    have hs_cases : s = 3 ∨ s = 5 ∨ s = 15 := by
      interval_cases s <;> simp_all
    rcases hs_cases with rfl | rfl | rfl
    · right; left; omega
    · right; right; left; omega
    · right; right; right; omega
  · -- Case 2: `4 * d - 3` is not a perfect square, so `P = X^2 + X - (d - 1)` is irreducible over `ℚ`.
    let P : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.X - Polynomial.C ((d : ℚ) - 1)
    have hP_deg : P.natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 : Polynomial ℚ).natDegree = 2 := Polynomial.natDegree_X_pow 2
      have h2 : (Polynomial.X - Polynomial.C ((d : ℚ) - 1) : Polynomial ℚ).natDegree < 2 := by
        have hx : (Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by simp
        have hc : (Polynomial.C ((d : ℚ) - 1) : Polynomial ℚ).natDegree ≤ 1 := by
          rw [Polynomial.natDegree_C]; omega
        exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (by omega)
      have hP_eq : P = Polynomial.X ^ 2 + (Polynomial.X - Polynomial.C ((d : ℚ) - 1)) := by
        simp [P, add_sub_assoc]
      rw [hP_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
    have hP_ne_zero : P ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
    have hP_no_root : ∀ q : ℚ, P.eval q ≠ 0 := by
      intro q hq
      simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at hq
      let r : ℚ := 2 * q + 1
      have hr_sq : r ^ 2 = ((4 * d - 3 : ℕ) : ℚ) := by
        have h4 : ((4 * d - 3 : ℕ) : ℚ) = 4 * (d : ℚ) - 3 := by
          have : 3 ≤ 4 * d := by omega
          rw [Nat.cast_sub this]; push_cast; ring
        rw [h4]
        dsimp only [r]
        linarith
      have hr_den_mul : (r.num : ℚ) ^ 2 = ((4 * d - 3 : ℕ) : ℚ) * (r.den : ℚ) ^ 2 := by
        have hmul : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
        calc
          (r.num : ℚ) ^ 2 = (r * (r.den : ℚ)) ^ 2 := by rw [hmul]
          _ = r ^ 2 * (r.den : ℚ) ^ 2 := by ring
          _ = ((4 * d - 3 : ℕ) : ℚ) * (r.den : ℚ) ^ 2 := by rw [hr_sq]
      have hr_Z : r.num ^ 2 = ((4 * d - 3 : ℕ) : ℤ) * (r.den : ℤ) ^ 2 := by
        exact_mod_cast hr_den_mul
      have hr_N : r.num.natAbs ^ 2 = (4 * d - 3) * r.den ^ 2 := by
        have h1 : ((r.num.natAbs ^ 2 : ℕ) : ℤ) = (((4 * d - 3) * r.den ^ 2 : ℕ) : ℤ) := by
          calc
            ((r.num.natAbs ^ 2 : ℕ) : ℤ) = ((r.num.natAbs : ℤ) ^ 2) := by push_cast; rfl
            _ = r.num ^ 2 := Int.natAbs_sq r.num
            _ = ((4 * d - 3 : ℕ) : ℤ) * (r.den : ℤ) ^ 2 := hr_Z
            _ = (((4 * d - 3) * r.den ^ 2 : ℕ) : ℤ) := by push_cast; rfl
        exact_mod_cast h1
      have hdvd_den : r.den ∣ r.num.natAbs ^ 2 := ⟨(4 * d - 3) * r.den, by linarith⟩
      have hcop : Nat.Coprime r.den (r.num.natAbs ^ 2) := (r.reduced.symm).pow_right 2
      have hden1 : r.den = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd_den))
      rw [hden1, one_pow, mul_one] at hr_N
      exact hsq_nat ⟨r.num.natAbs, hr_N.symm⟩
    have hP_irred : Irreducible P := by
      refine ⟨fun hu => ?_, fun a b hab => ?_⟩
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      · have ha0 : a ≠ 0 := by rintro rfl; simp [hP_ne_zero] at hab
        have hb0 : b ≠ 0 := by rintro rfl; simp [hP_ne_zero] at hab
        have hdeg : a.natDegree + b.natDegree = 2 := by
          rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hP_deg]
        by_cases ha : a.natDegree = 0
        · left
          rw [Polynomial.isUnit_iff_degree_eq_zero]
          exact Polynomial.degree_eq_iff_natDegree_eq ha0 |>.mpr ha
        · by_cases hb : b.natDegree = 0
          · right
            rw [Polynomial.isUnit_iff_degree_eq_zero]
            exact Polynomial.degree_eq_iff_natDegree_eq hb0 |>.mpr hb
          · have ha1 : a.natDegree = 1 := by omega
            have hlc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
            let q : ℚ := -(a.coeff 0) / a.leadingCoeff
            have haq : a.eval q = 0 := by
              have ha_eq : a = Polynomial.C a.leadingCoeff * Polynomial.X + Polynomial.C (a.coeff 0) := by
                ext n
                cases n with
                | zero => simp
                | succ n =>
                  cases n with
                  | zero =>
                    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
                      Polynomial.coeff_C, mul_one, add_zero, ↓reduceIte, Nat.add_eq_zero_iff,
                      one_ne_zero, and_false]
                    rw [Polynomial.leadingCoeff, ha1]
                  | succ n =>
                    have hgt : a.natDegree < n + 2 := by omega
                    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
                    simp
              rw [ha_eq]
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_X, q]
              field_simp [hlc]
              ring
            exfalso
            apply hP_no_root q
            rw [hab, Polynomial.eval_mul, haq, zero_mul]
    obtain ⟨m, hdim_m, htr_m⟩ := trace_eq_of_quad_irred T_W ((d : ℚ) - 1) hP_irred hquad
    rw [hdimW] at hdim_m
    rw [htrW] at htr_m
    have hdm : d = m := by
      have : (d : ℚ) = (m : ℚ) := by linarith
      exact_mod_cast this
    left
    nlinarith

end HoffmanSingleton

section Moore57Projectors

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The automorphism group of a simple graph `G` (`G ≃g G`). -/
abbrev Aut {V : Type*} (G : SimpleGraph V) := G ≃g G

/-- Group homomorphism sending a graph automorphism to its underlying permutation. -/
def toPermHom {V : Type*} (G : SimpleGraph V) : Aut G →* Equiv.Perm V where
  toFun := RelIso.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
lemma toPermHom_apply {V : Type*} (G : SimpleGraph V) (x : Aut G) :
    toPermHom G x = x.toEquiv := rfl

lemma toEquiv_pow {V : Type*} (G : SimpleGraph V) (x : Aut G) (k : ℕ) :
    (x ^ k).toEquiv = x.toEquiv ^ k :=
  (toPermHom G).map_pow x k

lemma toEquiv_inv {V : Type*} (G : SimpleGraph V) (x : Aut G) :
    x⁻¹.toEquiv = x.toEquiv⁻¹ :=
  (toPermHom G).map_inv x

/-- Number of fixed vertices of an automorphism `x` of `G`. -/
def a0 {G : SimpleGraph V} (x : Aut G) : ℕ :=
  Fintype.card { v : V // x v = v }

/-- Number of vertices mapped by an automorphism `x` to an adjacent vertex. -/
def a1 (G : SimpleGraph V) [DecidableRel G.Adj] (x : Aut G) : ℕ :=
  Fintype.card { v : V // G.Adj v (x v) }

lemma permMatrix_comm_adjMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : Type*) [Semiring R] (x : Aut G) :
    permMatrix R x.toEquiv * G.adjMatrix R = G.adjMatrix R * permMatrix R x.toEquiv := by
  rw [permMatrix_comm_iff]
  intro i j
  simp only [SimpleGraph.adjMatrix_apply]
  have hiff : G.Adj (x i) (x j) ↔ G.Adj i j := x.map_rel_iff
  by_cases h : G.Adj i j
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

lemma permMatrix_comm_allOnes (R : Type*) [Semiring R] (t : Equiv.Perm V) :
    permMatrix R t * allOnes V R = allOnes V R * permMatrix R t := by
  rw [permMatrix_comm_iff]
  intro i j
  rfl

lemma trace_perm_mul_adjMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : Type*) [CommSemiring R] (x : Aut G) :
    Matrix.trace (permMatrix R x.toEquiv * G.adjMatrix R) = (a1 G x : R) := by
  simp only [Matrix.trace, Matrix.diag_apply, permMatrix_mul_apply, SimpleGraph.adjMatrix_apply]
  have hiff : ∀ i : V, G.Adj (x.symm i) i ↔ G.Adj i (x i) := by
    intro i
    have h1 : G.Adj (x (x.symm i)) (x i) ↔ G.Adj (x.symm i) i := x.map_rel_iff
    rw [x.apply_symm_apply i] at h1
    exact h1.symm
  have hcard :
      (∑ i : V, if G.Adj (x.symm i) i then (1 : R) else 0) =
      ((Finset.univ.filter (fun i : V => G.Adj i (x i))).card : R) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : G.Adj i (x i)
    · simp [h, (hiff i).mpr h]
    · simp [h, mt (hiff i).mp h]
  have hinv_eq : ∀ i : V, x.toEquiv⁻¹ i = x.symm i := fun _ => rfl
  simp_rw [hinv_eq]
  rw [hcard, a1, Fintype.card_subtype]

lemma trace_perm_mul_allOnes (R : Type*) [CommSemiring R] (t : Equiv.Perm V) :
    Matrix.trace (permMatrix R t * allOnes V R) = (Fintype.card V : R) := by
  simp [Matrix.trace, permMatrix_mul_apply, allOnes]

/-- Spectral projector `E_{-8} = (1/975)(455 I - 65 A + J)` over `Localization.Away 975`. -/
noncomputable def projNeg8Away (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V (Localization.Away (975 : ℤ)) :=
  (IsLocalization.Away.invSelf (S := Localization.Away (975 : ℤ)) (975 : ℤ)) •
    ((455 : Localization.Away (975 : ℤ)) • (1 : Matrix V V _) -
      (65 : Localization.Away (975 : ℤ)) • G.adjMatrix _ + allOnes V _)

/-- Spectral projector `E_7 = (1/750)(400 I + 50 A - J)` over `Localization.Away 750`. -/
noncomputable def projPos7Away (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V (Localization.Away (750 : ℤ)) :=
  (IsLocalization.Away.invSelf (S := Localization.Away (750 : ℤ)) (750 : ℤ)) •
    ((400 : Localization.Away (750 : ℤ)) • (1 : Matrix V V _) +
      (50 : Localization.Away (750 : ℤ)) • G.adjMatrix _ - allOnes V _)

/-- Rational spectral projector `E_{-8} = (1/975)(455 I - 65 A + J)` over `ℚ`. -/
noncomputable def projNeg8Rat (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (projNeg8Away G).map (awayToRat 975 (by norm_num))

/-- Rational spectral projector `E_7 = (1/750)(400 I + 50 A - J)` over `ℚ`. -/
noncomputable def projPos7Rat (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (projPos7Away G).map (awayToRat 750 (by norm_num))

private lemma away_invSelf_mul_cast (N : ℤ) :
    IsLocalization.Away.invSelf (S := Localization.Away N) N *
      (algebraMap ℤ (Localization.Away N) N) = 1 := by
  simpa [mul_comm] using
    (IsLocalization.Away.mul_invSelf (S := Localization.Away N) N)

private lemma projNeg8_idem_over_ring {R : Type*} [CommRing R]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    (c : R) (hc : c * 975 = 1) :
    let E : Matrix V V R := c • ((455 : R) • (1 : Matrix V V R) - (65 : R) • G.adjMatrix R + allOnes V R)
    E * E = E := by
  intro E
  let A : Matrix V V R := G.adjMatrix R
  let J : Matrix V V R := allOnes V R
  have hA2 : A * A = (56 : R) • (1 : Matrix V V R) - A + J := by
    have h := moore_adjMatrix_sq hG R
    have h56 : ((57 : ℕ) : R) - 1 = 56 := by norm_num
    rw [h56] at h
    exact eq_sub_of_add_eq h |> fun h' => by rw [h']; abel
  have hAJ : A * J = (57 : R) • J := adjMatrix_mul_allOnes hG.regular R
  have hJA : J * A = (57 : R) • J := allOnes_mul_adjMatrix hG.regular R
  have hJ2 : J * J = (3250 : R) • J := by
    show allOnes V R * allOnes V R = (3250 : R) • allOnes V R
    rw [allOnes_mul_allOnes, hG.card_eq]
    norm_num
  have hpoly :
      ((455 : R) • (1 : Matrix V V R) - (65 : R) • A + J) *
        ((455 : R) • (1 : Matrix V V R) - (65 : R) • A + J) =
      (975 : R) • ((455 : R) • (1 : Matrix V V R) - (65 : R) • A + J) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hA2, hAJ, hJA, hJ2, smul_add, smul_sub, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  change (c • ((455 : R) • (1 : Matrix V V R) - (65 : R) • A + J)) *
      (c • ((455 : R) • (1 : Matrix V V R) - (65 : R) • A + J)) =
      c • ((455 : R) • (1 : Matrix V V R) - (65 : R) • A + J)
  rw [Matrix.smul_mul, Matrix.mul_smul, hpoly, smul_smul, smul_smul]
  have hcc : c * c * 975 = c := by rw [mul_assoc, hc, mul_one]
  rw [hcc]

private lemma projPos7_idem_over_ring {R : Type*} [CommRing R]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G)
    (c : R) (hc : c * 750 = 1) :
    let E : Matrix V V R := c • ((400 : R) • (1 : Matrix V V R) + (50 : R) • G.adjMatrix R - allOnes V R)
    E * E = E := by
  intro E
  let A : Matrix V V R := G.adjMatrix R
  let J : Matrix V V R := allOnes V R
  have hA2 : A * A = (56 : R) • (1 : Matrix V V R) - A + J := by
    have h := moore_adjMatrix_sq hG R
    have h56 : ((57 : ℕ) : R) - 1 = 56 := by norm_num
    rw [h56] at h
    exact eq_sub_of_add_eq h |> fun h' => by rw [h']; abel
  have hAJ : A * J = (57 : R) • J := adjMatrix_mul_allOnes hG.regular R
  have hJA : J * A = (57 : R) • J := allOnes_mul_adjMatrix hG.regular R
  have hJ2 : J * J = (3250 : R) • J := by
    show allOnes V R * allOnes V R = (3250 : R) • allOnes V R
    rw [allOnes_mul_allOnes, hG.card_eq]
    norm_num
  have hpoly :
      ((400 : R) • (1 : Matrix V V R) + (50 : R) • A - J) *
        ((400 : R) • (1 : Matrix V V R) + (50 : R) • A - J) =
      (750 : R) • ((400 : R) • (1 : Matrix V V R) + (50 : R) • A - J) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hA2, hAJ, hJA, hJ2, smul_add, smul_sub, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  change (c • ((400 : R) • (1 : Matrix V V R) + (50 : R) • A - J)) *
      (c • ((400 : R) • (1 : Matrix V V R) + (50 : R) • A - J)) =
      c • ((400 : R) • (1 : Matrix V V R) + (50 : R) • A - J)
  rw [Matrix.smul_mul, Matrix.mul_smul, hpoly, smul_smul, smul_smul]
  have hcc : c * c * 750 = c := by rw [mul_assoc, hc, mul_one]
  rw [hcc]

private lemma permMatrix_comm_lincomb_over_ring {R : Type*} [CommRing R]
    {G : SimpleGraph V} [DecidableRel G.Adj] (x : Aut G) (c a b d : R) :
    permMatrix R x.toEquiv *
        (c • (a • (1 : Matrix V V R) + b • G.adjMatrix R + d • allOnes V R)) =
      (c • (a • (1 : Matrix V V R) + b • G.adjMatrix R + d • allOnes V R)) *
        permMatrix R x.toEquiv := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, Matrix.mul_one, Matrix.one_mul,
    permMatrix_comm_adjMatrix, permMatrix_comm_allOnes]

lemma projNeg8Away_idem {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) :
    projNeg8Away G * projNeg8Away G = projNeg8Away G := by
  have hc : IsLocalization.Away.invSelf (S := Localization.Away (975 : ℤ)) (975 : ℤ) * 975 = 1 := by
    have h1 : (975 : Localization.Away (975 : ℤ)) = algebraMap ℤ _ 975 := by norm_num
    rw [h1]
    exact away_invSelf_mul_cast 975
  exact projNeg8_idem_over_ring (R := Localization.Away (975 : ℤ)) hG _ hc

lemma projPos7Away_idem {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) :
    projPos7Away G * projPos7Away G = projPos7Away G := by
  have hc : IsLocalization.Away.invSelf (S := Localization.Away (750 : ℤ)) (750 : ℤ) * 750 = 1 := by
    have h1 : (750 : Localization.Away (750 : ℤ)) = algebraMap ℤ _ 750 := by norm_num
    rw [h1]
    exact away_invSelf_mul_cast 750
  exact projPos7_idem_over_ring (R := Localization.Away (750 : ℤ)) hG _ hc

lemma projNeg8Rat_idem {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) :
    projNeg8Rat G * projNeg8Rat G = projNeg8Rat G := by
  simpa [projNeg8Rat, Matrix.map_mul] using
    congrArg (Matrix.map · (awayToRat 975 (by norm_num))) (projNeg8Away_idem hG)

lemma projPos7Rat_idem {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMoore57 G) :
    projPos7Rat G * projPos7Rat G = projPos7Rat G := by
  simpa [projPos7Rat, Matrix.map_mul] using
    congrArg (Matrix.map · (awayToRat 750 (by norm_num))) (projPos7Away_idem hG)

lemma permMatrix_comm_projNeg8Away {G : SimpleGraph V} [DecidableRel G.Adj] (x : Aut G) :
    permMatrix (Localization.Away (975 : ℤ)) x.toEquiv * projNeg8Away G =
      projNeg8Away G * permMatrix (Localization.Away (975 : ℤ)) x.toEquiv := by
  have h := permMatrix_comm_lincomb_over_ring (R := Localization.Away (975 : ℤ)) x
    (IsLocalization.Away.invSelf (S := Localization.Away (975 : ℤ)) (975 : ℤ)) 455 (-65) 1
  have heq :
      (IsLocalization.Away.invSelf (S := Localization.Away (975 : ℤ)) (975 : ℤ)) •
        ((455 : Localization.Away (975 : ℤ)) • (1 : Matrix V V _) +
          (-65 : Localization.Away (975 : ℤ)) • G.adjMatrix _ +
          (1 : Localization.Away (975 : ℤ)) • allOnes V _) = projNeg8Away G := by
    ext i j
    simp only [projNeg8Away, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  rwa [heq] at h

lemma permMatrix_comm_projPos7Away {G : SimpleGraph V} [DecidableRel G.Adj] (x : Aut G) :
    permMatrix (Localization.Away (750 : ℤ)) x.toEquiv * projPos7Away G =
      projPos7Away G * permMatrix (Localization.Away (750 : ℤ)) x.toEquiv := by
  have h := permMatrix_comm_lincomb_over_ring (R := Localization.Away (750 : ℤ)) x
    (IsLocalization.Away.invSelf (S := Localization.Away (750 : ℤ)) (750 : ℤ)) 400 50 (-1)
  have heq :
      (IsLocalization.Away.invSelf (S := Localization.Away (750 : ℤ)) (750 : ℤ)) •
        ((400 : Localization.Away (750 : ℤ)) • (1 : Matrix V V _) +
          (50 : Localization.Away (750 : ℤ)) • G.adjMatrix _ +
          (-1 : Localization.Away (750 : ℤ)) • allOnes V _) = projPos7Away G := by
    ext i j
    simp only [projPos7Away, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  rwa [heq] at h

lemma permMatrix_comm_projNeg8Rat {G : SimpleGraph V} [DecidableRel G.Adj] (x : Aut G) :
    permMatrix ℚ x.toEquiv * projNeg8Rat G = projNeg8Rat G * permMatrix ℚ x.toEquiv := by
  simpa [projNeg8Rat, Matrix.map_mul, permMatrix_map] using
    congrArg (Matrix.map · (awayToRat 975 (by norm_num))) (permMatrix_comm_projNeg8Away x)

lemma permMatrix_comm_projPos7Rat {G : SimpleGraph V} [DecidableRel G.Adj] (x : Aut G) :
    permMatrix ℚ x.toEquiv * projPos7Rat G = projPos7Rat G * permMatrix ℚ x.toEquiv := by
  simpa [projPos7Rat, Matrix.map_mul, permMatrix_map] using
    congrArg (Matrix.map · (awayToRat 750 (by norm_num))) (permMatrix_comm_projPos7Away x)

omit [Fintype V] in
lemma projNeg8Rat_eq {G : SimpleGraph V} [DecidableRel G.Adj] :
    projNeg8Rat G = ((1 : ℚ) / 975) •
      ((455 : ℚ) • (1 : Matrix V V ℚ) - (65 : ℚ) • G.adjMatrix ℚ + allOnes V ℚ) := by
  have hinv : awayToRat 975 (by norm_num)
      (IsLocalization.Away.invSelf (S := Localization.Away (975 : ℤ)) (975 : ℤ)) = (1 : ℚ) / 975 := by
    have hmul := congrArg (awayToRat 975 (by norm_num)) (away_invSelf_mul_cast 975)
    simp only [map_mul, awayToRat_algebraMap, map_one] at hmul
    push_cast at hmul
    linarith
  ext i j
  simp only [projNeg8Rat, projNeg8Away, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.one_apply, allOnes_apply, smul_eq_mul, map_mul, map_add, map_sub,
    map_ofNat, map_one, hinv]
  by_cases hij : i = j <;> by_cases hadj : G.Adj i j <;>
    simp [hij, hadj, SimpleGraph.adjMatrix_apply]

omit [Fintype V] in
lemma projPos7Rat_eq {G : SimpleGraph V} [DecidableRel G.Adj] :
    projPos7Rat G = ((1 : ℚ) / 750) •
      ((400 : ℚ) • (1 : Matrix V V ℚ) + (50 : ℚ) • G.adjMatrix ℚ - allOnes V ℚ) := by
  have hinv : awayToRat 750 (by norm_num)
      (IsLocalization.Away.invSelf (S := Localization.Away (750 : ℤ)) (750 : ℤ)) = (1 : ℚ) / 750 := by
    have hmul := congrArg (awayToRat 750 (by norm_num)) (away_invSelf_mul_cast 750)
    simp only [map_mul, awayToRat_algebraMap, map_one] at hmul
    push_cast at hmul
    linarith
  ext i j
  simp only [projPos7Rat, projPos7Away, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.one_apply, allOnes_apply, smul_eq_mul, map_mul, map_add, map_sub,
    map_ofNat, map_one, hinv]
  by_cases hij : i = j <;> by_cases hadj : G.Adj i j <;>
    simp [hij, hadj, SimpleGraph.adjMatrix_apply]

/-- Exact trace formula `tr(T_x E_{-8}) = (7 a₀(x) - a₁(x) + 50) / 15`. -/
theorem trace_perm_mul_projNeg8Rat {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x : Aut G) :
    Matrix.trace (permMatrix ℚ x.toEquiv * projNeg8Rat G) =
      (7 * (a0 x : ℚ) - (a1 G x : ℚ) + 50) / 15 := by
  rw [projNeg8Rat_eq, Matrix.mul_smul, Matrix.trace_smul, mul_add, mul_sub,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    trace_permMatrix, trace_perm_mul_adjMatrix, trace_perm_mul_allOnes, hG.card_eq]
  change ((1 : ℚ) / 975) * (455 * (a0 x : ℚ) - 65 * (a1 G x : ℚ) + (3250 : ℚ)) = _
  ring

/-- Exact trace formula `tr(T_x E_7) = (8 a₀(x) + a₁(x) - 65) / 15`. -/
theorem trace_perm_mul_projPos7Rat {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x : Aut G) :
    Matrix.trace (permMatrix ℚ x.toEquiv * projPos7Rat G) =
      (8 * (a0 x : ℚ) + (a1 G x : ℚ) - 65) / 15 := by
  rw [projPos7Rat_eq, Matrix.mul_smul, Matrix.trace_smul, mul_sub, mul_add,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_permMatrix, trace_perm_mul_adjMatrix, trace_perm_mul_allOnes, hG.card_eq]
  change ((1 : ℚ) / 750) * (400 * (a0 x : ℚ) + 50 * (a1 G x : ℚ) - (3250 : ℚ)) = _
  ring

omit [Fintype V] in
/-- Mod-2 reduction of `E_{-8}` is `I + A + J`. -/
lemma projNeg8_mod_two {G : SimpleGraph V} [DecidableRel G.Adj] :
    (projNeg8Away G).map (awayToZMod 2 975 (by norm_num)) =
      (1 : Matrix V V (ZMod 2)) + G.adjMatrix (ZMod 2) + allOnes V (ZMod 2) := by
  have hinv : awayToZMod 2 975 (by norm_num)
      (IsLocalization.Away.invSelf (S := Localization.Away (975 : ℤ)) (975 : ℤ)) = 1 := by
    have hmul := congrArg (awayToZMod 2 975 (by norm_num)) (away_invSelf_mul_cast 975)
    simp only [map_mul, awayToZMod_algebraMap, map_one] at hmul
    have h975 : ((975 : ℤ) : ZMod 2) = 1 := by decide
    rw [h975, mul_one] at hmul
    exact hmul
  ext i j
  simp only [projNeg8Away, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, allOnes_apply, smul_eq_mul, map_mul, map_add, map_sub, map_ofNat, map_one,
    hinv, one_mul]
  have h455 : (455 : ZMod 2) = 1 := by decide
  have h65 : (65 : ZMod 2) = 1 := by decide
  rw [h455, h65]
  by_cases hij : i = j <;> by_cases hadj : G.Adj i j <;>
    simp [hij, hadj, SimpleGraph.adjMatrix_apply]

instance fact_prime_7 : Fact (Nat.Prime 7) := ⟨by decide⟩

omit [Fintype V] in
/-- Mod-7 reduction of `E_7` is `I + A - J`. -/
lemma projPos7_mod_seven {G : SimpleGraph V} [DecidableRel G.Adj] :
    (projPos7Away G).map (awayToZMod 7 750 (by norm_num)) =
      (1 : Matrix V V (ZMod 7)) + G.adjMatrix (ZMod 7) - allOnes V (ZMod 7) := by
  have hinv : awayToZMod 7 750 (by norm_num)
      (IsLocalization.Away.invSelf (S := Localization.Away (750 : ℤ)) (750 : ℤ)) = 1 := by
    have hmul := congrArg (awayToZMod 7 750 (by norm_num)) (away_invSelf_mul_cast 750)
    simp only [map_mul, awayToZMod_algebraMap, map_one] at hmul
    have h750 : ((750 : ℤ) : ZMod 7) = 1 := by decide
    rw [h750, mul_one] at hmul
    exact hmul
  ext i j
  simp only [projPos7Away, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, allOnes_apply, smul_eq_mul, map_mul, map_add, map_sub, map_ofNat, map_one,
    hinv, one_mul]
  have h400 : (400 : ZMod 7) = 1 := by decide
  have h50 : (50 : ZMod 7) = 1 := by decide
  rw [h400, h50]
  by_cases hij : i = j <;> by_cases hadj : G.Adj i j <;>
    simp [hij, hadj, SimpleGraph.adjMatrix_apply]

end Moore57Projectors

end Graphs.Moore57
