import Graphs.Conway99.G8915Mask1K2Mate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 Spectral Redundancy (`M_+ M_- = 12I + 2J - A - A²`), Global Kernel-Lift, `v_{p*,q*}`, and `u₂₇` / `u_g`

Formalizes the exact algebraic and spectral kernel theorems of Wave 32
(`conway99/g8915/runs/wave32/FINDINGS.md`, `conway99/g8915/spectral/verify_spectral.py`) in pure
`ℚ` and `ℤ` — **zero floating point, zero `ℝ`, zero spectral theorem, zero `native_decide`, zero
symmetry assumptions, and strictly local no-`L₂(3)` on `g8[915]`**:

1. **Exact `G_S - M Mᵀ ⪰ 0` Algebraic Redundancy over `ℚ`** (`specMPlus_mul_specMMinus_eq`,
   `seven_mul_gramResidual_eq_sandwich`, `gramResidual_psd_of_mplus_mminus_psd`,
   `gramSchur_principal_eq_and_psd`, `conway99_gramResidual_eq_zero`):
   For ANY `99 × 99` symmetric matrix `A` over `ℚ` with row/column sums `14`,
   `M₊ := A + 4 I - (18 / 99) J` and `M₋ := 3 I - A + (11 / 99) J` commute and satisfy:
   - `M₊ M₋ = M₋ M₊ = 12 I + 2 J - A - A²`, and
   - `7 (M₊ M₋) = M₊ M₋ M₊ + M₋ M₊ M₋` (from `M₊ + M₋ = 7 I - (7/99) J` and `J M₊ = 0`).
   Hence `M₊ ⪰ 0 ∧ M₋ ⪰ 0 ⇒ 12 I + 2 J - A - A² ⪰ 0`, whose principal `S × S` block for ANY
   subset `S : Finset V` (in particular `|S| = 27`) is identically the Schur complement
   `G_S - A_{S, Sᶜ} A_{S, Sᶜ}ᵀ ⪰ 0`. On any genuine Conway-99 graph, `12 I + 2 J - A - A² = 0`,
   so `G_S = A_{S, Sᶜ} A_{S, Sᶜ}ᵀ`.
2. **Pure-`ℤ` Global Sum-of-Squares Kernel-Lift Theorems**
   (`conway99_mminus_sum_sq_identity_int`, `conway99_mminus_psd_and_kernel_lift_int`,
   `conway99_mplus_sum_sq_identity_int`, `conway99_mplus_psd_and_kernel_lift_int`):
   Directly from `conway99_rayleigh_seven_mul_eq_sum_sq`, proves for EVERY `f : V → ℤ` (with NO
   zero-sum assumption, `S = ∑ f`):
   - `63 · (9 · (3 ∑ f² - ∑ f Af) + S²) = ∑_v (9 (3 f_v - (Af)_v) + S)²`,
   - `77 · (11 · (4 ∑ f² + ∑ f Af) - 2 S²) = ∑_v (11 (4 f_v + (Af)_v) - 2 S)²`.
   Consequently, any vector `f` annihilating `fᵀ M₋ f` (for instance, any nullvector of a
   principal restriction `M₋|_S` zero-padded outside `S`) satisfies **`M₋ f = 0` on ALL `99`
   vertices**!
3. **Exact Universal `λ = 3` Edge Eigenvector `v_{p,q}` & `g8[915]` `S₃₉` Corollary**
   (`conway99_edgeEigenVec_props`, `conway99_g8915_s39_edgeEigenVec`):
   For ANY adjacent pair `p ~ q` in ANY Conway-99 graph, letting
   `X = N(p) \ (N(q) ∪ {q})` and `Y = N(q) \ (N(p) ∪ {p})` (`|X| = |Y| = 12`), the `26`-support
   vector `v_{p,q} = 3(e_p - e_q) + 1_X - 1_Y` satisfies `∑ v = 0`, `vᵀ (3I - A) v = 0`, hence
   **`A v_{p,q} = 3 v_{p,q}` on ALL `99` vertices**, forcing **`|N(w) ∩ X| = |N(w) ∩ Y|`** for all
   `73` vertices outside `{p, q} ∪ X ∪ Y`. For any induced `H ≅ g8[915]` (local no-`L₂(3)` only)
   with unique `P`-edge `p* ~ q*`, `supp(v_{p*,q*}) ⊆ S₃₉ = H ∪ P ∪ W₀ ∪ S(p*) ∪ S(q*)` (`|S₃₉| = 39`),
   forcing `v_{p*,q*} ∈ ker(M₋|_{39})` and `|N(w) ∩ X| = |N(w) ∩ Y|` for all `60` vertices `w ∉ S₃₉`.
4. **Exact `27`-Vertex Kernel Vectors `u₂₇ ∈ ker(M₋|_{27})` & `u_g ∈ ker(G₂₇)`**
   (`conway99_g8915_u27_kernel_global`, `conway99_g8915_ug_gram_kernel`):
   For any induced `H ≅ g8[915]` under local no-`L₂(3)`, `u₂₇ = 6·1_RIM + 7·1_CORE + 1_P - 1_{W₀}`
   (`∑ u₂₇ = 45`) lies in `ker(M₋|_{27})`, hence lifts globally via `M₋ u₂₇ = 0` to ALL `99`
   vertices — recovering `d_{W₀}(v) = 1 + d_P(v)` (`v ∈ D₃`) and `d_{W₀}(v) = 2 + d_P(v)`
   (`v ∈ D₄`) — while `u_g = u₂₇ - 5·1_H = 1_RIM + 2·1_CORE + 1_P - 1_{W₀}` satisfies `Mᵀ u_g = 0`
   on all `72` vertices of `D₃ ∪ D₄` and hence **`G₂₇ u_g = 0`**.
-/

open scoped BigOperators Matrix
open Matrix SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Exact `M₊ M₋ = 12 I + 2 J - A - A²` Redundancy & `G_S - M Mᵀ ⪰ 0` over `ℚ` -/

section GramRedundancy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Spectral PSD cone matrix `M₊ = A + 4 I - (18 / 99) J` (`λ_min(A | 1⊥) ≥ -4`). -/
def specMPlus (A : Matrix V V ℚ) : Matrix V V ℚ :=
  A + (4 : ℚ) • (1 : Matrix V V ℚ) - (18 / 99 : ℚ) • allOnesMatrix V ℚ

/-- Spectral PSD cone matrix `M₋ = 3 I - A + (11 / 99) J` (`λ_max(A | 1⊥) ≤ 3`). -/
def specMMinus (A : Matrix V V ℚ) : Matrix V V ℚ :=
  (3 : ℚ) • (1 : Matrix V V ℚ) - A + (11 / 99 : ℚ) • allOnesMatrix V ℚ

/-- Conway-99 quadratic SRG residual `12 I + 2 J - A - A²`. -/
def gramResidual (A : Matrix V V ℚ) : Matrix V V ℚ :=
  (12 : ℚ) • (1 : Matrix V V ℚ) + (2 : ℚ) • allOnesMatrix V ℚ - A - A * A

/-- Principal Gram target matrix `G_S = 12 I_S + 2 J_S - A_SS - A_SS²` on subset `S : Finset V`. -/
def gramTarget (A : Matrix V V ℚ) (S : Finset V) (i j : V) : ℚ :=
  (if i = j then (12 : ℚ) else 0) + 2 - A i j - ∑ k ∈ S, A i k * A k j

/-- Outer cross-Gram matrix `(M Mᵀ)_{ij} = ∑_{k ∈ Sᶜ} A_{ik} A_{jk}` on subset `S : Finset V`. -/
def crossGram (A : Matrix V V ℚ) (S : Finset V) (i j : V) : ℚ :=
  ∑ k ∈ Sᶜ, A i k * A j k

omit [Fintype V] [DecidableEq V] in
private lemma allOnesMatrix_transpose : (allOnesMatrix V ℚ)ᵀ = allOnesMatrix V ℚ := rfl

private lemma specMPlus_mul_allOnes (hcard : Fintype.card V = 99) (A : Matrix V V ℚ)
    (hAJ : A * allOnesMatrix V ℚ = (14 : ℚ) • allOnesMatrix V ℚ) :
    specMPlus A * allOnesMatrix V ℚ = 0 := by
  dsimp only [specMPlus]
  rw [sub_mul, add_mul, hAJ, smul_mul, Matrix.one_mul, smul_mul, allOnes_mul_allOnes, hcard]
  ext u v
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply, Matrix.zero_apply]
  norm_num

private lemma allOnes_mul_specMPlus (hcard : Fintype.card V = 99) (A : Matrix V V ℚ)
    (hJA : allOnesMatrix V ℚ * A = (14 : ℚ) • allOnesMatrix V ℚ) :
    allOnesMatrix V ℚ * specMPlus A = 0 := by
  dsimp only [specMPlus]
  rw [mul_sub, mul_add, hJA, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, allOnes_mul_allOnes, hcard]
  ext u v
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply, Matrix.zero_apply]
  norm_num

private lemma specMMinus_mul_allOnes (hcard : Fintype.card V = 99) (A : Matrix V V ℚ)
    (hAJ : A * allOnesMatrix V ℚ = (14 : ℚ) • allOnesMatrix V ℚ) :
    specMMinus A * allOnesMatrix V ℚ = 0 := by
  dsimp only [specMMinus]
  rw [add_mul, sub_mul, hAJ, smul_mul, Matrix.one_mul, smul_mul, allOnes_mul_allOnes, hcard]
  ext u v
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply, Matrix.zero_apply]
  norm_num

private lemma allOnes_mul_specMMinus (hcard : Fintype.card V = 99) (A : Matrix V V ℚ)
    (hJA : allOnesMatrix V ℚ * A = (14 : ℚ) • allOnesMatrix V ℚ) :
    allOnesMatrix V ℚ * specMMinus A = 0 := by
  dsimp only [specMMinus]
  rw [mul_add, mul_sub, hJA, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, allOnes_mul_allOnes, hcard]
  ext u v
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply, Matrix.zero_apply]
  norm_num

/-- **Exact `G₂₇` Algebraic Redundancy Operator Identity:**
For ANY `99 × 99` matrix `A` over `ℚ` with row and column sums `14` (`A J = J A = 14 J`),
`M₊` and `M₋` commute and multiply to `12 I + 2 J - A - A²`. -/
theorem specMPlus_mul_specMMinus_eq (hcard : Fintype.card V = 99) (A : Matrix V V ℚ)
    (hAJ : A * allOnesMatrix V ℚ = (14 : ℚ) • allOnesMatrix V ℚ)
    (hJA : allOnesMatrix V ℚ * A = (14 : ℚ) • allOnesMatrix V ℚ) :
    specMPlus A * specMMinus A = gramResidual A ∧
    specMMinus A * specMPlus A = gramResidual A := by
  have hJ2 : allOnesMatrix V ℚ * allOnesMatrix V ℚ = (99 : ℚ) • allOnesMatrix V ℚ := by
    rw [allOnes_mul_allOnes, hcard]; norm_num
  constructor
  · dsimp only [specMPlus, specMMinus, gramResidual]
    simp only [sub_mul, add_mul, mul_add, mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hAJ, hJA, hJ2]
    ext u v
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      allOnesMatrix_apply]
    ring
  · dsimp only [specMPlus, specMMinus, gramResidual]
    simp only [add_mul, sub_mul, mul_sub, mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hAJ, hJA, hJ2]
    ext u v
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      allOnesMatrix_apply]
    ring

/-- **Pure-`ℚ` Sandwich Identity (`7 (M₊ M₋) = M₊ M₋ M₊ + M₋ M₊ M₋`):**
Eliminates any need for eigenvalues, `ℝ`, or the spectral theorem to deduce `M₊ M₋ ⪰ 0` from
`M₊ ⪰ 0` and `M₋ ⪰ 0`. -/
theorem seven_mul_gramResidual_eq_sandwich (hcard : Fintype.card V = 99) (A : Matrix V V ℚ)
    (hAJ : A * allOnesMatrix V ℚ = (14 : ℚ) • allOnesMatrix V ℚ)
    (hJA : allOnesMatrix V ℚ * A = (14 : ℚ) • allOnesMatrix V ℚ) :
    (7 : ℚ) • gramResidual A =
      specMPlus A * specMMinus A * specMPlus A + specMMinus A * specMPlus A * specMMinus A := by
  obtain ⟨hpm, hmp⟩ := specMPlus_mul_specMMinus_eq hcard A hAJ hJA
  have hsum : specMPlus A + specMMinus A =
      (7 : ℚ) • (1 : Matrix V V ℚ) - (7 / 99 : ℚ) • allOnesMatrix V ℚ := by
    dsimp only [specMPlus, specMMinus]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      allOnesMatrix_apply]
    ring
  have hJmul : allOnesMatrix V ℚ * gramResidual A = 0 := by
    rw [← hpm, ← Matrix.mul_assoc, allOnes_mul_specMPlus hcard A hJA, Matrix.zero_mul]
  have hL : (specMPlus A + specMMinus A) * gramResidual A = (7 : ℚ) • gramResidual A := by
    rw [hsum, sub_mul, smul_mul, Matrix.one_mul, smul_mul, hJmul, smul_zero, sub_zero]
  rw [← hL, add_mul]
  congr 1
  · rw [← hmp, Matrix.mul_assoc]
  · rw [← hpm, Matrix.mul_assoc]

omit [DecidableEq V] in
private lemma symm_quad_sandwich {M B : Matrix V V ℚ} (hMsym : Mᵀ = M) (x : V → ℚ) :
    x ⬝ᵥ (M * B * M).mulVec x = (M.mulVec x) ⬝ᵥ (B.mulVec (M.mulVec x)) := by
  have h1 : ∀ y : V → ℚ, x ⬝ᵥ M.mulVec y = M.mulVec x ⬝ᵥ y := fun y => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hji : M j i = M i j := congrArg (fun N : Matrix V V ℚ => N i j) hMsym
    rw [hji]; ring
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec]

/-- **Pure-`ℚ` PSD Implication (`M₊ ⪰ 0 ∧ M₋ ⪰ 0 ⇒ 12 I + 2 J - A - A² ⪰ 0`):**
For ANY `99 × 99` symmetric matrix `A` over `ℚ` with row sums `14`, if both `M₊` and `M₋` have
non-negative quadratic forms on `V → ℚ`, then `gramResidual A = 12 I + 2 J - A - A²` also has a
non-negative quadratic form on `V → ℚ`. -/
theorem gramResidual_psd_of_mplus_mminus_psd (hcard : Fintype.card V = 99) (A : Matrix V V ℚ)
    (hAsym : Aᵀ = A) (hAJ : A * allOnesMatrix V ℚ = (14 : ℚ) • allOnesMatrix V ℚ)
    (hMp : ∀ y : V → ℚ, 0 ≤ y ⬝ᵥ (specMPlus A).mulVec y)
    (hMm : ∀ y : V → ℚ, 0 ≤ y ⬝ᵥ (specMMinus A).mulVec y) :
    ∀ x : V → ℚ, 0 ≤ x ⬝ᵥ (gramResidual A).mulVec x := by
  have hJA : allOnesMatrix V ℚ * A = (14 : ℚ) • allOnesMatrix V ℚ := by
    have ht := congrArg Matrix.transpose hAJ
    rw [Matrix.transpose_mul, Matrix.transpose_smul, allOnesMatrix_transpose, hAsym] at ht
    exact ht
  have hMpsym : (specMPlus A)ᵀ = specMPlus A := by
    dsimp only [specMPlus]
    rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, allOnesMatrix_transpose, hAsym]
  have hMmsym : (specMMinus A)ᵀ = specMMinus A := by
    dsimp only [specMMinus]
    rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, allOnesMatrix_transpose, hAsym]
  intro x
  have h7 := seven_mul_gramResidual_eq_sandwich hcard A hAJ hJA
  have hq : 7 * (x ⬝ᵥ (gramResidual A).mulVec x) =
      ((specMPlus A).mulVec x) ⬝ᵥ (specMMinus A).mulVec ((specMPlus A).mulVec x) +
      ((specMMinus A).mulVec x) ⬝ᵥ (specMPlus A).mulVec ((specMMinus A).mulVec x) := by
    have hL : 7 * (x ⬝ᵥ (gramResidual A).mulVec x) = x ⬝ᵥ ((7 : ℚ) • gramResidual A).mulVec x := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hL, h7, Matrix.add_mulVec, dotProduct_add,
      symm_quad_sandwich hMpsym x, symm_quad_sandwich hMmsym x]
  have h1 := hMm ((specMPlus A).mulVec x)
  have h2 := hMp ((specMMinus A).mulVec x)
  linarith

/-- **Exact `G_S - M Mᵀ ⪰ 0` Principal Schur-Complement Redundancy Theorem (for ANY `S : Finset V`,
in particular `|S| = 27`):**
1. Entrywise on every `i, j : V`, `(12 I + 2 J - A - A²)_{ij} = (G_S - M Mᵀ)_{ij}` where
   `M = A_{S, Sᶜ}`.
2. Whenever `M₊ ⪰ 0` and `M₋ ⪰ 0`, the Schur complement `G_S - M Mᵀ` is automatically PSD on `S`. -/
theorem gramSchur_principal_eq_and_psd (hcard : Fintype.card V = 99) (A : Matrix V V ℚ)
    (hAsym : Aᵀ = A) (hAJ : A * allOnesMatrix V ℚ = (14 : ℚ) • allOnesMatrix V ℚ)
    (S : Finset V) :
    (∀ i j : V, gramResidual A i j = gramTarget A S i j - crossGram A S i j) ∧
    ((∀ y : V → ℚ, 0 ≤ y ⬝ᵥ (specMPlus A).mulVec y) →
     (∀ y : V → ℚ, 0 ≤ y ⬝ᵥ (specMMinus A).mulVec y) →
     ∀ x : V → ℚ, (∀ v ∉ S, x v = 0) →
       0 ≤ ∑ i ∈ S, ∑ j ∈ S, x i * (gramTarget A S i j - crossGram A S i j) * x j) := by
  have hentry : ∀ i j : V, gramResidual A i j = gramTarget A S i j - crossGram A S i j := by
    intro i j
    dsimp only [gramResidual, gramTarget, crossGram]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      allOnesMatrix_apply, Matrix.one_apply, Matrix.mul_apply]
    have hsplit : ∑ k : V, A i k * A k j = (∑ k ∈ S, A i k * A k j) + ∑ k ∈ Sᶜ, A i k * A k j :=
      (Finset.sum_add_sum_compl S (fun k => A i k * A k j)).symm
    have hsym_c : ∑ k ∈ Sᶜ, A i k * A k j = ∑ k ∈ Sᶜ, A i k * A j k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hkj : A k j = A j k := congrArg (fun N : Matrix V V ℚ => N j k) hAsym
      rw [hkj]
    rw [hsplit, hsym_c]
    split_ifs <;> ring
  refine ⟨hentry, fun hMp hMm x hxS => ?_⟩
  have hpsd := gramResidual_psd_of_mplus_mminus_psd hcard A hAsym hAJ hMp hMm x
  have heq : x ⬝ᵥ (gramResidual A).mulVec x =
      ∑ i ∈ S, ∑ j ∈ S, x i * (gramTarget A S i j - crossGram A S i j) * x j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have h1 : ∀ i : V, (∑ j : V, x i * (gramResidual A i j * x j)) =
        if i ∈ S then ∑ j ∈ S, x i * (gramTarget A S i j - crossGram A S i j) * x j else 0 := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun j _ => by rw [hentry i j]; ring
        · intro j _ hjS; rw [hxS j hjS]; ring
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => by rw [hxS i hi]; ring
    simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  linarith

/-- On any genuine Conway-99 graph `G`, `gramResidual (G.adjMatrix ℚ) = 0`, so `G_S = M Mᵀ`
entrywise on every subset `S : Finset V`. -/
theorem conway99_gramResidual_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) :
    gramResidual (G.adjMatrix ℚ) = 0 ∧
    ∀ (S : Finset V) (i j : V), gramTarget (G.adjMatrix ℚ) S i j = crossGram (G.adjMatrix ℚ) S i j := by
  have hsq := adjMatrix_sq_add_adjMatrix ℚ hG.srg
  have hzero : gramResidual (G.adjMatrix ℚ) = 0 := by
    dsimp only [gramResidual]
    ext u v
    have huv := congrArg (fun M : Matrix V V ℚ => M u v) hsq
    have h12 : ((14 : ℕ) : ℚ) - 2 = 12 := by norm_num
    rw [h12] at huv
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      allOnesMatrix_apply, Matrix.zero_apply] at huv ⊢
    linarith
  have hAsym : (G.adjMatrix ℚ)ᵀ = G.adjMatrix ℚ := G.isSymm_adjMatrix
  have hAJ : G.adjMatrix ℚ * allOnesMatrix V ℚ = (14 : ℚ) • allOnesMatrix V ℚ := by
    simpa using adjMatrix_mul_allOnes ℚ hG.srg
  refine ⟨hzero, fun S i j => ?_⟩
  have hsub := (gramSchur_principal_eq_and_psd hG.card_eq (G.adjMatrix ℚ) hAsym hAJ S).1 i j
  have hz : gramResidual (G.adjMatrix ℚ) i j = 0 := congrArg (fun M : Matrix V V ℚ => M i j) hzero
  linarith

end GramRedundancy

/-! ### Section 2: Pure-`ℤ` Global Sum-of-Squares Kernel-Lift Theorems (`M₋` and `M₊`) -/

section GlobalKernelLift

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Pure-`ℤ` Global `M₋` Sum-of-Squares Identity (NO zero-sum assumption!):**
For ANY Conway-99 graph `G` and ANY `f : V → ℤ` (letting `S = ∑ f`),
`63 * (9 * (3 ∑ f² - ∑_{v ~ u} f_v f_u) + S²) = ∑_v (9 (3 f_v - (Af)_v) + S)²`. -/
theorem conway99_mminus_sum_sq_identity_int (hG : IsConway99 G) (f : V → ℤ) :
    let S : ℤ := ∑ x : V, f x
    63 * (9 * (3 * (∑ v : V, f v * f v) - ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u) + S * S) =
      ∑ v : V, (9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S) *
               (9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S) := by
  intro S
  let g : V → ℤ := fun v => 99 * f v - S
  have hcard : (Finset.univ : Finset V).card = 99 := by
    rw [Finset.card_univ, hG.card_eq]
  have hg_sum : ∑ v : V, g v = 0 := by
    dsimp only [g]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
    change 99 * S - (99 : ℤ) * S = 0; ring
  have hAg : ∀ v : V, ∑ u ∈ G.neighborFinset v, g u =
      99 * (∑ u ∈ G.neighborFinset v, f u) - 14 * S := by
    intro v
    dsimp only [g]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hG.srg.deg v]
    norm_num
  have hAf_sum : ∑ v : V, ∑ u ∈ G.neighborFinset v, f u = 14 * S := by
    have hswap : ∑ v : V, ∑ u ∈ G.neighborFinset v, f u =
        ∑ u : V, ∑ v : V, if G.Adj v u then f u else 0 := by
      trans ∑ v : V, ∑ u : V, if G.Adj v u then f u else 0
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter]; congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
      · exact Finset.sum_comm
    rw [hswap]
    have hinner : ∀ u : V, (∑ v : V, if G.Adj v u then f u else 0) = 14 * f u := by
      intro u
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hflt : (Finset.univ.filter fun v : V => G.Adj v u) = G.neighborFinset u := by
        ext v; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      rw [hflt, hG.srg.deg u]; norm_num
    simp_rw [hinner, ← Finset.mul_sum]; rfl
  have hg_sq : ∑ v : V, g v * g v = 9801 * (∑ v : V, f v * f v) - 99 * (S * S) := by
    have hpt : ∀ v : V, g v * g v = 9801 * (f v * f v) - (198 * S) * f v + S * S := fun v => by
      dsimp only [g]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ v : V, (9801 : ℤ) * (f v * f v) = 9801 * ∑ v : V, f v * f v := (Finset.mul_sum ..).symm
    have h2 : ∑ v : V, (198 * S) * f v = 198 * S * S := by rw [← Finset.mul_sum]
    have h3 : ∑ _v : V, S * S = 99 * (S * S) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; norm_num
    rw [h1, h2, h3]; ring
  have hg_quad : ∑ v : V, ∑ u ∈ G.neighborFinset v, g v * g u =
      9801 * (∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u) - 1386 * (S * S) := by
    have hpt : ∀ v : V, ∑ u ∈ G.neighborFinset v, g v * g u =
        9801 * (∑ u ∈ G.neighborFinset v, f v * f u) - (1386 * S) * f v -
        (99 * S) * (∑ u ∈ G.neighborFinset v, f u) + 14 * (S * S) := by
      intro v
      rw [← Finset.mul_sum, hAg v]
      have hfmul : f v * ∑ u ∈ G.neighborFinset v, f u = ∑ u ∈ G.neighborFinset v, f v * f u :=
        Finset.mul_sum ..
      dsimp only [g]
      linarith
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ v : V, (9801 : ℤ) * (∑ u ∈ G.neighborFinset v, f v * f u) =
        9801 * ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u := (Finset.mul_sum ..).symm
    have h2 : ∑ v : V, (1386 * S) * f v = 1386 * S * S := by rw [← Finset.mul_sum]
    have h3 : ∑ v : V, (99 * S) * (∑ u ∈ G.neighborFinset v, f u) = 99 * S * (14 * S) := by
      rw [← Finset.mul_sum, hAf_sum]
    have h4 : ∑ _v : V, (14 : ℤ) * (S * S) = 99 * (14 * (S * S)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]; norm_num
    rw [h1, h2, h3, h4]; ring
  have hRHS : ∑ v : V, (3 * g v - ∑ u ∈ G.neighborFinset v, g u) *
      (3 * g v - ∑ u ∈ G.neighborFinset v, g u) =
      121 * ∑ v : V, (9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S) *
                     (9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hAg v]; dsimp only [g]; ring
  have h7 := conway99_rayleigh_seven_mul_eq_sum_sq hG g hg_sum
  rw [hg_sq, hg_quad, hRHS] at h7
  linarith

/-- **Pure-`ℤ` Global `M₋ ⪰ 0` & Kernel-Lift Theorem (`vᵀ M₋ v = 0 ⇔ M₋ v = 0` on ALL `99` vertices):**
Any integer vector `f : V → ℤ` whose `M₋`-quadratic form vanishes (in particular, any nullvector
of a principal block `M₋|_S` zero-padded outside `S`) automatically satisfies the `M₋ f = 0` row
equation at **every** vertex `v : V` of the `99`-vertex Conway-99 graph. -/
theorem conway99_mminus_psd_and_kernel_lift_int (hG : IsConway99 G) (f : V → ℤ) :
    let S : ℤ := ∑ x : V, f x
    0 ≤ 9 * (3 * (∑ v : V, f v * f v) - ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u) + S * S ∧
    (9 * (3 * (∑ v : V, f v * f v) - ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u) + S * S = 0 ↔
      ∀ v : V, 9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S = 0) ∧
    (S = 0 →
      (3 * (∑ v : V, f v * f v) = ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u ↔
        ∀ v : V, 3 * f v = ∑ u ∈ G.neighborFinset v, f u)) := by
  intro S
  have hid := conway99_mminus_sum_sq_identity_int hG f
  have hnn : 0 ≤ ∑ v : V, (9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S) *
                          (9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S) :=
    Finset.sum_nonneg fun v _ => mul_self_nonneg _
  have hpsd : 0 ≤ 9 * (3 * (∑ v : V, f v * f v) - ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u) +
      S * S := by
    linarith
  have hiff : 9 * (3 * (∑ v : V, f v * f v) - ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u) +
      S * S = 0 ↔ ∀ v : V, 9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S = 0 := by
    constructor
    · intro h0
      have hsum0 : ∑ v : V, (9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S) *
                            (9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S) = 0 := by
        linarith
      intro v
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => mul_self_nonneg _)).mp hsum0 v
        (Finset.mem_univ v)
      exact mul_self_eq_zero.mp hsq0
    · intro hall
      have hsum0 : ∑ v : V, (9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S) *
                            (9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S) = 0 :=
        Finset.sum_eq_zero fun v _ => by rw [hall v, mul_zero]
      linarith
  refine ⟨hpsd, hiff, fun hS0 => ?_⟩
  constructor
  · intro heq v
    have h9 := hiff.mp (by rw [hS0]; linarith) v
    rw [hS0] at h9; linarith
  · intro hall
    have h0 := hiff.mpr (fun v => by rw [hS0, ← hall v]; ring)
    rw [hS0] at h0; linarith

/-- **Pure-`ℤ` Global `M₊` Sum-of-Squares Identity (NO zero-sum assumption!):**
For ANY Conway-99 graph `G` and ANY `f : V → ℤ` (letting `S = ∑ f`),
`77 * (11 * (4 ∑ f² + ∑_{v ~ u} f_v f_u) - 2 S²) = ∑_v (11 (4 f_v + (Af)_v) - 2 S)²`. -/
theorem conway99_mplus_sum_sq_identity_int (hG : IsConway99 G) (f : V → ℤ) :
    let S : ℤ := ∑ x : V, f x
    77 * (11 * (4 * (∑ v : V, f v * f v) + ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u) -
        2 * (S * S)) =
      ∑ v : V, (11 * (4 * f v + ∑ u ∈ G.neighborFinset v, f u) - 2 * S) *
               (11 * (4 * f v + ∑ u ∈ G.neighborFinset v, f u) - 2 * S) := by
  intro S
  have hm := conway99_mminus_sum_sq_identity_int hG f
  have hcard : (Finset.univ : Finset V).card = 99 := by
    rw [Finset.card_univ, hG.card_eq]
  have hAf_sum : ∑ v : V, ∑ u ∈ G.neighborFinset v, f u = 14 * S := by
    have hswap : ∑ v : V, ∑ u ∈ G.neighborFinset v, f u =
        ∑ u : V, ∑ v : V, if G.Adj v u then f u else 0 := by
      trans ∑ v : V, ∑ u : V, if G.Adj v u then f u else 0
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter]; congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
      · exact Finset.sum_comm
    rw [hswap]
    have hinner : ∀ u : V, (∑ v : V, if G.Adj v u then f u else 0) = 14 * f u := by
      intro u
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hflt : (Finset.univ.filter fun v : V => G.Adj v u) = G.neighborFinset u := by
        ext v; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      rw [hflt, hG.srg.deg u]; norm_num
    simp_rw [hinner, ← Finset.mul_sum]; rfl
  -- Compare `81 * ∑ (11(4f + Af) - 2S)²` vs `121 * ∑ (9(3f - Af) + S)²` pointwise (`Af²` cancels!)
  have hdiff :
      81 * (∑ v : V, (11 * (4 * f v + ∑ u ∈ G.neighborFinset v, f u) - 2 * S) *
                     (11 * (4 * f v + ∑ u ∈ G.neighborFinset v, f u) - 2 * S)) -
      121 * (∑ v : V, (9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S) *
                      (9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S)) =
      68607 * (∑ v : V, f v * f v) + 137214 * (∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u) -
        20097 * (S * S) := by
    have hL1 : 81 * (∑ v : V, (11 * (4 * f v + ∑ u ∈ G.neighborFinset v, f u) - 2 * S) *
                              (11 * (4 * f v + ∑ u ∈ G.neighborFinset v, f u) - 2 * S)) =
        ∑ v : V, 81 * ((11 * (4 * f v + ∑ u ∈ G.neighborFinset v, f u) - 2 * S) *
                       (11 * (4 * f v + ∑ u ∈ G.neighborFinset v, f u) - 2 * S)) := Finset.mul_sum ..
    have hL2 : 121 * (∑ v : V, (9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S) *
                               (9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S)) =
        ∑ v : V, 121 * ((9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S) *
                        (9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S)) := Finset.mul_sum ..
    rw [hL1, hL2, ← Finset.sum_sub_distrib]
    have hpt : ∀ v : V,
        81 * ((11 * (4 * f v + ∑ u ∈ G.neighborFinset v, f u) - 2 * S) *
              (11 * (4 * f v + ∑ u ∈ G.neighborFinset v, f u) - 2 * S)) -
        121 * ((9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S) *
               (9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S)) =
        68607 * (f v * f v) + 137214 * (∑ u ∈ G.neighborFinset v, f v * f u) -
        (20790 * S) * f v - (1386 * S) * (∑ u ∈ G.neighborFinset v, f u) + 203 * (S * S) := by
      intro v
      have hfmul : f v * ∑ u ∈ G.neighborFinset v, f u = ∑ u ∈ G.neighborFinset v, f v * f u :=
        Finset.mul_sum ..
      linarith [show 81 * ((11 * (4 * f v + ∑ u ∈ G.neighborFinset v, f u) - 2 * S) *
                (11 * (4 * f v + ∑ u ∈ G.neighborFinset v, f u) - 2 * S)) -
          121 * ((9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S) *
                 (9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + S)) =
          68607 * (f v * f v) + 137214 * (f v * ∑ u ∈ G.neighborFinset v, f u) -
          (20790 * S) * f v - (1386 * S) * (∑ u ∈ G.neighborFinset v, f u) + 203 * (S * S) by ring]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ v : V, (68607 : ℤ) * (f v * f v) = 68607 * ∑ v : V, f v * f v := (Finset.mul_sum ..).symm
    have h2 : ∑ v : V, (137214 : ℤ) * (∑ u ∈ G.neighborFinset v, f v * f u) =
        137214 * ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u := (Finset.mul_sum ..).symm
    have h3 : ∑ v : V, (20790 * S) * f v = 20790 * S * S := by rw [← Finset.mul_sum]
    have h4 : ∑ v : V, (1386 * S) * (∑ u ∈ G.neighborFinset v, f u) = 1386 * S * (14 * S) := by
      rw [← Finset.mul_sum, hAf_sum]
    have h5 : ∑ _v : V, (203 : ℤ) * (S * S) = 99 * (203 * (S * S)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]; norm_num
    rw [h1, h2, h3, h4, h5]; ring
  linarith

/-- **Pure-`ℤ` Global `M₊ ⪰ 0` & Kernel-Lift Theorem (`vᵀ M₊ v = 0 ⇔ M₊ v = 0` on ALL `99` vertices).** -/
theorem conway99_mplus_psd_and_kernel_lift_int (hG : IsConway99 G) (f : V → ℤ) :
    let S : ℤ := ∑ x : V, f x
    0 ≤ 11 * (4 * (∑ v : V, f v * f v) + ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u) -
        2 * (S * S) ∧
    (11 * (4 * (∑ v : V, f v * f v) + ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u) -
        2 * (S * S) = 0 ↔
      ∀ v : V, 11 * (4 * f v + ∑ u ∈ G.neighborFinset v, f u) = 2 * S) := by
  intro S
  have hid := conway99_mplus_sum_sq_identity_int hG f
  have hnn : 0 ≤ ∑ v : V, (11 * (4 * f v + ∑ u ∈ G.neighborFinset v, f u) - 2 * S) *
                          (11 * (4 * f v + ∑ u ∈ G.neighborFinset v, f u) - 2 * S) :=
    Finset.sum_nonneg fun v _ => mul_self_nonneg _
  refine ⟨by linarith, ⟨fun h0 v => ?_, fun hall => ?_⟩⟩
  · have hsum0 : ∑ w : V, (11 * (4 * f w + ∑ u ∈ G.neighborFinset w, f u) - 2 * S) *
                          (11 * (4 * f w + ∑ u ∈ G.neighborFinset w, f u) - 2 * S) = 0 := by
      linarith
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => mul_self_nonneg _)).mp hsum0 v
      (Finset.mem_univ v)
    have hsub0 := mul_self_eq_zero.mp hsq0
    linarith
  · have hsum0 : ∑ w : V, (11 * (4 * f w + ∑ u ∈ G.neighborFinset w, f u) - 2 * S) *
                          (11 * (4 * f w + ∑ u ∈ G.neighborFinset w, f u) - 2 * S) = 0 :=
      Finset.sum_eq_zero fun w _ => by rw [hall w]; ring
    linarith

end GlobalKernelLift

/-! ### Section 3: Exact Universal `λ = 3` Edge Eigenvector `v_{p,q}` & `g8[915]` `S₃₉` Corollary -/

section EdgeEigenvector

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exclusive neighborhood `X = N(p) \ (N(q) ∪ {q})` of `p` relative to an adjacent vertex `q`. -/
def edgeExclNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (p q : V) : Finset V :=
  (G.neighborFinset p \ G.neighborFinset q).erase q

/-- Exact `26`-support `λ = 3` edge eigenvector `v_{p,q} = 3(e_p - e_q) + 1_X - 1_Y` for any
adjacent pair `p ~ q` in Conway-99. -/
def edgeEigenVec (G : SimpleGraph V) [DecidableRel G.Adj] (p q : V) (w : V) : ℤ :=
  (if w = p then 3 else 0) - (if w = q then 3 else 0) +
  (if w ∈ edgeExclNbhd G p q then 1 else 0) - (if w ∈ edgeExclNbhd G q p then 1 else 0)

/-- **Universal `λ = 3` Edge Eigenvector & Global `99`-Vertex Equality Theorem:**
For ANY adjacent pair `p ~ q` in ANY Conway-99 graph `G`, letting `X = edgeExclNbhd G p q`,
`Y = edgeExclNbhd G q p`, and `v = edgeEigenVec G p q`:
1. `|X| = 12`, `|Y| = 12`, `Disjoint X Y`, `p, q ∉ X ∪ Y` (`|supp(v)| = 26`);
2. `∑ v = 0`, `∑ v² = 42`, and `3 ∑ v² = ∑_{w ~ u} v_w v_u` (`= 126`, i.e. `vᵀ (3I - A) v = 0`);
3. **Global `λ = 3` eigenvector equation on ALL `99` vertices (`M₋ v = 0`):**
   `∀ w : V, 3 * v w = ∑ u ∈ G.neighborFinset w, v u`;
4. **Explicit degree-difference law on ALL `99` vertices:**
   `∀ w : V, ((G.neighborFinset w ∩ X).card : ℤ) - ((G.neighborFinset w ∩ Y).card : ℤ) = 3 * (v w - (if G.Adj w p then 1 else 0) + (if G.Adj w q then 1 else 0))`;
5. **Global zero-support equality (`73` vertices, including all `w` non-adjacent to both `p` and `q`):**
   `∀ w : V, w ≠ p → w ≠ q → w ∉ X → w ∉ Y → (G.neighborFinset w ∩ X).card = (G.neighborFinset w ∩ Y).card`. -/
theorem conway99_edgeEigenVec_props (hG : IsConway99 G) {p q : V} (hpq : G.Adj p q) :
    let X := edgeExclNbhd G p q
    let Y := edgeExclNbhd G q p
    let v := edgeEigenVec G p q
    X.card = 12 ∧ Y.card = 12 ∧ Disjoint X Y ∧
    p ∉ X ∧ q ∉ X ∧ p ∉ Y ∧ q ∉ Y ∧
    (∑ w : V, v w = 0) ∧
    (∑ w : V, v w * v w = 42) ∧
    (3 * (∑ w : V, v w * v w) = ∑ w : V, ∑ u ∈ G.neighborFinset w, v w * v u) ∧
    (∀ w : V, 3 * v w = ∑ u ∈ G.neighborFinset w, v u) ∧
    (∀ w : V, ((G.neighborFinset w ∩ X).card : ℤ) - ((G.neighborFinset w ∩ Y).card : ℤ) =
      3 * (v w - (if G.Adj w p then 1 else 0) + (if G.Adj w q then 1 else 0))) ∧
    (∀ w : V, w ≠ p → w ≠ q → w ∉ X → w ∉ Y →
      (G.neighborFinset w ∩ X).card = (G.neighborFinset w ∩ Y).card) := by
  intro X Y v
  have hpq_ne : p ≠ q := G.ne_of_adj hpq
  -- Cardinalities and disjointness of `{p, q, X, Y}`
  have hcard_excl : ∀ a b : V, G.Adj a b → (edgeExclNbhd G a b).card = 12 := by
    intro a b hab
    have hsp := Finset.card_sdiff_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
    rw [hG.srg.deg a, hG.srg.adj_common hab] at hsp
    have hb_in : b ∈ G.neighborFinset a \ G.neighborFinset b :=
      Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hab,
        fun h => G.loopless.irrefl b ((SimpleGraph.mem_neighborFinset G _ _).mp h)⟩
    have her := Finset.card_erase_add_one hb_in
    dsimp only [edgeExclNbhd]; omega
  have hX12 : X.card = 12 := hcard_excl p q hpq
  have hY12 : Y.card = 12 := hcard_excl q p hpq.symm
  have hdisjXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro w hwX hwY
    have h1 := Finset.mem_sdiff.mp (Finset.mem_erase.mp hwX).2
    have h2 := Finset.mem_sdiff.mp (Finset.mem_erase.mp hwY).2
    exact h1.2 h2.1
  have hpX : p ∉ X := fun h =>
    G.loopless.irrefl p ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).1)
  have hqX : q ∉ X := Finset.notMem_erase q _
  have hpY : p ∉ Y := Finset.notMem_erase p _
  have hqY : q ∉ Y := fun h =>
    G.loopless.irrefl q ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).1)
  -- Pointwise evaluations of `v`
  have hv_p : v p = 3 := by
    dsimp only [v, edgeEigenVec]
    simp [hpq_ne, show p ∉ edgeExclNbhd G p q from hpX, show p ∉ edgeExclNbhd G q p from hpY]
  have hv_q : v q = -3 := by
    dsimp only [v, edgeEigenVec]
    simp [hpq_ne.symm, show q ∉ edgeExclNbhd G p q from hqX, show q ∉ edgeExclNbhd G q p from hqY]
  have hv_X : ∀ x ∈ X, v x = 1 := by
    intro x hx
    have hxp : x ≠ p := fun h => hpX (h ▸ hx)
    have hxq : x ≠ q := fun h => hqX (h ▸ hx)
    have hxY : x ∉ Y := Finset.disjoint_left.mp hdisjXY hx
    dsimp only [v, edgeEigenVec]
    simp [hxp, hxq, show x ∈ edgeExclNbhd G p q from hx, show x ∉ edgeExclNbhd G q p from hxY]
  have hv_Y : ∀ y ∈ Y, v y = -1 := by
    intro y hy
    have hyp : y ≠ p := fun h => hpY (h ▸ hy)
    have hyq : y ≠ q := fun h => hqY (h ▸ hy)
    have hyX : y ∉ X := Finset.disjoint_right.mp hdisjXY hy
    dsimp only [v, edgeEigenVec]
    simp [hyp, hyq, show y ∈ edgeExclNbhd G q p from hy, show y ∉ edgeExclNbhd G p q from hyX]
  -- Helper: split `∑ u ∈ S, v u` cleanly
  have hsum_v : ∀ S : Finset V,
      ∑ u ∈ S, v u =
        (if p ∈ S then (3 : ℤ) else 0) - (if q ∈ S then (3 : ℤ) else 0) +
        ((S ∩ X).card : ℤ) - ((S ∩ Y).card : ℤ) := by
    intro S
    dsimp only [v, edgeEigenVec]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hp_s : (∑ u ∈ S, if u = p then (3 : ℤ) else 0) = if p ∈ S then 3 else 0 := by
      rw [Finset.sum_ite_eq']
    have hq_s : (∑ u ∈ S, if u = q then (3 : ℤ) else 0) = if q ∈ S then 3 else 0 := by
      rw [Finset.sum_ite_eq']
    have hX_s : (∑ u ∈ S, if u ∈ edgeExclNbhd G p q then (1 : ℤ) else 0) = ((S ∩ X).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    have hY_s : (∑ u ∈ S, if u ∈ edgeExclNbhd G q p then (1 : ℤ) else 0) = ((S ∩ Y).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    rw [hp_s, hq_s, hX_s, hY_s]
  have hv_sum : ∑ w : V, v w = 0 := by
    rw [hsum_v Finset.univ]
    simp [hX12, hY12]
  have hsupp_eq : Finset.univ.filter (fun w : V => v w ≠ 0) = insert p (insert q (X ∪ Y)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
    constructor
    · intro hne
      by_cases hwp : w = p
      · exact Or.inl hwp
      · by_cases hwq : w = q
        · exact Or.inr (Or.inl hwq)
        · by_cases hwX : w ∈ X
          · exact Or.inr (Or.inr (Or.inl hwX))
          · by_cases hwY : w ∈ Y
            · exact Or.inr (Or.inr (Or.inr hwY))
            · exfalso; apply hne; dsimp only [v, edgeEigenVec]
              simp [hwp, hwq, show w ∉ edgeExclNbhd G p q from hwX, show w ∉ edgeExclNbhd G q p from hwY]
    · rintro (rfl | rfl | hwX | hwY)
      · rw [hv_p]; norm_num
      · rw [hv_q]; norm_num
      · rw [hv_X w hwX]; norm_num
      · rw [hv_Y w hwY]; norm_num
  have hsum_supp : ∀ g : V → ℤ, (∀ w : V, v w = 0 → g w = 0) →
      ∑ w : V, g w = g p + g q + (∑ x ∈ X, g x) + (∑ y ∈ Y, g y) := by
    intro g hg0
    rw [← Finset.sum_filter_of_ne (p := fun w : V => v w ≠ 0) (fun w _ h => fun h0 => h (hg0 w h0)),
      hsupp_eq,
      Finset.sum_insert (by simp [hpq_ne, hpX, hpY]),
      Finset.sum_insert (by simp [hqX, hqY]),
      Finset.sum_union hdisjXY]
    ring
  have hv_sq : ∑ w : V, v w * v w = 42 := by
    have hXsq : ∑ x ∈ X, v x * v x = 12 := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [hv_X x hx]), Finset.sum_const, nsmul_eq_mul, hX12]
      norm_num
    have hYsq : ∑ y ∈ Y, v y * v y = 12 := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [hv_Y y hy]), Finset.sum_const, nsmul_eq_mul, hY12]
      norm_num
    rw [hsum_supp (fun w => v w * v w) (fun w h => by rw [h, zero_mul]),
      hv_p, hv_q, hXsq, hYsq]
    norm_num
  -- Degree identities of `X, Y` inside `{p, q, X, Y}` (using ONLY `λ = 1, μ = 2`!)
  -- Let `r` be the unique common neighbor of `p ~ q`
  obtain ⟨r, hr_mem⟩ := Finset.card_pos.mp (by rw [hG.srg.adj_common hpq]; omega :
    0 < (G.neighborFinset p ∩ G.neighborFinset q).card)
  have hr_eq : G.neighborFinset p ∩ G.neighborFinset q = {r} :=
    (Finset.eq_singleton_iff_unique_mem.mpr ⟨hr_mem, fun z hz =>
      Finset.card_le_one.mp (by rw [hG.srg.adj_common hpq]) z hz r hr_mem⟩)
  have hrp : G.Adj p r := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hr_mem).1
  have hrq : G.Adj q r := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hr_mem).2
  -- Every `x ∈ X` has exact `1` neighbor in `X` and `1` neighbor in `Y` (and symmetrically for `y ∈ Y`)
  have hnb_excl : ∀ a b : V, G.Adj a b → ∀ x ∈ edgeExclNbhd G a b,
      (G.neighborFinset x ∩ edgeExclNbhd G a b).card = 1 ∧
      (G.neighborFinset x ∩ edgeExclNbhd G b a).card = 1 := by
    intro a b hab x hx
    have hx_sd := Finset.mem_sdiff.mp (Finset.mem_erase.mp hx).2
    have hax : G.Adj a x := (SimpleGraph.mem_neighborFinset G _ _).mp hx_sd.1
    have hbx_na : ¬ G.Adj b x := fun h => hx_sd.2 ((SimpleGraph.mem_neighborFinset G _ _).mpr h)
    have hxb_ne : x ≠ b := (Finset.mem_erase.mp hx).1
    obtain ⟨t, ht_mem⟩ := Finset.card_pos.mp (by rw [hG.srg.adj_common hab]; omega :
      0 < (G.neighborFinset a ∩ G.neighborFinset b).card)
    have ht_eq : G.neighborFinset a ∩ G.neighborFinset b = {t} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨ht_mem, fun z hz =>
        Finset.card_le_one.mp (by rw [hG.srg.adj_common hab]) z hz t ht_mem⟩
    have hat : G.Adj a t := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp ht_mem).1
    have hbt : G.Adj b t := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp ht_mem).2
    -- `x` is NOT adjacent to `t` (otherwise `a ~ t` shares both `b` and `x`, contradicting `λ = 1`)
    have hxt_na : ¬ G.Adj x t := by
      intro hxt
      have hb_in : b ∈ G.neighborFinset a ∩ G.neighborFinset t :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hab,
          (SimpleGraph.mem_neighborFinset G _ _).mpr hbt.symm⟩
      have hx_in : x ∈ G.neighborFinset a ∩ G.neighborFinset t :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hax,
          (SimpleGraph.mem_neighborFinset G _ _).mpr hxt.symm⟩
      exact hxb_ne (Finset.card_le_one.mp (by rw [hG.srg.adj_common hat]) x hx_in b hb_in)
    -- 1. `N(x) ∩ edgeExclNbhd G a b = N(x) ∩ N(a)` (size `λ = 1`)
    have hXX : G.neighborFinset x ∩ edgeExclNbhd G a b = G.neighborFinset x ∩ G.neighborFinset a := by
      ext z
      simp only [edgeExclNbhd, Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hxz, _, haz, _⟩; exact ⟨hxz, haz⟩
      · rintro ⟨hxz, haz⟩
        refine ⟨hxz, ?_, haz, ?_⟩
        · rintro rfl; exact hbx_na hxz.symm
        · intro hbz
          have hz_in : z ∈ G.neighborFinset a ∩ G.neighborFinset b :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr haz,
              (SimpleGraph.mem_neighborFinset G _ _).mpr hbz⟩
          rw [ht_eq, Finset.mem_singleton] at hz_in
          subst hz_in; exact hxt_na hxz
    -- 2. `N(x) ∩ N(b) = insert a (N(x) ∩ edgeExclNbhd G b a)` (size `μ = 2`, so `|N(x) ∩ Y| = 1`)
    have hXY : G.neighborFinset x ∩ G.neighborFinset b =
        insert a (G.neighborFinset x ∩ edgeExclNbhd G b a) := by
      ext z
      simp only [edgeExclNbhd, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hxz, hbz⟩
        by_cases hza : z = a
        · exact Or.inl hza
        · refine Or.inr ⟨hxz, hza, hbz, ?_⟩
          intro haz
          have hz_in : z ∈ G.neighborFinset a ∩ G.neighborFinset b :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr haz,
              (SimpleGraph.mem_neighborFinset G _ _).mpr hbz⟩
          rw [ht_eq, Finset.mem_singleton] at hz_in
          subst hz_in; exact hxt_na hxz
      · rintro (rfl | ⟨hxz, _, hbz, _⟩)
        · exact ⟨hax.symm, hab.symm⟩
        · exact ⟨hxz, hbz⟩
    have ha_not : a ∉ G.neighborFinset x ∩ edgeExclNbhd G b a :=
      fun h => Finset.notMem_erase a _ (Finset.mem_inter.mp h).2
    have h1 : (G.neighborFinset x ∩ edgeExclNbhd G a b).card = 1 := by
      rw [hXX, hG.srg.adj_common hax.symm]
    have h2 : (G.neighborFinset x ∩ edgeExclNbhd G b a).card = 1 := by
      have hc := hG.srg.nonadj_common hxb_ne (fun h => hbx_na h.symm)
      rw [hXY, Finset.card_insert_of_notMem ha_not] at hc; omega
    exact ⟨h1, h2⟩
  -- Compute `∑ u ∈ N(w), v u` for `w ∈ {p, q} ∪ X ∪ Y`!
  have hAv_p : ∑ u ∈ G.neighborFinset p, v u = 9 := by
    rw [hsum_v (G.neighborFinset p)]
    have hp_not : p ∉ G.neighborFinset p := by simp [SimpleGraph.mem_neighborFinset]
    have hq_in : q ∈ G.neighborFinset p := (SimpleGraph.mem_neighborFinset G _ _).mpr hpq
    have hX_sub : G.neighborFinset p ∩ X = X :=
      Finset.inter_eq_right.mpr (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hx).2).1)
    have hY_emp : G.neighborFinset p ∩ Y = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
        (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_inter.mp hy).2).2).2 (Finset.mem_inter.mp hy).1
    simp only [hp_not, hq_in, ↓reduceIte, hX_sub, hY_emp, hX12, Finset.card_empty]; norm_num
  have hAv_q : ∑ u ∈ G.neighborFinset q, v u = -9 := by
    rw [hsum_v (G.neighborFinset q)]
    have hp_in : p ∈ G.neighborFinset q := (SimpleGraph.mem_neighborFinset G _ _).mpr hpq.symm
    have hq_not : q ∉ G.neighborFinset q := by simp [SimpleGraph.mem_neighborFinset]
    have hY_sub : G.neighborFinset q ∩ Y = Y :=
      Finset.inter_eq_right.mpr (fun y hy => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hy).2).1)
    have hX_emp : G.neighborFinset q ∩ X = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
        (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_inter.mp hx).2).2).2 (Finset.mem_inter.mp hx).1
    simp only [hp_in, hq_not, ↓reduceIte, hX_emp, hY_sub, hY12, Finset.card_empty]; norm_num
  have hAv_X : ∀ x ∈ X, ∑ u ∈ G.neighborFinset x, v u = 3 := by
    intro x hx
    rw [hsum_v (G.neighborFinset x)]
    have hsd := Finset.mem_sdiff.mp (Finset.mem_erase.mp hx).2
    have hp_in : p ∈ G.neighborFinset x :=
      (SimpleGraph.mem_neighborFinset G _ _).mpr ((SimpleGraph.mem_neighborFinset G _ _).mp hsd.1).symm
    have hq_not : q ∉ G.neighborFinset x := fun h =>
      hsd.2 ((SimpleGraph.mem_neighborFinset G _ _).mpr ((SimpleGraph.mem_neighborFinset G _ _).mp h).symm)
    obtain ⟨h1, h2⟩ := hnb_excl p q hpq x hx
    change (if p ∈ G.neighborFinset x then (3 : ℤ) else 0) - (if q ∈ G.neighborFinset x then 3 else 0) +
      ((G.neighborFinset x ∩ edgeExclNbhd G p q).card : ℤ) -
      ((G.neighborFinset x ∩ edgeExclNbhd G q p).card : ℤ) = 3
    simp only [hp_in, hq_not, ↓reduceIte, h1, h2]; norm_num
  have hAv_Y : ∀ y ∈ Y, ∑ u ∈ G.neighborFinset y, v u = -3 := by
    intro y hy
    rw [hsum_v (G.neighborFinset y)]
    have hsd := Finset.mem_sdiff.mp (Finset.mem_erase.mp hy).2
    have hq_in : q ∈ G.neighborFinset y :=
      (SimpleGraph.mem_neighborFinset G _ _).mpr ((SimpleGraph.mem_neighborFinset G _ _).mp hsd.1).symm
    have hp_not : p ∉ G.neighborFinset y := fun h =>
      hsd.2 ((SimpleGraph.mem_neighborFinset G _ _).mpr ((SimpleGraph.mem_neighborFinset G _ _).mp h).symm)
    obtain ⟨h1, h2⟩ := hnb_excl q p hpq.symm y hy
    change (if p ∈ G.neighborFinset y then (3 : ℤ) else 0) - (if q ∈ G.neighborFinset y then 3 else 0) +
      ((G.neighborFinset y ∩ edgeExclNbhd G p q).card : ℤ) -
      ((G.neighborFinset y ∩ edgeExclNbhd G q p).card : ℤ) = -3
    simp only [hp_not, hq_in, ↓reduceIte, h2, h1]; norm_num
  -- Hence `∑_{w ~ u} v_w v_u = 126 = 3 * 42`!
  have hv_quad : 3 * (∑ w : V, v w * v w) = ∑ w : V, ∑ u ∈ G.neighborFinset w, v w * v u := by
    have hfactor : ∑ w : V, ∑ u ∈ G.neighborFinset w, v w * v u =
        ∑ w : V, v w * ∑ u ∈ G.neighborFinset w, v u :=
      Finset.sum_congr rfl fun w _ => (Finset.mul_sum ..).symm
    have hXq : ∑ x ∈ X, v x * ∑ u ∈ G.neighborFinset x, v u = 36 := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [hv_X x hx, hAv_X x hx]),
        Finset.sum_const, nsmul_eq_mul, hX12]; norm_num
    have hYq : ∑ y ∈ Y, v y * ∑ u ∈ G.neighborFinset y, v u = 36 := by
      rw [Finset.sum_congr rfl (fun y hy => by rw [hv_Y y hy, hAv_Y y hy]),
        Finset.sum_const, nsmul_eq_mul, hY12]; norm_num
    rw [hfactor, hsum_supp (fun w => v w * ∑ u ∈ G.neighborFinset w, v u)
      (fun w h => by rw [h, zero_mul]),
      hv_p, hv_q, hAv_p, hAv_q, hXq, hYq, hv_sq]
    norm_num
  -- Lift via `conway99_mminus_psd_and_kernel_lift_int` to ALL `99` vertices!
  have hglobal : ∀ w : V, 3 * v w = ∑ u ∈ G.neighborFinset w, v u :=
    ((conway99_mminus_psd_and_kernel_lift_int hG v).2.2 hv_sum).mp hv_quad
  have hdiff_all : ∀ w : V,
      ((G.neighborFinset w ∩ X).card : ℤ) - ((G.neighborFinset w ∩ Y).card : ℤ) =
        3 * (v w - (if G.Adj w p then 1 else 0) + (if G.Adj w q then 1 else 0)) := by
    intro w
    have hgw := hglobal w
    rw [hsum_v (G.neighborFinset w)] at hgw
    simp only [SimpleGraph.mem_neighborFinset] at hgw
    split_ifs at hgw ⊢ <;> linarith
  have hout : ∀ w : V, w ≠ p → w ≠ q → w ∉ X → w ∉ Y →
      (G.neighborFinset w ∩ X).card = (G.neighborFinset w ∩ Y).card := by
    intro w hwp hwq hwX hwY
    have hvw : v w = 0 := by
      dsimp only [v, edgeEigenVec]
      simp [hwp, hwq, show w ∉ edgeExclNbhd G p q from hwX, show w ∉ edgeExclNbhd G q p from hwY]
    have hdw := hdiff_all w
    rw [hvw] at hdw
    -- Any `w ∉ {p, q} ∪ X ∪ Y` satisfies `G.Adj w p ↔ G.Adj w q`!
    have hiff_adj : G.Adj w p ↔ G.Adj w q := by
      constructor
      · intro hwp_adj
        by_contra hwq_na
        exact hwX (Finset.mem_erase.mpr ⟨hwq, Finset.mem_sdiff.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwp_adj.symm,
           fun h => hwq_na ((SimpleGraph.mem_neighborFinset G _ _).mp h).symm⟩⟩)
      · intro hwq_adj
        by_contra hwp_na
        exact hwY (Finset.mem_erase.mpr ⟨hwp, Finset.mem_sdiff.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwq_adj.symm,
           fun h => hwp_na ((SimpleGraph.mem_neighborFinset G _ _).mp h).symm⟩⟩)
    by_cases hadj : G.Adj w p
    · have hadjq : G.Adj w q := hiff_adj.mp hadj
      simp only [hadj, hadjq, ↓reduceIte] at hdw
      omega
    · have hadjq : ¬ G.Adj w q := fun h => hadj (hiff_adj.mpr h)
      simp only [hadj, hadjq, ↓reduceIte] at hdw
      omega
  exact ⟨hX12, hY12, hdisjXY, hpX, hqX, hpY, hqY, hv_sum, hv_sq, hv_quad, hglobal, hdiff_all, hout⟩

/-- **`g8[915]` `39`-Vertex `S₃₉` Specialization of `v_{p*,q*}`:**
Under strictly local no-`L₂(3)` on `H ≅ g8[915]`, let `{p*, q*}` be the unique `P`-edge and
`S₃₉ := H ∪ P ∪ W₀ ∪ S(p*) ∪ S(q*)`. Then:
1. `|S₃₉| = 39`;
2. `v_{p*,q*}` is supported strictly on `26` vertices of `S₃₉` (`N(p*) ∪ N(q*) ⊆ S₃₉`) and lies in
   `ker(M₋|_{39})`;
3. Every one of the `60` vertices `w ∉ S₃₉` is non-adjacent to both `p*` and `q*` and satisfies the
   exact zero-computer equality **`|N(w) ∩ X| = |N(w) ∩ Y|`**! -/
theorem conway99_g8915_s39_edgeEigenVec (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    {p q : V} (hp : p ∈ g8915PSet H e) (hq : q ∈ g8915PSet H e) (hpq : G.Adj p q) :
    let S39 : Finset V := H ∪ g8915PSet H e ∪ attachClass H e ∅ ∪ g8915S G H e p ∪ g8915S G H e q
    let X := edgeExclNbhd G p q
    let Y := edgeExclNbhd G q p
    let v := edgeEigenVec G p q
    S39.card = 39 ∧
    (∀ w : V, v w ≠ 0 → w ∈ S39) ∧
    (∀ w ∈ S39, 3 * v w = ∑ u ∈ G.neighborFinset w ∩ S39, v u) ∧
    (∀ w : V, w ∉ S39 →
      ¬ G.Adj w p ∧ ¬ G.Adj w q ∧ (G.neighborFinset w ∩ X).card = (G.neighborFinset w ∩ Y).card) := by
  intro S39 X Y v
  have hP1 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).2
  have hle2 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).1
  obtain ⟨_, _, _, _, _, _, p₀, hp₀, q₀, hq₀, hp₀q₀, huniqP⟩ :=
    conway99_g8915_unique_p_edge_of_no_local_l23 hG e hNoLocalL23
  -- Helper: `|H| = 8`, `|P| = 6`, `|W₀| = 13`, and `{H, P, W₀, D₃∪D₄}` partition `V`
  have hH_card : H.card = 8 := by
    have h1 := Fintype.card_congr e.toEquiv
    simp [Fintype.card_coe] at h1; exact h1.symm
  have hW0_card : (attachClass H e ∅).card = 13 := hP1.1
  have hcard_att : ∀ w : V, (attachSet e w).card = (G.neighborFinset w ∩ H).card := by
    intro w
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
  -- Every vertex lies in `H ∪ P ∪ W₀ ∪ D₃∪D₄`
  have hmem_part : ∀ w : V, w ∈ H ∨ w ∈ g8915PSet H e ∨ w ∈ attachClass H e ∅ ∨ w ∈ g8915D34 H e := by
    intro w
    by_cases hwH : w ∈ H
    · exact Or.inl hwH
    · have h2 : (attachSet e w).card ≤ 2 := by rw [hcard_att]; exact hle2 w hwH
      have hwOut : w ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwH⟩
      interval_cases hc : (attachSet e w).card
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hwOut, Finset.card_eq_zero.mp hc⟩)))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hwOut, hc⟩)))
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hwOut, hc⟩))
  -- Exact degree of `p` and `q` in `P` is `1` (by uniqueness of the `P`-edge)
  have hdegP_one : ∀ a b : V, a ∈ g8915PSet H e → b ∈ g8915PSet H e → G.Adj a b →
      (G.neighborFinset a ∩ g8915PSet H e).card = 1 := by
    intro a b ha hb hab
    have hab_eq : (a = p₀ ∧ b = q₀) ∨ (a = q₀ ∧ b = p₀) := (huniqP a ha b hb).mp hab
    have heq : G.neighborFinset a ∩ g8915PSet H e = {b} := by
      ext z
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨haz, hzP⟩
        have h' := (huniqP a ha z hzP).mp haz
        rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases h' with ⟨_, rfl⟩ | ⟨hpq_eq, _⟩
          · rfl
          · exact (G.ne_of_adj hp₀q₀ hpq_eq).elim
        · rcases h' with ⟨hqp_eq, _⟩ | ⟨_, rfl⟩
          · exact (G.ne_of_adj hp₀q₀ hqp_eq.symm).elim
          · rfl
      · rintro rfl; exact ⟨hab, hb⟩
    rw [heq, Finset.card_singleton]
  have hdegP_p : (G.neighborFinset p ∩ g8915PSet H e).card = 1 := hdegP_one p q hp hq hpq
  have hdegP_q : (G.neighborFinset q ∩ g8915PSet H e).card = 1 := hdegP_one q p hq hp hpq.symm
  -- `|S(p)| = |S(q)| = 6` and `Disjoint (S(p)) (S(q))`
  have hcard_S : ∀ a : V, a ∈ g8915PSet H e → (G.neighborFinset a ∩ g8915PSet H e).card = 1 →
      (g8915S G H e a).card = 6 := by
    intro a ha hda1
    have haH : (G.neighborFinset a ∩ H).card = 2 := by
      rw [← hcard_att]; exact (Finset.mem_filter.mp ha).2
    have haW0 : (G.neighborFinset a ∩ attachClass H e ∅).card = 5 := by
      rw [conway99_g8915_p_w0_deg_of_no_local_l23 hG e hNoLocalL23 ha, hda1]
    -- Partition `N(a)` into `H, P, W₀, D₃∪D₄`
    have hcov : G.neighborFinset a =
        (G.neighborFinset a ∩ H) ∪ (G.neighborFinset a ∩ g8915PSet H e) ∪
        (G.neighborFinset a ∩ attachClass H e ∅) ∪ g8915S G H e a := by
      ext w
      simp only [g8915S, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hw
        rcases hmem_part w with h | h | h | h
        · exact Or.inl (Or.inl (Or.inl ⟨hw, h⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hw, h⟩))
        · exact Or.inl (Or.inr ⟨hw, h⟩)
        · exact Or.inr ⟨hw, h⟩
      · rintro (((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
    have hd1 : Disjoint (G.neighborFinset a ∩ H) (G.neighborFinset a ∩ g8915PSet H e) :=
      Finset.disjoint_left.mpr fun w h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).1).2 (Finset.mem_inter.mp h1).2
    have hd2 : Disjoint ((G.neighborFinset a ∩ H) ∪ (G.neighborFinset a ∩ g8915PSet H e))
        (G.neighborFinset a ∩ attachClass H e ∅) :=
      Finset.disjoint_left.mpr fun w h1 h2 => by
        have hwW := Finset.mem_filter.mp (Finset.mem_inter.mp h2).2
        rcases Finset.mem_union.mp h1 with hH | hP
        · exact (Finset.mem_sdiff.mp hwW.1).2 (Finset.mem_inter.mp hH).2
        · have hc2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hP).2).2
          rw [hwW.2, Finset.card_empty] at hc2; omega
    have hd3 : Disjoint ((G.neighborFinset a ∩ H) ∪ (G.neighborFinset a ∩ g8915PSet H e) ∪
        (G.neighborFinset a ∩ attachClass H e ∅)) (g8915S G H e a) :=
      Finset.disjoint_left.mpr fun w h1 h2 => by
        have hwD := Finset.mem_filter.mp (Finset.mem_inter.mp h2).2
        rcases Finset.mem_union.mp h1 with hHP | hW
        · rcases Finset.mem_union.mp hHP with hH | hP
          · exact (Finset.mem_sdiff.mp hwD.1).2 (Finset.mem_inter.mp hH).2
          · have hc2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hP).2).2; omega
        · have hw0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hW).2).2
          rw [hw0, Finset.card_empty] at hwD; omega
    have hdeg14 := hG.srg.deg a
    rw [hcov, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, haH, hda1, haW0] at hdeg14
    omega
  have hSp6 : (g8915S G H e p).card = 6 := hcard_S p hp hdegP_p
  have hSq6 : (g8915S G H e q).card = 6 := hcard_S q hq hdegP_q
  have hSpSq_disj : Disjoint (g8915S G H e p) (g8915S G H e q) := by
    have hemp := (conway99_g8915_p_cn_singletons_of_no_local_l23 hG e hNoLocalL23 hp).2
      hdegP_p q hq (G.ne_of_adj hpq).symm
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact Finset.notMem_empty w (hemp ▸ Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩,
       (Finset.mem_inter.mp h1).2⟩)
  -- `|P| = 6` from `hP1` (sum of the 6 rim-pair classes)
  have hP_card : (g8915PSet H e).card = 6 := by
    -- Reuse `hmem_part` partition of `V` with `|V| = 99`, `|H| = 8`, `|W₀| = 13`, `|D₃∪D₄| = 72`
    obtain ⟨hW0c, c3, c4, c6, c7, c0, c1, c2, c5, c01, c02, c12, c05, c15, c25, _, _, _, _⟩ := hP1
    have hD34_sub : g8915D34 H e =
        (Finset.univ : Finset (Fin 8)).biUnion (fun u => attachClass H e {u}) := by
      ext w
      simp only [g8915D34, attachClass, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hw, h1⟩; obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1; exact ⟨u, hw, hu⟩
      · rintro ⟨u, hw, hu⟩; exact ⟨hw, by rw [hu, Finset.card_singleton]⟩
    have hD34_card : (g8915D34 H e).card = 72 := by
      rw [hD34_sub, Finset.card_biUnion]
      · simp only [Fin.sum_univ_eight, c0, c1, c2, c3, c4, c5, c6, c7]
      · intro a _ b _ hab
        exact Finset.disjoint_left.mpr fun w h1 h2 => hab (Finset.singleton_injective
          ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hcovV : (Finset.univ : Finset V) = H ∪ g8915PSet H e ∪ attachClass H e ∅ ∪ g8915D34 H e := by
      ext w; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
      rcases hmem_part w with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hdHP : Disjoint H (g8915PSet H e) :=
      Finset.disjoint_left.mpr fun w hH hP => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).2 hH
    have hdHPW : Disjoint (H ∪ g8915PSet H e) (attachClass H e ∅) :=
      Finset.disjoint_left.mpr fun w h1 h2 => by
        have hwW := Finset.mem_filter.mp h2
        rcases Finset.mem_union.mp h1 with hH | hP
        · exact (Finset.mem_sdiff.mp hwW.1).2 hH
        · have hc2 := (Finset.mem_filter.mp hP).2; rw [hwW.2, Finset.card_empty] at hc2; omega
    have hdHPWD : Disjoint (H ∪ g8915PSet H e ∪ attachClass H e ∅) (g8915D34 H e) :=
      Finset.disjoint_left.mpr fun w h1 h2 => by
        have hwD := Finset.mem_filter.mp h2
        rcases Finset.mem_union.mp h1 with hHP | hW
        · rcases Finset.mem_union.mp hHP with hH | hP
          · exact (Finset.mem_sdiff.mp hwD.1).2 hH
          · have hc2 := (Finset.mem_filter.mp hP).2; omega
        · have hw0 := (Finset.mem_filter.mp hW).2; rw [hw0, Finset.card_empty] at hwD; omega
    have hV99 : (Finset.univ : Finset V).card = 99 := by rw [Finset.card_univ, hG.card_eq]
    rw [hcovV, Finset.card_union_of_disjoint hdHPWD, Finset.card_union_of_disjoint hdHPW,
      Finset.card_union_of_disjoint hdHP, hH_card, hW0_card, hD34_card] at hV99
    omega
  -- Exact cardinality `|S₃₉| = 39`
  have hS39_card : S39.card = 39 := by
    have hdHP : Disjoint H (g8915PSet H e) :=
      Finset.disjoint_left.mpr fun w hH hP => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).2 hH
    have hdHPW : Disjoint (H ∪ g8915PSet H e) (attachClass H e ∅) :=
      Finset.disjoint_left.mpr fun w h1 h2 => by
        have hwW := Finset.mem_filter.mp h2
        rcases Finset.mem_union.mp h1 with hH | hP
        · exact (Finset.mem_sdiff.mp hwW.1).2 hH
        · have hc2 := (Finset.mem_filter.mp hP).2; rw [hwW.2, Finset.card_empty] at hc2; omega
    have hd27D : Disjoint (H ∪ g8915PSet H e ∪ attachClass H e ∅) (g8915D34 H e) :=
      Finset.disjoint_left.mpr fun w h1 h2 => by
        have hwD := Finset.mem_filter.mp h2
        rcases Finset.mem_union.mp h1 with hHP | hW
        · rcases Finset.mem_union.mp hHP with hH | hP
          · exact (Finset.mem_sdiff.mp hwD.1).2 hH
          · have hc2 := (Finset.mem_filter.mp hP).2; omega
        · have hw0 := (Finset.mem_filter.mp hW).2; rw [hw0, Finset.card_empty] at hwD; omega
    have hd_Sp : Disjoint (H ∪ g8915PSet H e ∪ attachClass H e ∅) (g8915S G H e p) :=
      Disjoint.mono_right Finset.inter_subset_right hd27D
    have hd_Sq : Disjoint (H ∪ g8915PSet H e ∪ attachClass H e ∅ ∪ g8915S G H e p) (g8915S G H e q) :=
      Finset.disjoint_union_left.mpr ⟨Disjoint.mono_right Finset.inter_subset_right hd27D, hSpSq_disj⟩
    dsimp only [S39]
    rw [Finset.card_union_of_disjoint hd_Sq, Finset.card_union_of_disjoint hd_Sp,
      Finset.card_union_of_disjoint hdHPW, Finset.card_union_of_disjoint hdHP,
      hH_card, hP_card, hW0_card, hSp6, hSq6]
  -- `N(p) ⊆ S₃₉` and `N(q) ⊆ S₃₉`!
  have hNp_sub : G.neighborFinset p ⊆ S39 := by
    intro w hw
    dsimp only [S39]
    rcases hmem_part w with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, h⟩))
  have hNq_sub : G.neighborFinset q ⊆ S39 := by
    intro w hw
    dsimp only [S39]
    rcases hmem_part w with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, h⟩)
  have hp_in_S39 : p ∈ S39 :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hp)))
  have hq_in_S39 : q ∈ S39 :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hq)))
  have hX_sub : X ⊆ S39 := fun w hw => hNp_sub (Finset.mem_sdiff.mp (Finset.mem_erase.mp hw).2).1
  have hY_sub : Y ⊆ S39 := fun w hw => hNq_sub (Finset.mem_sdiff.mp (Finset.mem_erase.mp hw).2).1
  have hsupp : ∀ w : V, v w ≠ 0 → w ∈ S39 := by
    intro w hne
    by_cases hwp : w = p
    · exact hwp ▸ hp_in_S39
    · by_cases hwq : w = q
      · exact hwq ▸ hq_in_S39
      · by_cases hwX : w ∈ X
        · exact hX_sub hwX
        · by_cases hwY : w ∈ Y
          · exact hY_sub hwY
          · exfalso; apply hne; dsimp only [v, edgeEigenVec]
            simp [hwp, hwq, show w ∉ edgeExclNbhd G p q from hwX, show w ∉ edgeExclNbhd G q p from hwY]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hglobal, _, hout⟩ := conway99_edgeEigenVec_props hG hpq
  refine ⟨hS39_card, hsupp, fun w _ => ?_, fun w hw_not => ?_⟩
  · rw [hglobal w]
    refine (Finset.sum_subset Finset.inter_subset_left fun u _ hu_not => ?_).symm
    by_contra hne
    exact hu_not (Finset.mem_inter.mpr ⟨‹u ∈ G.neighborFinset w›, hsupp u hne⟩)
  · have hwp : w ≠ p := fun h => hw_not (h ▸ hp_in_S39)
    have hwq : w ≠ q := fun h => hw_not (h ▸ hq_in_S39)
    have hwX : w ∉ X := fun h => hw_not (hX_sub h)
    have hwY : w ∉ Y := fun h => hw_not (hY_sub h)
    have hna_p : ¬ G.Adj w p := fun h => hw_not (hNp_sub ((SimpleGraph.mem_neighborFinset G _ _).mpr h.symm))
    have hna_q : ¬ G.Adj w q := fun h => hw_not (hNq_sub ((SimpleGraph.mem_neighborFinset G _ _).mpr h.symm))
    exact ⟨hna_p, hna_q, hout w hwp hwq hwX hwY⟩

end EdgeEigenvector

/-! ### Section 4: Exact `27`-Vertex Kernel Vectors `u₂₇ ∈ ker(M₋|_{27})` & `u_g ∈ ker(G₂₇)` -/

section Kernel27

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The `4` rim vertices of `H ≅ g8[915]` (`e '' {0, 1, 2, 5}`). -/
def g8915HSetRim (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) : Finset V :=
  g8915Rim.image fun i => (e i).1

/-- The `4` core vertices of `H ≅ g8[915]` (`e '' {3, 4, 6, 7}`). -/
def g8915HSetCore (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) : Finset V :=
  g8915Core.image fun i => (e i).1

/-- The canonical `27`-vertex subgraph `S₂₇ = H ∪ P ∪ W₀` (`8 + 6 + 13 = 27`). -/
def g8915S27 (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) : Finset V :=
  H ∪ g8915PSet H e ∪ attachClass H e ∅

/-- Exact `27`-vertex kernel vector `u₂₇ = 6·1_RIM + 7·1_CORE + 1_P - 1_{W₀}` of `M₋|_{27}`
(and globally of `M₋` on all `99` vertices!). -/
def g8915KernelU27 (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) (v : V) : ℤ :=
  (if v ∈ g8915HSetRim H e then 6 else 0) +
  (if v ∈ g8915HSetCore H e then 7 else 0) +
  (if v ∈ g8915PSet H e then 1 else 0) -
  (if v ∈ attachClass H e ∅ then 1 else 0)

/-- Exact `27`-vertex kernel vector `u_g = 1_RIM + 2·1_CORE + 1_P - 1_{W₀}` (`= u₂₇ - 5·1_H`)
of `G₂₇` and `Mᵀ` (`M = A_{S₂₇, D₃∪D₄}`). -/
def g8915KernelUg (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) (v : V) : ℤ :=
  (if v ∈ g8915HSetRim H e then 1 else 0) +
  (if v ∈ g8915HSetCore H e then 2 else 0) +
  (if v ∈ g8915PSet H e then 1 else 0) -
  (if v ∈ attachClass H e ∅ then 1 else 0)

/-- **Exact `27`-Vertex Kernel Vector `u₂₇ ∈ ker(M₋|_{27})` & Global `M₋ u₂₇ = 0` Lift Theorem:**
Under strictly local no-`L₂(3)` on `H ≅ g8[915]` (NO global `#L₂(3) = 0`, NO symmetry, ZERO FP):
1. `|S₂₇| = 27`, `supp(u₂₇) ⊆ S₂₇`, and `∑ v : V, u₂₇ v = 45` (`= 9 * 5`);
2. `u₂₇ ∈ ker(M₋|_{27})`: `∀ v ∈ S₂₇, 3 * u₂₇ v - (∑ u ∈ G.neighborFinset v ∩ S₂₇, u₂₇ u) + 5 = 0`;
3. `u₂₇ᵀ (9 M₋) u₂₇ = 0`;
4. **Global `99`-vertex kernel (`M₋ u₂₇ = 0` via `conway99_mminus_psd_and_kernel_lift_int`):**
   `∀ v : V, 3 * u₂₇ v - (∑ u ∈ G.neighborFinset v, u₂₇ u) + 5 = 0`;
5. **Direct spectral recovery of the `72` outer `D₃ ∪ D₄` linear constraints:**
   `d_{W₀}(v) = 1 + d_P(v)` for all `v ∈ D₃`, and `d_{W₀}(v) = 2 + d_P(v)` for all `v ∈ D₄`. -/
theorem conway99_g8915_u27_kernel_global (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H)) :
    let S27 := g8915S27 H e
    let u := g8915KernelU27 H e
    S27.card = 27 ∧
    (∀ w ∉ S27, u w = 0) ∧
    (∑ v : V, u v = 45) ∧
    (∀ v ∈ S27, 3 * u v - (∑ w ∈ G.neighborFinset v ∩ S27, u w) + 5 = 0) ∧
    (9 * (3 * (∑ v : V, u v * u v) - ∑ v : V, ∑ w ∈ G.neighborFinset v, u v * u w) +
      (∑ v : V, u v) * (∑ v : V, u v) = 0) ∧
    (∀ v : V, 3 * u v - (∑ w ∈ G.neighborFinset v, u w) + 5 = 0) ∧
    (∀ v ∈ g8915D3 H e,
      (G.neighborFinset v ∩ attachClass H e ∅).card = 1 + (G.neighborFinset v ∩ g8915PSet H e).card) ∧
    (∀ v ∈ g8915D4 H e,
      (G.neighborFinset v ∩ attachClass H e ∅).card = 2 + (G.neighborFinset v ∩ g8915PSet H e).card) := by
  intro S27 u
  let HR := g8915HSetRim H e
  let HC := g8915HSetCore H e
  let P := g8915PSet H e
  let W0 := attachClass H e ∅
  have hP1 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).2
  have hle2 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).1
  obtain ⟨_, _, _, _, hW0_indep, hW0_p2, _⟩ :=
    conway99_g8915_unique_p_edge_of_no_local_l23 hG e hNoLocalL23
  -- Basic structural properties of `HR, HC, P, W0`
  have he_inj : Function.Injective (fun i : Fin 8 => (e i).1) :=
    fun _ _ h => e.injective (Subtype.ext h)
  have hHR_card : HR.card = 4 := by
    dsimp only [HR, g8915HSetRim]; rw [Finset.card_image_of_injective _ he_inj]; decide
  have hHC_card : HC.card = 4 := by
    dsimp only [HC, g8915HSetCore]; rw [Finset.card_image_of_injective _ he_inj]; decide
  have hHR_HC_disj : Disjoint HR HC := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp h2
    have hEq := he_inj hij
    exact (by decide : ∀ k : Fin 8, k ∈ g8915Rim → k ∉ g8915Core) j (hEq ▸ hi) hj
  have hH_eq : H = HR ∪ HC := by
    ext x
    simp only [HR, HC, g8915HSetRim, g8915HSetCore, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hxH
      let i := e.symm ⟨x, hxH⟩
      have hi_eq : (e i).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxH⟩)
      rcases (by decide : ∀ k : Fin 8, k ∈ g8915Rim ∨ k ∈ g8915Core) i with hr | hc
      · exact Or.inl ⟨i, hr, hi_eq⟩
      · exact Or.inr ⟨i, hc, hi_eq⟩
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact (e i).2
  have hH_card : H.card = 8 := by
    rw [hH_eq, Finset.card_union_of_disjoint hHR_HC_disj, hHR_card, hHC_card]
  have hW0_card : W0.card = 13 := hP1.1
  have hP_card : P.card = 6 := by
    obtain ⟨_, c3, c4, c6, c7, c0, c1, c2, c5, c01, c02, c12, c05, c15, c25, _, _, _, _⟩ := hP1
    let p6 : Fin 6 → Finset (Fin 8) := fun k =>
      match k.val with | 0 => {0,1} | 1 => {0,2} | 2 => {1,2} | 3 => {0,5} | 4 => {1,5} | _ => {2,5}
    have hp6_inj : Function.Injective p6 := by intro a b h; revert a b h; decide
    have hP_sub : P = (Finset.univ : Finset (Fin 6)).biUnion fun k => attachClass H e (p6 k) := by
      ext w
      simp only [P, g8915PSet, attachClass, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hwOut, h2⟩
        have hvalid := (Finset.mem_filter.mp (g8915_attachSet_mem_valid20 hG e
          (Finset.mem_sdiff.mp hwOut).2)).2
        obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp h2
        have hpair : ∀ x y : Fin 8, x ≠ y →
            ((g8915.neighborFinset x ∩ g8915.neighborFinset y).card + 1 ≤
              if g8915.Adj x y then 1 else 2) → ∃ k : Fin 6, ({x, y} : Finset (Fin 8)) = p6 k := by
          decide
        obtain ⟨k, hk⟩ := hpair a b hab
          (hvalid a (by rw [hEq]; simp) b (by rw [hEq]; simp) hab)
        exact ⟨k, hwOut, hEq.trans hk⟩
      · rintro ⟨k, hwOut, hEq⟩
        have hk2 : (p6 k).card = 2 := (by decide : ∀ j : Fin 6, (p6 j).card = 2) k
        exact ⟨hwOut, hEq.symm ▸ hk2⟩
    rw [hP_sub, Finset.card_biUnion]
    · rw [Fin.sum_univ_six]
      have hcards : (attachClass H e (p6 0)).card = 1 ∧ (attachClass H e (p6 1)).card = 1 ∧
          (attachClass H e (p6 2)).card = 1 ∧ (attachClass H e (p6 3)).card = 1 ∧
          (attachClass H e (p6 4)).card = 1 ∧ (attachClass H e (p6 5)).card = 1 :=
        ⟨c01, c02, c12, c05, c15, c25⟩
      rw [hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2.1, hcards.2.2.2.2.1, hcards.2.2.2.2.2]
    · intro a _ b _ hne
      exact Finset.disjoint_left.mpr fun w h1 h2 =>
        hne (hp6_inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  have hdHP : Disjoint H P :=
    Finset.disjoint_left.mpr fun w hH hP => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).2 hH
  have hdHPW : Disjoint (H ∪ P) W0 :=
    Finset.disjoint_left.mpr fun w h1 h2 => by
      have hwW := Finset.mem_filter.mp h2
      rcases Finset.mem_union.mp h1 with hH | hP
      · exact (Finset.mem_sdiff.mp hwW.1).2 hH
      · have hc2 := (Finset.mem_filter.mp hP).2; rw [hwW.2, Finset.card_empty] at hc2; omega
  have hS27_card : S27.card = 27 := by
    dsimp only [S27, g8915S27]
    rw [Finset.card_union_of_disjoint hdHPW, Finset.card_union_of_disjoint hdHP,
      hH_card, hP_card, hW0_card]
  have hsupp : ∀ w ∉ S27, u w = 0 := by
    intro w hw
    have hnotH : w ∉ H := fun h => hw (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hnotP : w ∉ P := fun h => hw (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hnotW : w ∉ W0 := fun h => hw (Finset.mem_union_right _ h)
    have hnotHR : w ∉ HR := fun h => hnotH (hH_eq ▸ Finset.mem_union_left _ h)
    have hnotHC : w ∉ HC := fun h => hnotH (hH_eq ▸ Finset.mem_union_right _ h)
    simp [u, g8915KernelU27, HR, HC, P, W0, hnotHR, hnotHC, hnotP, hnotW]
  -- Helper: evaluate `∑ w ∈ S, u w` in terms of cardinalities
  have hsum_u : ∀ S : Finset V,
      ∑ w ∈ S, u w =
        6 * ((S ∩ HR).card : ℤ) + 7 * ((S ∩ HC).card : ℤ) +
        ((S ∩ P).card : ℤ) - ((S ∩ W0).card : ℤ) := by
    intro S
    dsimp only [u, g8915KernelU27]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hterm : ∀ (T : Finset V) (c : ℤ),
        (∑ w ∈ S, if w ∈ T then c else 0) = c * ((S ∩ T).card : ℤ) := by
      intro T c
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl
    rw [hterm HR 6, hterm HC 7, hterm P 1, hterm W0 1, one_mul, one_mul]
  have hu_sum : ∑ v : V, u v = 45 := by
    rw [hsum_u Finset.univ]
    simp [hHR_card, hHC_card, hP_card, hW0_card]
  -- Pointwise evaluations of `u` on `HR, HC, P, W0`
  have hu_HR : ∀ v ∈ HR, u v = 6 := by
    intro v hv
    have hvH : v ∈ H := hH_eq ▸ Finset.mem_union_left _ hv
    have hnotHC : v ∉ HC := Finset.disjoint_left.mp hHR_HC_disj hv
    have hnotP : v ∉ P := Finset.disjoint_left.mp hdHP hvH
    have hnotW : v ∉ W0 := Finset.disjoint_left.mp hdHPW (Finset.mem_union_left _ hvH)
    simp [u, g8915KernelU27, HR, HC, P, W0, hv, hnotHC, hnotP, hnotW]
  have hu_HC : ∀ v ∈ HC, u v = 7 := by
    intro v hv
    have hvH : v ∈ H := hH_eq ▸ Finset.mem_union_right _ hv
    have hnotHR : v ∉ HR := Finset.disjoint_right.mp hHR_HC_disj hv
    have hnotP : v ∉ P := Finset.disjoint_left.mp hdHP hvH
    have hnotW : v ∉ W0 := Finset.disjoint_left.mp hdHPW (Finset.mem_union_left _ hvH)
    simp [u, g8915KernelU27, HR, HC, P, W0, hv, hnotHR, hnotP, hnotW]
  have hu_P : ∀ v ∈ P, u v = 1 := by
    intro v hv
    have hnotH : v ∉ H := Finset.disjoint_right.mp hdHP hv
    have hnotHR : v ∉ HR := fun h => hnotH (hH_eq ▸ Finset.mem_union_left _ h)
    have hnotHC : v ∉ HC := fun h => hnotH (hH_eq ▸ Finset.mem_union_right _ h)
    have hnotW : v ∉ W0 := Finset.disjoint_left.mp hdHPW (Finset.mem_union_right _ hv)
    simp [u, g8915KernelU27, HR, HC, P, W0, hv, hnotHR, hnotHC, hnotW]
  have hu_W0 : ∀ v ∈ W0, u v = -1 := by
    intro v hv
    have hnotH : v ∉ H := fun h => Finset.disjoint_right.mp hdHPW hv (Finset.mem_union_left _ h)
    have hnotHR : v ∉ HR := fun h => hnotH (hH_eq ▸ Finset.mem_union_left _ h)
    have hnotHC : v ∉ HC := fun h => hnotH (hH_eq ▸ Finset.mem_union_right _ h)
    have hnotP : v ∉ P := fun h => Finset.disjoint_right.mp hdHPW hv (Finset.mem_union_right _ h)
    simp [u, g8915KernelU27, HR, HC, P, W0, hv, hnotHR, hnotHC, hnotP]
  -- Helper: `∑ w ∈ G.neighborFinset v, u w = ∑ w ∈ G.neighborFinset v ∩ S27, u w`
  have hnb_S27 : ∀ v : V, ∑ w ∈ G.neighborFinset v ∩ S27, u w = ∑ w ∈ G.neighborFinset v, u w := by
    intro v
    refine Finset.sum_subset Finset.inter_subset_left fun w hw hnot => ?_
    exact hsupp w (fun hwS => hnot (Finset.mem_inter.mpr ⟨hw, hwS⟩))
  -- Verify `3 * u v - (∑ w ∈ N(v) ∩ S27, u w) + 5 = 0` on ALL `27` vertices `v ∈ S27`!
  have hker27 : ∀ v ∈ S27, 3 * u v - (∑ w ∈ G.neighborFinset v ∩ S27, u w) + 5 = 0 := by
    intro v hvS
    rw [hnb_S27 v, hsum_u (G.neighborFinset v)]
    have hHR_sub : ∀ i : Fin 8, (G.neighborFinset (e i).1 ∩ HR).card =
        (g8915.neighborFinset i ∩ g8915Rim).card := by
      intro i
      refine Finset.card_bij (fun x hx => e.symm ⟨x, hH_eq ▸ Finset.mem_union_left _ (Finset.mem_inter.mp hx).2⟩)
        ?_ (fun _ _ _ _ h => congrArg Subtype.val (e.symm.injective h)) ?_
      · intro x hx
        obtain ⟨hadj, hxR⟩ := Finset.mem_inter.mp hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxR
        refine Finset.mem_inter.mpr ⟨?_, by simpa using hj⟩
        rw [SimpleGraph.mem_neighborFinset] at hadj ⊢
        simpa using e.map_rel_iff.mp hadj
      · intro j hj
        obtain ⟨hadj, hjR⟩ := Finset.mem_inter.mp hj
        refine ⟨(e j).1, Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem _ hjR⟩, e.symm_apply_apply j⟩
        exact (SimpleGraph.mem_neighborFinset G _ _).mpr
          (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g8915 _ _).mp hadj))
    have hHC_sub : ∀ i : Fin 8, (G.neighborFinset (e i).1 ∩ HC).card =
        (g8915.neighborFinset i ∩ g8915Core).card := by
      intro i
      refine Finset.card_bij (fun x hx => e.symm ⟨x, hH_eq ▸ Finset.mem_union_right _ (Finset.mem_inter.mp hx).2⟩)
        ?_ (fun _ _ _ _ h => congrArg Subtype.val (e.symm.injective h)) ?_
      · intro x hx
        obtain ⟨hadj, hxC⟩ := Finset.mem_inter.mp hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxC
        refine Finset.mem_inter.mpr ⟨?_, by simpa using hj⟩
        rw [SimpleGraph.mem_neighborFinset] at hadj ⊢
        simpa using e.map_rel_iff.mp hadj
      · intro j hj
        obtain ⟨hadj, hjC⟩ := Finset.mem_inter.mp hj
        refine ⟨(e j).1, Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem _ hjC⟩, e.symm_apply_apply j⟩
        exact (SimpleGraph.mem_neighborFinset G _ _).mpr
          (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g8915 _ _).mp hadj))
    have hH_W0_zero : ∀ i : Fin 8, (G.neighborFinset (e i).1 ∩ W0).card = 0 := by
      intro i
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨hadj, hwW⟩ := Finset.mem_inter.mp hw
      have hi_mem : i ∈ attachSet e w :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((SimpleGraph.mem_neighborFinset G _ _).mp hadj).symm⟩
      rw [(Finset.mem_filter.mp hwW).2] at hi_mem
      exact Finset.notMem_empty i hi_mem
    have hH_P_deg : ∀ i : Fin 8, (G.neighborFinset (e i).1 ∩ P).card =
        if i ∈ g8915Rim then 3 else 0 := by
      intro i
      obtain ⟨_, _, _, _, _, _, _, _, _, c01, c02, c12, c05, c15, c25, _, _, _, _⟩ := hP1
      let p6 : Fin 6 → Finset (Fin 8) := fun k =>
        match k.val with | 0 => {0,1} | 1 => {0,2} | 2 => {1,2} | 3 => {0,5} | 4 => {1,5} | _ => {2,5}
      have hp6_inj : Function.Injective p6 := by intro a b h; revert a b h; decide
      have hsub : G.neighborFinset (e i).1 ∩ P =
          ((Finset.univ : Finset (Fin 6)).filter (fun k => i ∈ p6 k)).biUnion
            (fun k => attachClass H e (p6 k)) := by
        ext w
        simp only [P, g8915PSet, attachClass, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hadj, hwOut, h2⟩
          have hvalid := (Finset.mem_filter.mp (g8915_attachSet_mem_valid20 hG e
            (Finset.mem_sdiff.mp hwOut).2)).2
          obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp h2
          have hpair : ∀ x y : Fin 8, x ≠ y →
              ((g8915.neighborFinset x ∩ g8915.neighborFinset y).card + 1 ≤
                if g8915.Adj x y then 1 else 2) → ∃ k : Fin 6, ({x, y} : Finset (Fin 8)) = p6 k := by
            decide
          obtain ⟨k, hk⟩ := hpair a b hab
            (hvalid a (by rw [hEq]; simp) b (by rw [hEq]; simp) hab)
          have hwk : attachSet e w = p6 k := hEq.trans hk
          have hik : i ∈ p6 k := hwk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩
          exact ⟨k, hik, hwOut, hwk⟩
        · rintro ⟨k, hik, hwOut, hEq⟩
          have hk2 : (p6 k).card = 2 := (by decide : ∀ j : Fin 6, (p6 j).card = 2) k
          have hi_att : i ∈ attachSet e w := hEq.symm ▸ hik
          exact ⟨(Finset.mem_filter.mp hi_att).2.symm, hwOut, hEq.symm ▸ hk2⟩
      rw [hsub, Finset.card_biUnion]
      · rw [Finset.sum_filter, Fin.sum_univ_six]
        have hcards : (attachClass H e (p6 0)).card = 1 ∧ (attachClass H e (p6 1)).card = 1 ∧
            (attachClass H e (p6 2)).card = 1 ∧ (attachClass H e (p6 3)).card = 1 ∧
            (attachClass H e (p6 4)).card = 1 ∧ (attachClass H e (p6 5)).card = 1 :=
          ⟨c01, c02, c12, c05, c15, c25⟩
        rw [hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2.1, hcards.2.2.2.2.1, hcards.2.2.2.2.2]
        exact (by decide : ∀ k : Fin 8,
          ((if k ∈ p6 0 then 1 else 0) + (if k ∈ p6 1 then 1 else 0) +
           (if k ∈ p6 2 then 1 else 0) + (if k ∈ p6 3 then 1 else 0) +
           (if k ∈ p6 4 then 1 else 0) + (if k ∈ p6 5 then 1 else 0)) =
            if k ∈ g8915Rim then 3 else 0) i
      · intro a _ b _ hne
        exact Finset.disjoint_left.mpr fun w h1 h2 =>
          hne (hp6_inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    rcases Finset.mem_union.mp hvS with hvHP | hvW0
    · rcases Finset.mem_union.mp hvHP with hvH | hvP
      · rw [hH_eq] at hvH
        rcases Finset.mem_union.mp hvH with hvR | hvC
        · obtain ⟨i, hiR, rfl⟩ := Finset.mem_image.mp hvR
          rw [hu_HR _ (Finset.mem_image_of_mem _ hiR), hHR_sub i, hHC_sub i, hH_P_deg i, hH_W0_zero i]
          have hdegR : (g8915.neighborFinset i ∩ g8915Rim).card = 1 ∧
              (g8915.neighborFinset i ∩ g8915Core).card = 2 :=
            (by decide : ∀ k : Fin 8, k ∈ g8915Rim →
              (g8915.neighborFinset k ∩ g8915Rim).card = 1 ∧
              (g8915.neighborFinset k ∩ g8915Core).card = 2) i hiR
          simp [hiR, hdegR.1, hdegR.2]
        · obtain ⟨i, hiC, rfl⟩ := Finset.mem_image.mp hvC
          rw [hu_HC _ (Finset.mem_image_of_mem _ hiC), hHR_sub i, hHC_sub i, hH_P_deg i, hH_W0_zero i]
          have hnotR : i ∉ g8915Rim := (by decide : ∀ k : Fin 8, k ∈ g8915Core → k ∉ g8915Rim) i hiC
          have hdegC : (g8915.neighborFinset i ∩ g8915Rim).card = 2 ∧
              (g8915.neighborFinset i ∩ g8915Core).card = 2 :=
            (by decide : ∀ k : Fin 8, k ∈ g8915Core →
              (g8915.neighborFinset k ∩ g8915Rim).card = 2 ∧
              (g8915.neighborFinset k ∩ g8915Core).card = 2) i hiC
          simp [hnotR, hdegC.1, hdegC.2]
      · -- `v ∈ P`: `2` in `HR`, `0` in `HC`, `d_{W₀} = 4 + d_P`
        rw [hu_P v hvP]
        have hv_att2 := (Finset.mem_filter.mp hvP).2
        have hv_out := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvP).1).2
        have hvalid := (Finset.mem_filter.mp (g8915_attachSet_mem_valid20 hG e hv_out)).2
        have hsubR : attachSet e v ⊆ g8915Rim := by
          obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp hv_att2
          have hp : ∀ x y : Fin 8, x ≠ y →
              ((g8915.neighborFinset x ∩ g8915.neighborFinset y).card + 1 ≤
                if g8915.Adj x y then 1 else 2) → x ∈ g8915Rim ∧ y ∈ g8915Rim := by decide
          have hrab := hp a b hab (hvalid a (by rw [hEq]; simp) b (by rw [hEq]; simp) hab)
          rw [hEq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> [exact hrab.1; exact hrab.2]
        have hHR2 : (G.neighborFinset v ∩ HR).card = 2 := by
          have heq : (G.neighborFinset v ∩ HR).card = (attachSet e v).card := by
            refine (Finset.card_bij (fun i _ => (e i).1) ?_ (fun _ _ _ _ h => he_inj h) ?_).symm
            · intro i hi
              exact Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2,
                 Finset.mem_image_of_mem _ (hsubR hi)⟩
            · intro x hx
              obtain ⟨hadj, hxR⟩ := Finset.mem_inter.mp hx
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxR
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G _ _).mp hadj⟩, rfl⟩
          rw [heq, hv_att2]
        have hHC0 : (G.neighborFinset v ∩ HC).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro x hx
          obtain ⟨hadj, hxC⟩ := Finset.mem_inter.mp hx
          obtain ⟨i, hiC, rfl⟩ := Finset.mem_image.mp hxC
          have hi_att : i ∈ attachSet e v :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G _ _).mp hadj⟩
          exact (by decide : ∀ k : Fin 8, k ∈ g8915Core → k ∉ g8915Rim) i hiC (hsubR hi_att)
        have hPW := conway99_g8915_p_w0_deg_of_no_local_l23 hG e hNoLocalL23 hvP
        rw [hHR2, hHC0, hPW]; push_cast; ring
    · -- `v ∈ W₀`: `0` in `HR`, `0` in `HC`, `2` in `P`, `0` in `W₀`
      rw [hu_W0 v hvW0]
      have hv_empty := (Finset.mem_filter.mp hvW0).2
      have hHR0 : (G.neighborFinset v ∩ HR).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; obtain ⟨hadj, hxR⟩ := Finset.mem_inter.mp hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxR
        have hi : i ∈ attachSet e v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G _ _).mp hadj⟩
        rw [hv_empty] at hi; exact Finset.notMem_empty i hi
      have hHC0 : (G.neighborFinset v ∩ HC).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; obtain ⟨hadj, hxC⟩ := Finset.mem_inter.mp hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxC
        have hi : i ∈ attachSet e v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G _ _).mp hadj⟩
        rw [hv_empty] at hi; exact Finset.notMem_empty i hi
      have hW00 : (G.neighborFinset v ∩ W0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; obtain ⟨hadj, hxW⟩ := Finset.mem_inter.mp hx
        exact hW0_indep v hvW0 x hxW ((SimpleGraph.mem_neighborFinset G _ _).mp hadj)
      have hWP2 : (G.neighborFinset v ∩ P).card = 2 := hW0_p2 v hvW0
      rw [hHR0, hHC0, hWP2, hW00]; norm_num
  -- Deduce `uᵀ (9 M₋) u = 0` purely from `supp(u) ⊆ S27` and `hker27`!
  have hquad0 : 9 * (3 * (∑ v : V, u v * u v) - ∑ v : V, ∑ w ∈ G.neighborFinset v, u v * u w) +
      (∑ v : V, u v) * (∑ v : V, u v) = 0 := by
    have hfactor : ∑ v : V, ∑ w ∈ G.neighborFinset v, u v * u w =
        ∑ v : V, u v * ∑ w ∈ G.neighborFinset v, u w :=
      Finset.sum_congr rfl fun v _ => (Finset.mul_sum ..).symm
    have hinner : ∑ v : V, u v * (3 * u v - (∑ w ∈ G.neighborFinset v, u w) + 5) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v ∈ S27
      · rw [← hnb_S27 v, hker27 v hv, mul_zero]
      · rw [hsupp v hv, zero_mul]
    have hexp : ∑ v : V, u v * (3 * u v - (∑ w ∈ G.neighborFinset v, u w) + 5) =
        3 * (∑ v : V, u v * u v) - (∑ v : V, u v * ∑ w ∈ G.neighborFinset v, u w) +
        5 * (∑ v : V, u v) := by
      have hpt : ∀ v : V, u v * (3 * u v - (∑ w ∈ G.neighborFinset v, u w) + 5) =
          3 * (u v * u v) - u v * (∑ w ∈ G.neighborFinset v, u w) + 5 * u v := fun v => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hfactor]
    rw [hu_sum] at hexp ⊢
    linarith
  -- Lift via `conway99_mminus_psd_and_kernel_lift_int` to ALL `99` vertices!
  have hglobal : ∀ v : V, 3 * u v - (∑ w ∈ G.neighborFinset v, u w) + 5 = 0 := by
    intro v
    have h9 := (conway99_mminus_psd_and_kernel_lift_int hG u).2.1.mp hquad0 v
    rw [hu_sum] at h9; linarith
  -- Recover the `72` outer `D₃ ∪ D₄` row equalities directly from `hglobal`!
  have hD3_eq : ∀ v ∈ g8915D3 H e,
      (G.neighborFinset v ∩ W0).card = 1 + (G.neighborFinset v ∩ P).card := by
    intro v hvD3
    obtain ⟨r, hrR, hvr⟩ := Finset.mem_biUnion.mp hvD3
    have hv_att := (Finset.mem_filter.mp hvr).2
    have hv_out := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvr).1).2
    have hv_notS27 : v ∉ S27 := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hHP | hW
      · rcases Finset.mem_union.mp hHP with hH | hP
        · exact hv_out hH
        · have hc2 := (Finset.mem_filter.mp hP).2; rw [hv_att, Finset.card_singleton] at hc2; omega
      · have he0 := (Finset.mem_filter.mp hW).2; rw [hv_att] at he0; exact (Finset.singleton_nonempty r).ne_empty he0
    have hHR1 : (G.neighborFinset v ∩ HR).card = 1 := by
      have heq : G.neighborFinset v ∩ HR = {(e r).1} := by
        ext x; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hadj, hxR⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxR
          have hi : i ∈ attachSet e v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
          rw [hv_att, Finset.mem_singleton] at hi; rw [hi]
        · rintro rfl
          have hr_in : r ∈ attachSet e v := by rw [hv_att]; simp
          exact ⟨(Finset.mem_filter.mp hr_in).2, Finset.mem_image_of_mem _ hrR⟩
      rw [heq, Finset.card_singleton]
    have hHC0 : (G.neighborFinset v ∩ HC).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx; obtain ⟨hadj, hxC⟩ := Finset.mem_inter.mp hx
      obtain ⟨i, hiC, rfl⟩ := Finset.mem_image.mp hxC
      have hi : i ∈ attachSet e v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G _ _).mp hadj⟩
      rw [hv_att, Finset.mem_singleton] at hi; subst hi
      exact (by decide : ∀ k : Fin 8, k ∈ g8915Core → k ∉ g8915Rim) i hiC hrR
    have hgv := hglobal v
    rw [hsupp v hv_notS27, hsum_u (G.neighborFinset v), hHR1, hHC0] at hgv
    omega
  have hD4_eq : ∀ v ∈ g8915D4 H e,
      (G.neighborFinset v ∩ W0).card = 2 + (G.neighborFinset v ∩ P).card := by
    intro v hvD4
    obtain ⟨c, hcC, hvc⟩ := Finset.mem_biUnion.mp hvD4
    have hv_att := (Finset.mem_filter.mp hvc).2
    have hv_out := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvc).1).2
    have hv_notS27 : v ∉ S27 := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hHP | hW
      · rcases Finset.mem_union.mp hHP with hH | hP
        · exact hv_out hH
        · have hc2 := (Finset.mem_filter.mp hP).2; rw [hv_att, Finset.card_singleton] at hc2; omega
      · have he0 := (Finset.mem_filter.mp hW).2; rw [hv_att] at he0; exact (Finset.singleton_nonempty c).ne_empty he0
    have hHC1 : (G.neighborFinset v ∩ HC).card = 1 := by
      have heq : G.neighborFinset v ∩ HC = {(e c).1} := by
        ext x; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hadj, hxC⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxC
          have hi : i ∈ attachSet e v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
          rw [hv_att, Finset.mem_singleton] at hi; rw [hi]
        · rintro rfl
          have hc_in : c ∈ attachSet e v := by rw [hv_att]; simp
          exact ⟨(Finset.mem_filter.mp hc_in).2, Finset.mem_image_of_mem _ hcC⟩
      rw [heq, Finset.card_singleton]
    have hHR0 : (G.neighborFinset v ∩ HR).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx; obtain ⟨hadj, hxR⟩ := Finset.mem_inter.mp hx
      obtain ⟨i, hiR, rfl⟩ := Finset.mem_image.mp hxR
      have hi : i ∈ attachSet e v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G _ _).mp hadj⟩
      rw [hv_att, Finset.mem_singleton] at hi; subst hi
      exact (by decide : ∀ k : Fin 8, k ∈ g8915Rim → k ∉ g8915Core) i hiR hcC
    have hgv := hglobal v
    rw [hsupp v hv_notS27, hsum_u (G.neighborFinset v), hHR0, hHC1] at hgv
    omega
  exact ⟨hS27_card, hsupp, hu_sum, hker27, hquad0, hglobal, hD3_eq, hD4_eq⟩

/-- **Exact `27`-Vertex Gram-Matrix Kernel Theorem (`Mᵀ u_g = 0` and `G₂₇ u_g = 0`):**
Under strictly local no-`L₂(3)` on `H ≅ g8[915]`, the vector
`u_g = 1_RIM + 2·1_CORE + 1_P - 1_{W₀} = u₂₇ - 5·1_H` satisfies:
1. `∑ v : V, u_g v = 5` and `supp(u_g) ⊆ S₂₇`;
2. **Exact outer orthogonality (`Mᵀ u_g = 0` on all `72` vertices of `D₃ ∪ D₄`):**
   `∀ w ∈ g8915D34 H e, ∑ x ∈ G.neighborFinset w ∩ S₂₇, u_g x = 0`;
3. **Exact `27 × 27` Gram kernel (`G₂₇ u_g = 0`):**
   `∀ v ∈ S₂₇, ∑ x ∈ S₂₇, gramTarget (G.adjMatrix ℚ) S₂₇ v x * (u_g x : ℚ) = 0`. -/
theorem conway99_g8915_ug_gram_kernel (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H)) :
    let S27 := g8915S27 H e
    let ug := g8915KernelUg H e
    (∑ v : V, ug v = 5) ∧
    (∀ w ∉ S27, ug w = 0) ∧
    (∀ w ∈ g8915D34 H e, ∑ x ∈ G.neighborFinset w ∩ S27, ug x = 0) ∧
    (∀ v ∈ S27, ∑ x ∈ S27, gramTarget (G.adjMatrix ℚ) S27 v x * (ug x : ℚ) = 0) := by
  intro S27 ug
  let HR := g8915HSetRim H e
  let HC := g8915HSetCore H e
  let u := g8915KernelU27 H e
  obtain ⟨_, hu_supp, hu_sum, _, _, hu_global, _, _⟩ :=
    conway99_g8915_u27_kernel_global hG e hNoLocalL23
  have he_inj : Function.Injective (fun i : Fin 8 => (e i).1) :=
    fun _ _ h => e.injective (Subtype.ext h)
  have hHR_HC_disj : Disjoint HR HC := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp h2
    have hEq := he_inj hij
    exact (by decide : ∀ k : Fin 8, k ∈ g8915Rim → k ∉ g8915Core) j (hEq ▸ hi) hj
  have hH_eq : H = HR ∪ HC := by
    ext x
    simp only [HR, HC, g8915HSetRim, g8915HSetCore, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hxH
      let i := e.symm ⟨x, hxH⟩
      have hi_eq : (e i).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxH⟩)
      rcases (by decide : ∀ k : Fin 8, k ∈ g8915Rim ∨ k ∈ g8915Core) i with hr | hc
      · exact Or.inl ⟨i, hr, hi_eq⟩
      · exact Or.inr ⟨i, hc, hi_eq⟩
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact (e i).2
  have hH_card : H.card = 8 := by
    have h1 := Fintype.card_congr e.toEquiv
    simp [Fintype.card_coe] at h1; exact h1.symm
  -- Exact identity `ug x = u x - 5 * 1_H(x)`!
  have hug_eq : ∀ x : V, ug x = u x - if x ∈ H then 5 else 0 := by
    intro x
    dsimp only [ug, u, g8915KernelUg, g8915KernelU27]
    by_cases hxR : x ∈ HR
    · have hxH : x ∈ H := hH_eq ▸ Finset.mem_union_left _ hxR
      have hxC : x ∉ HC := Finset.disjoint_left.mp hHR_HC_disj hxR
      simp [HR, HC, hxR, hxC, hxH]; ring
    · by_cases hxC : x ∈ HC
      · have hxH : x ∈ H := hH_eq ▸ Finset.mem_union_right _ hxC
        simp [HR, HC, hxR, hxC, hxH]; ring
      · have hxH : x ∉ H := fun h => by
          rw [hH_eq] at h; rcases Finset.mem_union.mp h with h1 | h2
          · exact hxR h1
          · exact hxC h2
        simp [HR, HC, hxR, hxC, hxH]
  have hug_sum : ∑ v : V, ug v = 5 := by
    simp_rw [hug_eq, Finset.sum_sub_distrib]
    change (∑ v : V, g8915KernelU27 H e v) - ∑ v : V, (if v ∈ H then (5 : ℤ) else 0) = 5
    rw [hu_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, hH_card]; norm_num
  have hug_supp : ∀ w ∉ S27, ug w = 0 := by
    intro w hw
    have hnotH : w ∉ H := fun h => hw (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    rw [hug_eq w]; change g8915KernelU27 H e w - (if w ∈ H then 5 else 0) = 0
    rw [hu_supp w hw]; simp [hnotH]
  -- Complement of `S₂₇` is exactly `g8915D34 H e`!
  have hS27_compl : S27ᶜ = g8915D34 H e := by
    have hle2 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).1
    have hcard_att : ∀ w : V, (attachSet e w).card = (G.neighborFinset w ∩ H).card := by
      intro w
      refine Finset.card_bij (fun i _ => (e i).1) ?_
        (fun _ _ _ _ h => he_inj h) ?_
      · intro i hi
        exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2, (e i).2⟩
      · intro x hx
        obtain ⟨hadj, hxH⟩ := Finset.mem_inter.mp hx
        exact ⟨e.symm ⟨x, hxH⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hadj⟩,
          congrArg Subtype.val (e.apply_symm_apply ⟨x, hxH⟩)⟩
    ext w
    simp only [Finset.mem_compl, S27, g8915S27, g8915D34, g8915PSet, attachClass,
      Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or]
    constructor
    · rintro ⟨⟨hwH, hnotP⟩, hnotW⟩
      have h2 : (attachSet e w).card ≤ 2 := by rw [hcard_att]; exact hle2 w hwH
      have hne2 : (attachSet e w).card ≠ 2 := fun h => hnotP ⟨hwH, h⟩
      have hne0 : (attachSet e w).card ≠ 0 := fun h => hnotW ⟨hwH, Finset.card_eq_zero.mp h⟩
      exact ⟨hwH, by omega⟩
    · rintro ⟨hwH, h1⟩
      refine ⟨⟨hwH, fun ⟨_, h2⟩ => by omega⟩, fun ⟨_, h0⟩ => ?_⟩
      rw [h0, Finset.card_empty] at h1; omega
  -- `Mᵀ u_g = 0` on all `72` vertices of `D₃ ∪ D₄`:
  have hMT : ∀ w ∈ g8915D34 H e, ∑ x ∈ G.neighborFinset w ∩ S27, ug x = 0 := by
    intro w hwD
    have hw_notS27 : w ∉ S27 := by
      have : w ∈ S27ᶜ := hS27_compl ▸ hwD
      exact Finset.mem_compl.mp this
    have hnb_eq : ∑ x ∈ G.neighborFinset w ∩ S27, ug x = ∑ x ∈ G.neighborFinset w, ug x :=
      Finset.sum_subset Finset.inter_subset_left fun x hx hnot =>
        hug_supp x (fun hxS => hnot (Finset.mem_inter.mpr ⟨hx, hxS⟩))
    have hH1 : (G.neighborFinset w ∩ H).card = 1 := by
      have hcard_att : (attachSet e w).card = (G.neighborFinset w ∩ H).card := by
        refine Finset.card_bij (fun i _ => (e i).1) ?_ (fun _ _ _ _ h => he_inj h) ?_
        · intro i hi
          exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2, (e i).2⟩
        · intro x hx
          obtain ⟨hadj, hxH⟩ := Finset.mem_inter.mp hx
          exact ⟨e.symm ⟨x, hxH⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hadj⟩,
            congrArg Subtype.val (e.apply_symm_apply ⟨x, hxH⟩)⟩
      rw [← hcard_att]; exact (Finset.mem_filter.mp hwD).2
    rw [hnb_eq]
    simp_rw [hug_eq, Finset.sum_sub_distrib]
    have h5 : (∑ x ∈ G.neighborFinset w, if x ∈ H then (5 : ℤ) else 0) = 5 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hflt : (G.neighborFinset w).filter (fun x => x ∈ H) = G.neighborFinset w ∩ H := by
        ext x; simp [Finset.mem_filter, Finset.mem_inter]
      rw [hflt, hH1]; norm_num
    have hgu := hu_global w
    rw [hu_supp w hw_notS27] at hgu
    linarith
  -- `G₂₇ u_g = M (Mᵀ u_g) = 0` on all `27` vertices of `S₂₇`!
  have hG27 : ∀ v ∈ S27, ∑ x ∈ S27, gramTarget (G.adjMatrix ℚ) S27 v x * (ug x : ℚ) = 0 := by
    intro v _
    have hgram := (conway99_gramResidual_eq_zero hG).2 S27 v
    simp_rw [hgram, crossGram, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hwD : w ∈ g8915D34 H e := hS27_compl ▸ hw
    have hfactor : ∑ x ∈ S27, G.adjMatrix ℚ v w * G.adjMatrix ℚ x w * (ug x : ℚ) =
        G.adjMatrix ℚ v w * ∑ x ∈ S27, G.adjMatrix ℚ x w * (ug x : ℚ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hfactor]
    have hinner0 : ∑ x ∈ S27, G.adjMatrix ℚ x w * (ug x : ℚ) = 0 := by
      have hpt : ∀ x ∈ S27, G.adjMatrix ℚ x w * (ug x : ℚ) =
          if x ∈ G.neighborFinset w ∩ S27 then (ug x : ℚ) else 0 := by
        intro x hxS
        simp only [SimpleGraph.adjMatrix_apply, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          hxS, and_true]
        by_cases hadj : G.Adj x w
        · simp [hadj, hadj.symm]
        · have hna : ¬ G.Adj w x := fun h => hadj h.symm
          simp [hadj, hna]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
      have hflt : S27.filter (fun x => x ∈ G.neighborFinset w ∩ S27) = G.neighborFinset w ∩ S27 := by
        ext x; simp only [Finset.mem_filter, Finset.mem_inter]; exact ⟨fun h => h.2, fun h => ⟨h.2, h⟩⟩
      rw [hflt, ← Int.cast_sum, hMT w hwD, Int.cast_zero]
    rw [hinner0, mul_zero]
  exact ⟨hug_sum, hug_supp, hMT, hG27⟩

end Kernel27

end Graphs.Conway99
