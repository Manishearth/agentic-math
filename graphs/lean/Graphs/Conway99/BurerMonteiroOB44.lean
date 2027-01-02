import Graphs.Conway99.Lambda44TriangleLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 Pure-`ℚ` Burer–Monteiro Oblique-Manifold `OB(44, 99)` Tight-Frame Bijection (`V5-4`)

Formalizes the exact pure-`ℚ` Burer–Monteiro `OB(44, 99)` tight-frame theory (`#1479`, `V5-4`)
with **zero floating point, zero `ℝ`, zero eigendecompositions, zero square roots, zero
`native_decide`, zero `sorry`, zero extra axioms, zero edits to existing proofs**:

1. **General Pure-`ℚ` Tight-Frame Cauchy–Schwarz Idempotence Theorem
   (`rat_tight_frame_idempotent_of_trace_sq`):**
   For ANY `n r : ℕ` (`0 < n`, `0 < r`), ANY `V : Matrix (Fin n) (Fin r) ℚ`, and ANY positive
   weights `d : Fin r → ℚ` (`∀ k, 0 < d k`), let `G := V * Matrix.diagonal d * Vᵀ` (in particular
   unweighted `G = V * Vᵀ` when `d = 1`):
   - If `∀ i, G i i = 1` and `(G * G).trace = (n : ℚ) ^ 2 / (r : ℚ)`, then the pure-`ℚ`
     weighted Frobenius sum `∑_{a, b} d_a d_b ((Vᵀ V)_{ab} - (n / (r d_a)) δ_{ab})² = 0` forces
     **`Vᵀ * V = Matrix.diagonal (fun a => (n : ℚ) / (r * d a))`**,
     **`G * G = ((n : ℚ) / (r : ℚ)) • G`**, and
     **`Module.finrank ℚ (LinearMap.range G.mulVecLin) = r`**!

2. **Exact Conway-99 `OB(44, 99)` Bijection Theorem (`conway99_ob44_tight_frame_iff`):**
   For ANY `V : Matrix (Fin 99) (Fin 44) ℚ` with `G := V * Vᵀ` and `ob44Graph V` defined by
   `Adj i j := i ≠ j ∧ G i j = (-2 : ℚ) / 7`:
   - `(∀ i, G i i = 1) ∧ (∀ i ≠ j, G i j = -2/7 ∨ G i j = 1/28) ∧ (∀ k, ∑ i, V i k = 0)`
     **IFF** `(∀ i, G i i = 1) ∧ ob44Energy V = 0`
     **IFF** `IsConway99 (ob44Graph V) ∧ G = (9 / 4 : ℚ) • Em4 (ob44Graph V)`!
   - Whenever these hold: `G.mulVec 1 = 0`, `G * G = (9 / 4 : ℚ) • G`, `Vᵀ * V = (9 / 4 : ℚ) • 1`,
     and `Module.finrank ℚ (LinearMap.range G.mulVecLin) = 44`.

3. **Graph-Level Pure-`ℚ` Existence Bijection (`conway99_iff_exists_rat_weighted_ob44_frame`):**
   Because an integral `-4`-eigenspace projection need not split into `44` unit-norm rational
   squares without positive rational diagonal weights (Hasse–Minkowski obstruction over `ℚ`), we
   also prove the exact **graph-level bijection over `ℚ`** via pure-`ℚ` Gram–Schmidt
   orthogonalization of `range (Em4 G₀)`:
   for **ANY** `G₀ : SimpleGraph (Fin 99)`,
   `IsConway99 G₀` **IFF** there exist `V : Matrix (Fin 99) (Fin 44) ℚ` and `d : Fin 44 → ℚ`
   with `∀ k, 0 < d k` such that `G := V * Matrix.diagonal d * Vᵀ` satisfies `G i i = 1`,
   `G i j = if G₀.Adj i j then -2/7 else 1/28` (`i ≠ j`), and `∑ i, V i k = 0`.
-/

open scoped BigOperators Matrix
open Matrix SimpleGraph

namespace Graphs.Conway99

section BurerMonteiroDefs

/-- The simple graph on `Fin 99` read off from the Gram matrix `G = V * Vᵀ` of `V ∈ OB(44, 99)`
by `Adj i j ↔ i ≠ j ∧ (V * Vᵀ) i j = -2/7`. -/
def ob44Graph (V : Matrix (Fin 99) (Fin 44) ℚ) : SimpleGraph (Fin 99) where
  Adj i j := i ≠ j ∧ (V * Vᵀ) i j = (-2 : ℚ) / 7
  symm := ⟨fun i j ⟨hne, h⟩ => ⟨hne.symm, by
    have hsym : (V * Vᵀ)ᵀ = V * Vᵀ := by simp [Matrix.transpose_mul]
    have hji : (V * Vᵀ) j i = (V * Vᵀ) i j := congrArg (fun M : Matrix (Fin 99) (Fin 99) ℚ => M i j) hsym
    rw [hji]; exact h⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelOb44Graph (V : Matrix (Fin 99) (Fin 44) ℚ) :
    DecidableRel (ob44Graph V).Adj := fun i j => by
  unfold ob44Graph; infer_instance

/-- Smooth quartic Burer–Monteiro energy `F_BM(V)` over `ℚ` (with `γ = 1`). -/
def ob44Energy (V : Matrix (Fin 99) (Fin 44) ℚ) : ℚ :=
  (∑ i : Fin 99, ∑ j : Fin 99,
    if i ≠ j then ((V * Vᵀ) i j + (2 : ℚ) / 7) ^ 2 * ((V * Vᵀ) i j - (1 : ℚ) / 28) ^ 2 else 0) +
  ∑ k : Fin 44, (∑ i : Fin 99, V i k) ^ 2

/-! ### Section 1: General Pure-`ℚ` Tight-Frame Idempotence Theorem -/

private lemma rat_finrank_of_idempotent {n : ℕ} (E : Matrix (Fin n) (Fin n) ℚ) (r : ℕ)
    (hidem : E * E = E) (htr : E.trace = (r : ℚ)) :
    Module.finrank ℚ (LinearMap.range E.mulVecLin) = r := by
  have htr_eq : LinearMap.trace ℚ (Fin n → ℚ) E.mulVecLin = E.trace := by
    let b := Pi.basisFun ℚ (Fin n)
    rw [LinearMap.trace_eq_matrix_trace ℚ b]
    congr 1; ext i j; rw [LinearMap.toMatrix_apply]; simp [b]
  have hcomp : E.mulVecLin.comp E.mulVecLin = E.mulVecLin := by
    rw [← Matrix.mulVecLin_mul, hidem]
  have hfr := linearMap_trace_idempotent E.mulVecLin hcomp
  rw [htr_eq, htr] at hfr
  exact_mod_cast hfr.symm

/-- **Theorem 1 (`rat_tight_frame_idempotent_of_trace_sq` — Pure-`ℚ` Tight-Frame Idempotence):**
For ANY `n r : ℕ` (`0 < n`, `0 < r`), ANY `V : Matrix (Fin n) (Fin r) ℚ`, and ANY positive
diagonal weights `d : Fin r → ℚ` (`∀ k, 0 < d k`), let `G := V * Matrix.diagonal d * Vᵀ`:
1. **Weighted tight-frame idempotence:** if `∀ i, G i i = 1` and `(G * G).trace = (n : ℚ)^2 / (r : ℚ)`,
   then `Vᵀ * V = Matrix.diagonal (fun a => (n : ℚ) / ((r : ℚ) * d a))`,
   `G * G = ((n : ℚ) / (r : ℚ)) • G`, and `Module.finrank ℚ (LinearMap.range G.mulVecLin) = r`;
2. **Unweighted specialization (`d ≡ 1`, `G = V * Vᵀ`):** if `∀ i, (V * Vᵀ) i i = 1` and
   `((V * Vᵀ) * (V * Vᵀ)).trace = (n : ℚ)^2 / (r : ℚ)`, then
   `Vᵀ * V = ((n : ℚ) / (r : ℚ)) • (1 : Matrix (Fin r) (Fin r) ℚ)`,
   `(V * Vᵀ) * (V * Vᵀ) = ((n : ℚ) / (r : ℚ)) • (V * Vᵀ)`, and
   `Module.finrank ℚ (LinearMap.range (V * Vᵀ).mulVecLin) = r`. -/
theorem rat_tight_frame_idempotent_of_trace_sq {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (V : Matrix (Fin n) (Fin r) ℚ) :
    (∀ (d : Fin r → ℚ), (∀ k : Fin r, 0 < d k) →
      let G := V * Matrix.diagonal d * Vᵀ
      (∀ i : Fin n, G i i = 1) →
      (G * G).trace = ((n : ℚ) ^ 2) / (r : ℚ) →
      Vᵀ * V = Matrix.diagonal (fun a => (n : ℚ) / ((r : ℚ) * d a)) ∧
      G * G = ((n : ℚ) / (r : ℚ)) • G ∧
      Module.finrank ℚ (LinearMap.range G.mulVecLin) = r) ∧
    ((∀ i : Fin n, (V * Vᵀ) i i = 1) →
      ((V * Vᵀ) * (V * Vᵀ)).trace = ((n : ℚ) ^ 2) / (r : ℚ) →
      Vᵀ * V = ((n : ℚ) / (r : ℚ)) • (1 : Matrix (Fin r) (Fin r) ℚ) ∧
      (V * Vᵀ) * (V * Vᵀ) = ((n : ℚ) / (r : ℚ)) • (V * Vᵀ) ∧
      Module.finrank ℚ (LinearMap.range (V * Vᵀ).mulVecLin) = r) := by
  have hweighted : ∀ (d : Fin r → ℚ), (∀ k : Fin r, 0 < d k) →
      let G := V * Matrix.diagonal d * Vᵀ
      (∀ i : Fin n, G i i = 1) →
      (G * G).trace = ((n : ℚ) ^ 2) / (r : ℚ) →
      Vᵀ * V = Matrix.diagonal (fun a => (n : ℚ) / ((r : ℚ) * d a)) ∧
      G * G = ((n : ℚ) / (r : ℚ)) • G ∧
      Module.finrank ℚ (LinearMap.range G.mulVecLin) = r := by
    intro d hd
    dsimp only
    intro hdiag htr2
    let D : Matrix (Fin r) (Fin r) ℚ := Matrix.diagonal d
    let G : Matrix (Fin n) (Fin n) ℚ := V * D * Vᵀ
    let S : Matrix (Fin r) (Fin r) ℚ := Vᵀ * V
    have hnr : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdne : ∀ a : Fin r, d a ≠ 0 := fun a => ne_of_gt (hd a)
    have hSsym : ∀ a b : Fin r, S a b = S b a := fun a b => by
      have ht : Sᵀ = S := by simp [S, Matrix.transpose_mul]
      exact congrArg (fun M : Matrix (Fin r) (Fin r) ℚ => M b a) ht
    have htrG : G.trace = (n : ℚ) := by
      simp [G, D, Matrix.trace, Matrix.diag, hdiag]
    have htrDS : (D * S).trace = (n : ℚ) := by
      calc (D * S).trace = (D * (Vᵀ * V)).trace := rfl
        _ = ((D * Vᵀ) * V).trace := by rw [Matrix.mul_assoc]
        _ = (V * (D * Vᵀ)).trace := Matrix.trace_mul_comm _ _
        _ = G.trace := by rw [← Matrix.mul_assoc]
        _ = (n : ℚ) := htrG
    have htrDS2 : ((D * S) * (D * S)).trace = ((n : ℚ) ^ 2) / (r : ℚ) := by
      calc ((D * S) * (D * S)).trace
          = ((D * Vᵀ) * (V * D * Vᵀ * V)).trace := by simp only [S, Matrix.mul_assoc]
        _ = ((V * D * Vᵀ * V) * (D * Vᵀ)).trace := Matrix.trace_mul_comm _ _
        _ = (G * G).trace := by simp only [G, Matrix.mul_assoc]
        _ = ((n : ℚ) ^ 2) / (r : ℚ) := htr2
    -- Express `(D * S).trace` and `((D * S) * (D * S)).trace` entrywise
    have hsum1 : ∑ a : Fin r, d a * S a a = (n : ℚ) := by
      rw [← htrDS, Matrix.trace]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Matrix.diag, D, Matrix.diagonal_mul]
    have hsum2 : ∑ a : Fin r, ∑ b : Fin r, d a * d b * (S a b) ^ 2 = ((n : ℚ) ^ 2) / (r : ℚ) := by
      rw [← htrDS2, Matrix.trace]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [D, Matrix.diagonal_mul]
      rw [hSsym b a]; ring
    -- Weighted Frobenius sum of squares `∑_{a, b} d a * d b * (S a b - c a b)^2 = 0`
    let E : Fin r → Fin r → ℚ := fun a b =>
      S a b - if a = b then (n : ℚ) / ((r : ℚ) * d a) else 0
    have hFrob0 : ∑ a : Fin r, ∑ b : Fin r, d a * d b * (E a b) ^ 2 = 0 := by
      have hpt : ∀ a b : Fin r, d a * d b * (E a b) ^ 2 =
          d a * d b * (S a b) ^ 2 -
          (if a = b then (2 * (n : ℚ) / (r : ℚ)) * (d a * S a a) else 0) +
          (if a = b then ((n : ℚ) / (r : ℚ)) ^ 2 else 0) := fun a b => by
        dsimp only [E]
        by_cases hab : a = b
        · subst hab; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
          have hda := hdne a
          field_simp [hnr, hda]; ring
        · rw [ite_eq_right hab, ite_eq_right hab, ite_eq_right hab]; ring
      simp_rw [hpt]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
        hsum2, hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnr]; ring
    have hE0 : ∀ a b : Fin r, E a b = 0 := by
      have hterm_nn : ∀ a : Fin r, 0 ≤ ∑ b : Fin r, d a * d b * (E a b) ^ 2 := fun a =>
        Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (le_of_lt (hd a)) (le_of_lt (hd b))) (sq_nonneg _)
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hterm_nn a).mp hFrob0
      intro a b
      have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ =>
        mul_nonneg (mul_nonneg (le_of_lt (hd a)) (le_of_lt (hd b'))) (sq_nonneg _)).mp (ha0 a (Finset.mem_univ a)) b (Finset.mem_univ b)
      have hpos : 0 < d a * d b := mul_pos (hd a) (hd b)
      have hsq0 : (E a b) ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hsq0
    have hS_eq : S = Matrix.diagonal (fun a => (n : ℚ) / ((r : ℚ) * d a)) := by
      ext a b
      have h0 := hE0 a b
      dsimp only [E] at h0
      simp only [Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte] at h0 ⊢; linarith
      · simp only [hab, ↓reduceIte] at h0 ⊢; linarith
    have hDS_eq : D * S = ((n : ℚ) / (r : ℚ)) • (1 : Matrix (Fin r) (Fin r) ℚ) := by
      rw [hS_eq]
      ext a b
      simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, mul_one]
        have hda := hdne a
        field_simp [hnr, hda]
      · simp [hab]
    have hG2 : G * G = ((n : ℚ) / (r : ℚ)) • G := by
      calc G * G = (V * D * Vᵀ) * (V * D * Vᵀ) := rfl
        _ = V * (D * S) * D * Vᵀ := by simp only [S, Matrix.mul_assoc]
        _ = V * (((n : ℚ) / (r : ℚ)) • (1 : Matrix (Fin r) (Fin r) ℚ)) * D * Vᵀ := by rw [hDS_eq]
        _ = ((n : ℚ) / (r : ℚ)) • (V * D * Vᵀ) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    -- Exact rank `r` via idempotent `((r : ℚ) / (n : ℚ)) • G`
    let P : Matrix (Fin n) (Fin n) ℚ := ((r : ℚ) / (n : ℚ)) • G
    have hP_idem : P * P = P := by
      dsimp only [P]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hG2, smul_smul]
      congr 1; field_simp [hnr, hnn]
    have hP_tr : P.trace = (r : ℚ) := by
      dsimp only [P]; rw [Matrix.trace_smul, smul_eq_mul, htrG]; field_simp [hnn]
    have hP_range : LinearMap.range P.mulVecLin = LinearMap.range G.mulVecLin := by
      ext w; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, P]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨((r : ℚ) / (n : ℚ)) • x, by rw [Matrix.smul_mulVec, Matrix.mulVec_smul]⟩
      · rintro ⟨x, rfl⟩
        refine ⟨((n : ℚ) / (r : ℚ)) • x, ?_⟩
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
        have h1 : ((r : ℚ) / (n : ℚ)) * ((n : ℚ) / (r : ℚ)) = 1 := by field_simp [hnr, hnn]
        rw [h1, one_smul]
    have hrank : Module.finrank ℚ (LinearMap.range G.mulVecLin) = r := by
      rw [← hP_range]; exact rat_finrank_of_idempotent P r hP_idem hP_tr
    exact ⟨hS_eq, hG2, hrank⟩
  refine ⟨hweighted, fun hdiag htr2 => ?_⟩
  have h1 : V * Matrix.diagonal (fun _ : Fin r => (1 : ℚ)) * Vᵀ = V * Vᵀ := by
    simp [Matrix.diagonal_one]
  obtain ⟨hS, hG2, hrank⟩ := hweighted (fun _ => 1) (fun _ => zero_lt_one)
    (by simpa [h1] using hdiag) (by simpa [h1] using htr2)
  rw [h1] at hG2 hrank
  refine ⟨?_, hG2, hrank⟩
  rw [hS]; ext a b
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_one]
  split_ifs <;> simp

/-! ### Section 2: Exact Conway-99 `OB(44, 99)` Bijection Theorem -/

/-- Common core: for ANY positive-weighted `44`-frame `G = V * diag(d) * Vᵀ` on `Fin 99`
(`∀ k, 0 < d k`) with `G_{ii} = 1`, `G_{ij} ∈ {-2/7, 1/28}` (`i ≠ j`), and `∑_i V i k = 0`,
the adjacency graph `G₀(i, j) ↔ i ≠ j ∧ G i j = -2/7` is a Conway-99 graph with
`G = (9 / 4 : ℚ) • Em4 G₀`, `G * G = (9 / 4 : ℚ) • G`, `rank G = 44`. -/
private lemma ob44_weighted_forward (V : Matrix (Fin 99) (Fin 44) ℚ) (d : Fin 44 → ℚ)
    (hd : ∀ k : Fin 44, 0 < d k)
    (G₀ : SimpleGraph (Fin 99)) [DecidableRel G₀.Adj]
    (hdiag : ∀ i : Fin 99, (V * Matrix.diagonal d * Vᵀ) i i = 1)
    (hoff : ∀ i j : Fin 99, i ≠ j →
      (V * Matrix.diagonal d * Vᵀ) i j = if G₀.Adj i j then (-2 : ℚ) / 7 else 1 / 28)
    (hsum : ∀ k : Fin 44, ∑ i : Fin 99, V i k = 0) :
    IsConway99 G₀ ∧
    V * Matrix.diagonal d * Vᵀ = (9 / 4 : ℚ) • Em4 G₀ ∧
    (V * Matrix.diagonal d * Vᵀ) * (V * Matrix.diagonal d * Vᵀ) =
      (9 / 4 : ℚ) • (V * Matrix.diagonal d * Vᵀ) ∧
    Vᵀ * V = Matrix.diagonal (fun k => (9 / 4 : ℚ) / d k) ∧
    Module.finrank ℚ (LinearMap.range (V * Matrix.diagonal d * Vᵀ).mulVecLin) = 44 := by
  let G : Matrix (Fin 99) (Fin 99) ℚ := V * Matrix.diagonal d * Vᵀ
  let A : Matrix (Fin 99) (Fin 99) ℚ := G₀.adjMatrix ℚ
  let J : Matrix (Fin 99) (Fin 99) ℚ := allOnesMatrix (Fin 99) ℚ
  -- 1. Linear formula `28 • G = 27 • 1 - 9 • A + J`
  have h28G : (28 : ℚ) • G = (27 : ℚ) • (1 : Matrix (Fin 99) (Fin 99) ℚ) - (9 : ℚ) • A + J := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, A, SimpleGraph.adjMatrix_apply, J, allOnesMatrix_apply]
    by_cases hij : i = j
    · subst hij
      dsimp only [G]; rw [hdiag i]; simp; norm_num
    · dsimp only [G]; rw [hoff i j hij]
      by_cases hadj : G₀.Adj i j
      · simp only [hij, hadj, ↓reduceIte]; norm_num
      · simp only [hij, hadj, ↓reduceIte]; norm_num
  -- 2. `G.mulVec 1 = 0`, forcing `14`-regularity
  have hG1 : G.mulVec (fun _ => 1) = 0 := by
    ext i
    have hG_assoc : G = V * (Matrix.diagonal d * Vᵀ) := Matrix.mul_assoc _ _ _
    rw [hG_assoc]
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
    have hentry : ∀ j : Fin 99, (V * (Matrix.diagonal d * Vᵀ)) i j =
        ∑ k : Fin 44, V i k * (d k * V j k) := fun j => by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => by rw [Matrix.diagonal_mul, Matrix.transpose_apply]
    simp_rw [hentry]
    have hswap : (∑ j : Fin 99, ∑ k : Fin 44, V i k * (d k * V j k)) =
        ∑ k : Fin 44, V i k * d k * ∑ j : Fin 99, V j k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hswap]
    exact Finset.sum_eq_zero fun k _ => by rw [hsum k, mul_zero]
  have hdeg : ∀ i : Fin 99, (G₀.neighborFinset i).card = 14 := by
    intro i
    have hrow : ((28 : ℚ) • G).mulVec (fun _ => 1) i = 0 := by
      rw [Matrix.smul_mulVec, hG1]; simp
    rw [h28G] at hrow
    have hA1 : A.mulVec (fun _ => 1) i = ((G₀.neighborFinset i).card : ℚ) := by
      simp only [A, Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, mul_one,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2; ext j; simp [SimpleGraph.mem_neighborFinset]
    have hJ1 : J.mulVec (fun _ => 1) i = 99 := by
      simp [J, Matrix.mulVec, dotProduct, allOnesMatrix_apply]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hA1, hJ1] at hrow
    have hq : ((G₀.neighborFinset i).card : ℚ) = 14 := by linarith
    exact_mod_cast hq
  -- 3. Compute `(G * G).trace = 99^2 / 44`
  have htr2 : (G * G).trace = ((99 : ℚ) ^ 2) / 44 := by
    have hGsym : ∀ i j : Fin 99, G i j = G j i := fun i j => by
      have ht : Gᵀ = G := by
        simp [G, Matrix.transpose_mul, Matrix.mul_assoc]
      exact congrArg (fun M : Matrix (Fin 99) (Fin 99) ℚ => M j i) ht
    rw [Matrix.trace]
    have hrow_sq : ∀ i : Fin 99, (G * G).diag i = 9 / 4 := fun i => by
      simp only [Matrix.diag, Matrix.mul_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hGii : G i i = 1 := hdiag i
      rw [hGii]
      have hrest : ∑ j ∈ (Finset.univ : Finset (Fin 99)).erase i, G i j * G j i = 5 / 4 := by
        have hpt : ∀ j ∈ (Finset.univ : Finset (Fin 99)).erase i, G i j * G j i =
            (if G₀.Adj i j then (4 : ℚ) / 49 else (1 : ℚ) / 784) := fun j hj => by
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          rw [hGsym j i]
          dsimp only [G]; rw [hoff i j hij]
          by_cases hadj : G₀.Adj i j <;> simp [hadj] <;> norm_num
        rw [Finset.sum_congr rfl hpt]
        have hsplit : ∀ j ∈ (Finset.univ : Finset (Fin 99)).erase i,
            (if G₀.Adj i j then (4 : ℚ) / 49 else (1 : ℚ) / 784) =
            (1 : ℚ) / 784 + (if G₀.Adj i j then (63 : ℚ) / 784 else 0) := fun j _ => by
          split_ifs <;> norm_num
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hflt : ((Finset.univ : Finset (Fin 99)).erase i).filter (fun j => G₀.Adj i j) =
            G₀.neighborFinset i := by
          ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => h.2, fun h => ⟨(G₀.ne_of_adj h).symm, h⟩⟩
        rw [hflt, hdeg i]; norm_num
      rw [hrest]; norm_num
    rw [Finset.sum_congr rfl fun i _ => hrow_sq i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  -- 4. Apply Theorem 1 (`rat_tight_frame_idempotent_of_trace_sq`)
  obtain ⟨hVTV, hG2, hrank⟩ :=
    (rat_tight_frame_idempotent_of_trace_sq (by decide : 0 < 99) (by decide : 0 < 44) V).1
      d hd hdiag htr2
  -- 5. Deduce `A² + A = 12 I + 2 J`, hence `λ = 1, μ = 2`, hence `IsConway99 G₀`!
  have hAJ : A * J = (14 : ℚ) • J := by
    ext i j
    simp only [A, J, Matrix.mul_apply, SimpleGraph.adjMatrix_apply, allOnesMatrix_apply,
      Matrix.smul_apply, smul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hflt : (Finset.univ : Finset (Fin 99)).filter (fun k => G₀.Adj i k) = G₀.neighborFinset i := by
      ext k; simp [SimpleGraph.mem_neighborFinset]
    rw [hflt, hdeg i]; norm_num
  have hJA : J * A = (14 : ℚ) • J := by
    have ht := congrArg Matrix.transpose hAJ
    have hJt : Jᵀ = J := by ext i j; simp [J, allOnesMatrix_apply]
    rw [Matrix.transpose_mul, Matrix.transpose_smul, hJt, G₀.isSymm_adjMatrix] at ht
    exact ht
  have hJJ : J * J = (99 : ℚ) • J := by
    ext i j; simp [J, Matrix.mul_apply, allOnesMatrix_apply]
  have h784 : ((28 : ℚ) • G) * ((28 : ℚ) • G) = (63 : ℚ) • ((28 : ℚ) • G) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hG2, smul_smul, smul_smul]
    congr 1; norm_num
  rw [h28G] at h784
  have hA2_eq : A * A + A = (12 : ℚ) • (1 : Matrix (Fin 99) (Fin 99) ℚ) + (2 : ℚ) • J := by
    have hexp : ((27 : ℚ) • (1 : Matrix (Fin 99) (Fin 99) ℚ) - (9 : ℚ) • A + J) *
        ((27 : ℚ) • (1 : Matrix (Fin 99) (Fin 99) ℚ) - (9 : ℚ) • A + J) =
        (729 : ℚ) • (1 : Matrix (Fin 99) (Fin 99) ℚ) - (486 : ℚ) • A +
          (81 : ℚ) • (A * A) - (99 : ℚ) • J := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul, hAJ, hJA, hJJ]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp] at h784
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 99) (Fin 99) ℚ => M i j) h784
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linarith
  have hA2_cn : ∀ i j : Fin 99, (A * A) i j =
      ((G₀.neighborFinset i ∩ G₀.neighborFinset j).card : ℚ) := fun i j => by
    simp only [A, Matrix.mul_apply, SimpleGraph.adjMatrix_apply]
    have hpt : ∀ k : Fin 99, (if G₀.Adj i k then (1 : ℚ) else 0) * (if G₀.Adj k j then 1 else 0) =
        if k ∈ G₀.neighborFinset i ∩ G₀.neighborFinset j then 1 else 0 := fun k => by
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, G₀.adj_comm k j]
      by_cases h1 : G₀.Adj i k <;> by_cases h2 : G₀.Adj j k <;> simp [h1, h2]
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; congr 1; ext k; simp
  have hsrg : IsConwayFamily G₀ 14 := {
    deg := hdeg
    adj_common := fun {i j} hadj => by
      have hij := congrArg (fun M : Matrix (Fin 99) (Fin 99) ℚ => M i j) hA2_eq
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        G₀.ne_of_adj hadj, ↓reduceIte, mul_zero, zero_add, hA2_cn i j, A,
        SimpleGraph.adjMatrix_apply, hadj, J, allOnesMatrix_apply] at hij
      have hq : ((G₀.neighborFinset i ∩ G₀.neighborFinset j).card : ℚ) = 1 := by linarith
      exact_mod_cast hq
    nonadj_common := fun {i j} hne hnadj => by
      have hij := congrArg (fun M : Matrix (Fin 99) (Fin 99) ℚ => M i j) hA2_eq
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        hne, ↓reduceIte, mul_zero, zero_add, hA2_cn i j, A,
        SimpleGraph.adjMatrix_apply, hnadj, J, allOnesMatrix_apply] at hij
      have hq : ((G₀.neighborFinset i ∩ G₀.neighborFinset j).card : ℚ) = 2 := by linarith
      exact_mod_cast hq
  }
  have hC99 : IsConway99 G₀ := {
    card_eq := Fintype.card_fin 99
    srg := hsrg
  }
  have hG_Em4 : G = (9 / 4 : ℚ) • Em4 G₀ := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 99) (Fin 99) ℚ => M i j) h28G
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, A, J, allOnesMatrix_apply, Em4] at hij ⊢
    linarith
  have hVTV' : Vᵀ * V = Matrix.diagonal (fun k => (9 / 4 : ℚ) / d k) := by
    rw [hVTV]; ext a b; simp only [Matrix.diagonal_apply]
    split_ifs <;> ring
  have hG2' : G * G = (9 / 4 : ℚ) • G := by
    rw [hG2]; congr 1; norm_num
  exact ⟨hC99, hG_Em4, hG2', hVTV', hrank⟩

/-- **Theorem 2 (`conway99_ob44_tight_frame_iff` — Exact Conway-99 `OB(44, 99)` Bijection):**
For **ANY** `V : Matrix (Fin 99) (Fin 44) ℚ` with `G := V * Vᵀ`:
1. The following three statements are equivalent:
   - (a) `(∀ i, G i i = 1) ∧ (∀ i ≠ j, G i j = -2/7 ∨ G i j = 1/28) ∧ (∀ k, ∑ i, V i k = 0)`;
   - (b) `(∀ i, G i i = 1) ∧ ob44Energy V = 0`;
   - (c) `IsConway99 (ob44Graph V) ∧ G = (9 / 4 : ℚ) • Em4 (ob44Graph V)`;
2. Whenever (a)–(c) hold, `G.mulVec (fun _ => 1) = 0`, `G * G = (9 / 4 : ℚ) • G`,
   `Vᵀ * V = (9 / 4 : ℚ) • (1 : Matrix (Fin 44) (Fin 44) ℚ)`, and
   `Module.finrank ℚ (LinearMap.range G.mulVecLin) = 44`. -/
theorem conway99_ob44_tight_frame_iff (V : Matrix (Fin 99) (Fin 44) ℚ) :
    let G := V * Vᵀ
    (((∀ i : Fin 99, G i i = 1) ∧
      (∀ i j : Fin 99, i ≠ j → G i j = (-2 : ℚ) / 7 ∨ G i j = 1 / 28) ∧
      (∀ k : Fin 44, ∑ i : Fin 99, V i k = 0)) ↔
     ((∀ i : Fin 99, G i i = 1) ∧ ob44Energy V = 0)) ∧
    (((∀ i : Fin 99, G i i = 1) ∧
      (∀ i j : Fin 99, i ≠ j → G i j = (-2 : ℚ) / 7 ∨ G i j = 1 / 28) ∧
      (∀ k : Fin 44, ∑ i : Fin 99, V i k = 0)) ↔
     (IsConway99 (ob44Graph V) ∧ G = (9 / 4 : ℚ) • Em4 (ob44Graph V))) ∧
    (((∀ i : Fin 99, G i i = 1) ∧
      (∀ i j : Fin 99, i ≠ j → G i j = (-2 : ℚ) / 7 ∨ G i j = 1 / 28) ∧
      (∀ k : Fin 44, ∑ i : Fin 99, V i k = 0)) →
      G.mulVec (fun _ => 1) = 0 ∧
      G * G = (9 / 4 : ℚ) • G ∧
      Vᵀ * V = (9 / 4 : ℚ) • (1 : Matrix (Fin 44) (Fin 44) ℚ) ∧
      Module.finrank ℚ (LinearMap.range G.mulVecLin) = 44) := by
  let G := V * Vᵀ
  have h1 : V * Matrix.diagonal (fun _ : Fin 44 => (1 : ℚ)) * Vᵀ = G := by
    simp [G, Matrix.diagonal_one]
  -- Equivalence (a) ↔ (b)
  have hab : ((∀ i : Fin 99, G i i = 1) ∧
      (∀ i j : Fin 99, i ≠ j → G i j = (-2 : ℚ) / 7 ∨ G i j = 1 / 28) ∧
      (∀ k : Fin 44, ∑ i : Fin 99, V i k = 0)) ↔
      ((∀ i : Fin 99, G i i = 1) ∧ ob44Energy V = 0) := by
    constructor
    · rintro ⟨hdiag, hoff, hsum⟩
      refine ⟨hdiag, ?_⟩
      dsimp only [ob44Energy]
      have hs1 : ∑ i : Fin 99, ∑ j : Fin 99,
          (if i ≠ j then (G i j + (2 : ℚ) / 7) ^ 2 * (G i j - (1 : ℚ) / 28) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          by_cases hij : i ≠ j
          · rw [ite_eq_left hij]
            rcases hoff i j hij with h | h <;> rw [h] <;> norm_num
          · exact ite_eq_right hij
      have hs2 : ∑ k : Fin 44, (∑ i : Fin 99, V i k) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hsum k]; norm_num
      change (∑ i : Fin 99, ∑ j : Fin 99,
        if i ≠ j then (G i j + (2 : ℚ) / 7) ^ 2 * (G i j - (1 : ℚ) / 28) ^ 2 else 0) +
        ∑ k : Fin 44, (∑ i : Fin 99, V i k) ^ 2 = 0
      rw [hs1, hs2, add_zero]
    · rintro ⟨hdiag, he0⟩
      dsimp only [ob44Energy] at he0
      have hnn1 : 0 ≤ ∑ i : Fin 99, ∑ j : Fin 99,
          if i ≠ j then (G i j + (2 : ℚ) / 7) ^ 2 * (G i j - (1 : ℚ) / 28) ^ 2 else 0 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
          split_ifs; exact mul_nonneg (sq_nonneg _) (sq_nonneg _); exact le_rfl
      have hnn2 : 0 ≤ ∑ k : Fin 44, (∑ i : Fin 99, V i k) ^ 2 :=
        Finset.sum_nonneg fun k _ => sq_nonneg _
      have hs1 : ∑ i : Fin 99, ∑ j : Fin 99,
          (if i ≠ j then (G i j + (2 : ℚ) / 7) ^ 2 * (G i j - (1 : ℚ) / 28) ^ 2 else 0) = 0 := by
        change (∑ i : Fin 99, ∑ j : Fin 99,
          if i ≠ j then (G i j + (2 : ℚ) / 7) ^ 2 * (G i j - (1 : ℚ) / 28) ^ 2 else 0) +
          ∑ k : Fin 44, (∑ i : Fin 99, V i k) ^ 2 = 0 at he0
        linarith
      have hs2 : ∑ k : Fin 44, (∑ i : Fin 99, V i k) ^ 2 = 0 := by
        change (∑ i : Fin 99, ∑ j : Fin 99,
          if i ≠ j then (G i j + (2 : ℚ) / 7) ^ 2 * (G i j - (1 : ℚ) / 28) ^ 2 else 0) +
          ∑ k : Fin 44, (∑ i : Fin 99, V i k) ^ 2 = 0 at he0
        linarith
      refine ⟨hdiag, fun i j hij => ?_, fun k => ?_⟩
      · have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
          Finset.sum_nonneg fun j' _ => by
            split_ifs; exact mul_nonneg (sq_nonneg _) (sq_nonneg _); exact le_rfl).mp hs1 i (Finset.mem_univ i)
        have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => by
          split_ifs; exact mul_nonneg (sq_nonneg _) (sq_nonneg _); exact le_rfl).mp hi0 j (Finset.mem_univ j)
        rw [ite_eq_left hij] at hij0
        rcases mul_eq_zero.mp hij0 with h | h
        · left; have := sq_eq_zero_iff.mp h; linarith
        · right; have := sq_eq_zero_iff.mp h; linarith
      · have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ => sq_nonneg _).mp hs2 k (Finset.mem_univ k)
        exact sq_eq_zero_iff.mp hk0
  -- Forward (a) ⇒ (c) and extra properties
  have hfwd : ((∀ i : Fin 99, G i i = 1) ∧
      (∀ i j : Fin 99, i ≠ j → G i j = (-2 : ℚ) / 7 ∨ G i j = 1 / 28) ∧
      (∀ k : Fin 44, ∑ i : Fin 99, V i k = 0)) →
      IsConway99 (ob44Graph V) ∧ G = (9 / 4 : ℚ) • Em4 (ob44Graph V) ∧
      G.mulVec (fun _ => 1) = 0 ∧ G * G = (9 / 4 : ℚ) • G ∧
      Vᵀ * V = (9 / 4 : ℚ) • (1 : Matrix (Fin 44) (Fin 44) ℚ) ∧
      Module.finrank ℚ (LinearMap.range G.mulVecLin) = 44 := by
    rintro ⟨hdiag, hoff, hsum⟩
    have hoff_if : ∀ i j : Fin 99, i ≠ j →
        (V * Matrix.diagonal (fun _ : Fin 44 => (1 : ℚ)) * Vᵀ) i j =
          if (ob44Graph V).Adj i j then (-2 : ℚ) / 7 else 1 / 28 := by
      intro i j hij
      rw [h1]
      rcases hoff i j hij with h | h
      · have hadj : (ob44Graph V).Adj i j := ⟨hij, h⟩
        rw [ite_eq_left hadj, h]
      · have hnadj : ¬ (ob44Graph V).Adj i j := fun ⟨_, hm⟩ => by linarith
        rw [ite_eq_right hnadj, h]
    obtain ⟨hC99, hEm4, hG2, hVTV, hrank⟩ :=
      ob44_weighted_forward V (fun _ => 1) (fun _ => zero_lt_one) (ob44Graph V)
        (by simpa [h1] using hdiag) hoff_if hsum
    rw [h1] at hEm4 hG2 hrank
    have hG1 : G.mulVec (fun _ => 1) = 0 := by
      ext i
      simp only [G, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        mul_one, Pi.zero_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ => by
        rw [← Finset.mul_sum, hsum k, mul_zero]
    have hVTV1 : Vᵀ * V = (9 / 4 : ℚ) • (1 : Matrix (Fin 44) (Fin 44) ℚ) := by
      rw [hVTV]; ext a b
      simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, div_one]
      split_ifs <;> simp
    exact ⟨hC99, hEm4, hG1, hG2, hVTV1, hrank⟩
  -- Backward (c) ⇒ (a)
  have hbwd : (IsConway99 (ob44Graph V) ∧ G = (9 / 4 : ℚ) • Em4 (ob44Graph V)) →
      (∀ i : Fin 99, G i i = 1) ∧
      (∀ i j : Fin 99, i ≠ j → G i j = (-2 : ℚ) / 7 ∨ G i j = 1 / 28) ∧
      (∀ k : Fin 44, ∑ i : Fin 99, V i k = 0) := by
    rintro ⟨hC99, hEm4⟩
    have hdiag : ∀ i : Fin 99, G i i = 1 := fun i => by
      rw [hEm4]
      simp [Em4, SimpleGraph.adjMatrix_apply, allOnesMatrix_apply]; norm_num
    have hoff : ∀ i j : Fin 99, i ≠ j → G i j = (-2 : ℚ) / 7 ∨ G i j = 1 / 28 := fun i j hij => by
      rw [hEm4]
      by_cases hadj : (ob44Graph V).Adj i j
      · left; simp [Em4, SimpleGraph.adjMatrix_apply, allOnesMatrix_apply, hij, hadj]; norm_num
      · right; simp [Em4, SimpleGraph.adjMatrix_apply, allOnesMatrix_apply, hij, hadj]; norm_num
    have hsum : ∀ k : Fin 44, ∑ i : Fin 99, V i k = 0 := by
      have hEm4_1 : (Em4 (ob44Graph V)).mulVec (fun _ => 1) = 0 := by
        obtain ⟨_, _, _, _, _, hvg_1, _, _, _, _, _, hGv_eq, _⟩ := conway99_vertexGram_properties hC99
        ext i
        have h63 : ((63 : ℚ) • Em4 (ob44Graph V)).mulVec (fun _ => 1) i = 0 := by
          rw [← hGv_eq]
          have hi := congrFun hvg_1 i
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, mul_one, Pi.zero_apply] at hi ⊢
          exact_mod_cast hi
        simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h63 ⊢
        linarith
      have hG1 : G.mulVec (fun _ => 1) = 0 := by
        rw [hEm4, Matrix.smul_mulVec, hEm4_1, smul_zero]
      have hsq0 : ∑ k : Fin 44, (∑ i : Fin 99, V i k) ^ 2 = 0 := by
        have h1G1 : (fun _ : Fin 99 => (1 : ℚ)) ⬝ᵥ G.mulVec (fun _ => 1) = 0 := by
          rw [hG1, dotProduct_zero]
        have hrew : (fun _ : Fin 99 => (1 : ℚ)) ⬝ᵥ G.mulVec (fun _ => 1) =
            ∑ k : Fin 44, (∑ i : Fin 99, V i k) ^ 2 := by
          simp only [G, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
            one_mul, mul_one, sq]
          calc ∑ i : Fin 99, ∑ j : Fin 99, ∑ k : Fin 44, V i k * V j k
              = ∑ i : Fin 99, ∑ k : Fin 44, ∑ j : Fin 99, V i k * V j k :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ k : Fin 44, ∑ i : Fin 99, ∑ j : Fin 99, V i k * V j k := Finset.sum_comm
            _ = ∑ k : Fin 44, (∑ i : Fin 99, V i k) * ∑ j : Fin 99, V j k :=
                  Finset.sum_congr rfl fun k _ => by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        linarith
      intro k
      have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ => sq_nonneg _).mp hsq0 k (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hk0
    exact ⟨hdiag, hoff, hsum⟩
  exact ⟨hab, ⟨fun h => ⟨(hfwd h).1, (hfwd h).2.1⟩, hbwd⟩, fun h => (hfwd h).2.2⟩

/-! ### Section 3: Pure-`ℚ` Gram–Schmidt & Graph-Level Existence Bijection -/

private lemma rat_dot_self_pos {n : ℕ} {v : Fin n → ℚ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  refine lt_of_le_of_ne hnn fun h0 => hv ?_
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (v i)).mp h0.symm
  funext i
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

/-- Pure-`ℚ` Gram–Schmidt orthogonalization of any `m` linearly independent vectors in `Fin n → ℚ`. -/
private lemma rat_gram_schmidt {n : ℕ} (W : Submodule ℚ (Fin n → ℚ)) :
    ∀ {m : ℕ} (b : Fin m → Fin n → ℚ),
      (∀ i, b i ∈ W) → LinearIndependent ℚ b →
      ∃ u : Fin m → Fin n → ℚ,
        (∀ i, u i ∈ W) ∧
        (∀ i, u i ≠ 0) ∧
        (∀ i j, i ≠ j → u i ⬝ᵥ u j = 0) ∧
        Submodule.span ℚ (Set.range u) = Submodule.span ℚ (Set.range b) := by
  intro m
  induction m with
  | zero =>
    intro b _ _
    exact ⟨b, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, rfl⟩
  | succ k ih =>
    intro b hbW hli
    let b' : Fin k → Fin n → ℚ := fun i => b i.castSucc
    have hb'W : ∀ i, b' i ∈ W := fun i => hbW i.castSucc
    have hli' : LinearIndependent ℚ b' :=
      hli.comp Fin.castSucc (Fin.castSucc_injective k)
    obtain ⟨u', hu'W, hu'ne, hu'orth, hu'span⟩ := ih b' hb'W hli'
    let blast : Fin n → ℚ := b (Fin.last k)
    let proj : Fin n → ℚ := ∑ i : Fin k, ((blast ⬝ᵥ u' i) / (u' i ⬝ᵥ u' i)) • u' i
    let ulast : Fin n → ℚ := blast - proj
    let u : Fin (k + 1) → Fin n → ℚ := Fin.snoc u' ulast
    have hproj_mem : proj ∈ Submodule.span ℚ (Set.range u') :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hu'subW : Submodule.span ℚ (Set.range u') ≤ W :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hu'W i)
    have hulast_W : ulast ∈ W := W.sub_mem (hbW (Fin.last k)) (hu'subW hproj_mem)
    have hulast_ne : ulast ≠ 0 := by
      intro h0
      have hbl_eq : blast = proj := sub_eq_zero.mp h0
      have hbl_mem : blast ∈ Submodule.span ℚ (Set.range b') := by
        rw [← hu'span, hbl_eq]; exact hproj_mem
      have hnot : b (Fin.last k) ∉ Submodule.span ℚ (b '' (Set.univ \ {Fin.last k})) := by
        have h := linearIndependent_iff_notMem_span.mp hli (Fin.last k)
        exact h
      apply hnot
      have hsub : Set.range b' ⊆ b '' (Set.univ \ {Fin.last k}) := by
        rintro _ ⟨i, rfl⟩
        exact ⟨i.castSucc, ⟨Set.mem_univ _, Fin.castSucc_ne_last i⟩, rfl⟩
      exact Submodule.span_mono hsub hbl_mem
    have hulast_orth : ∀ i : Fin k, ulast ⬝ᵥ u' i = 0 := fun i => by
      dsimp only [ulast, proj]
      rw [sub_dotProduct, sum_dotProduct, Finset.sum_eq_single i]
      · rw [smul_dotProduct, smul_eq_mul]
        have hpos : u' i ⬝ᵥ u' i ≠ 0 := ne_of_gt (rat_dot_self_pos (hu'ne i))
        field_simp [hpos]; ring
      · intro j _ hji
        rw [smul_dotProduct, smul_eq_mul, hu'orth j i hji, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    have huW : ∀ i : Fin (k + 1), u i ∈ W := Fin.lastCases (by simpa [u] using hulast_W) (fun i => by
      simpa [u, Fin.snoc_castSucc] using hu'W i)
    have hune : ∀ i : Fin (k + 1), u i ≠ 0 := Fin.lastCases (by simpa [u] using hulast_ne) (fun i => by
      simpa [u, Fin.snoc_castSucc] using hu'ne i)
    have huorth : ∀ i j : Fin (k + 1), i ≠ j → u i ⬝ᵥ u j = 0 := by
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro j
        refine Fin.lastCases (fun h => (h rfl).elim) (fun j' _ => ?_) j
        simpa [u, Fin.snoc_last, Fin.snoc_castSucc] using hulast_orth j'
      · intro j
        refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j
        · rw [dotProduct_comm]
          simpa [u, Fin.snoc_last, Fin.snoc_castSucc] using hulast_orth i'
        · have hne' : i' ≠ j' := fun h => hij' (congrArg Fin.castSucc h)
          simpa [u, Fin.snoc_castSucc] using hu'orth i' j' hne'
    have hspan : Submodule.span ℚ (Set.range u) = Submodule.span ℚ (Set.range b) := by
      have hru : Set.range u = insert ulast (Set.range u') := by
        ext x; simp only [Set.mem_range, Set.mem_insert_iff]
        constructor
        · rintro ⟨i, rfl⟩
          refine Fin.lastCases (Or.inl (by simp [u])) (fun i' => Or.inr ⟨i', by simp [u]⟩) i
        · rintro (rfl | ⟨i', rfl⟩)
          · exact ⟨Fin.last k, by simp [u]⟩
          · exact ⟨i'.castSucc, by simp [u]⟩
      have hrb : Set.range b = insert blast (Set.range b') := by
        ext x; simp only [Set.mem_range, Set.mem_insert_iff]
        constructor
        · rintro ⟨i, rfl⟩
          refine Fin.lastCases (Or.inl rfl) (fun i' => Or.inr ⟨i', rfl⟩) i
        · rintro (rfl | ⟨i', rfl⟩)
          · exact ⟨Fin.last k, rfl⟩
          · exact ⟨i'.castSucc, rfl⟩
      rw [hru, hrb, Submodule.span_insert, Submodule.span_insert, hu'span]
      apply le_antisymm
      · refine sup_le ?_ le_sup_right
        rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self blast))
          (Submodule.mem_sup_right (hu'span ▸ hproj_mem))
      · refine sup_le ?_ le_sup_right
        rw [Submodule.span_singleton_le_iff_mem]
        have hbl : blast = ulast + proj := by dsimp only [ulast]; abel
        rw [hbl]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self ulast))
          (Submodule.mem_sup_right (hu'span ▸ hproj_mem))
    exact ⟨u, huW, hune, huorth, hspan⟩

/-- **Theorem 3 (`conway99_iff_exists_rat_weighted_ob44_frame` — Graph-Level Pure-`ℚ` Bijection):**
For **ANY** `G₀ : SimpleGraph (Fin 99)`:
`IsConway99 G₀` **IFF** there exist a `99 × 44` rational matrix `V` and positive rational weights
`d : Fin 44 → ℚ` (`∀ k, 0 < d k`) such that `G := V * Matrix.diagonal d * Vᵀ` satisfies:
- `∀ i, G i i = 1`,
- `∀ i j, i ≠ j → G i j = if G₀.Adj i j then (-2 : ℚ) / 7 else 1 / 28`,
- `∀ k, ∑ i, V i k = 0`
(and in that case `G = (9 / 4 : ℚ) • Em4 G₀`, `G * G = (9 / 4 : ℚ) • G`,
`Vᵀ * V = Matrix.diagonal (fun k => (9 / 4 : ℚ) / d k)`, and `rank G = 44`). -/
theorem conway99_iff_exists_rat_weighted_ob44_frame (G₀ : SimpleGraph (Fin 99)) [DecidableRel G₀.Adj] :
    IsConway99 G₀ ↔
      ∃ (V : Matrix (Fin 99) (Fin 44) ℚ) (d : Fin 44 → ℚ),
        (∀ k : Fin 44, 0 < d k) ∧
        (∀ i : Fin 99, (V * Matrix.diagonal d * Vᵀ) i i = 1) ∧
        (∀ i j : Fin 99, i ≠ j →
          (V * Matrix.diagonal d * Vᵀ) i j = if G₀.Adj i j then (-2 : ℚ) / 7 else 1 / 28) ∧
        (∀ k : Fin 44, ∑ i : Fin 99, V i k = 0) := by
  constructor
  · intro hC99
    let E : Matrix (Fin 99) (Fin 99) ℚ := Em4 G₀
    let GvQ : Matrix (Fin 99) (Fin 99) ℚ := (vertexGram G₀).map (Int.cast : ℤ → ℚ)
    obtain ⟨hvg_sym, _, _, _, _, hvg_1, _, _, hvg_sq, _, _, hGv_eq, hGv_rank⟩ :=
      conway99_vertexGram_properties hC99
    have hE_range : LinearMap.range E.mulVecLin = LinearMap.range GvQ.mulVecLin := by
      ext w; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, E, GvQ, hGv_eq]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨((63 : ℚ)⁻¹) • x, by rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]; norm_num⟩
      · rintro ⟨x, rfl⟩
        exact ⟨(63 : ℚ) • x, by rw [Matrix.smul_mulVec, Matrix.mulVec_smul]⟩
    have hE_rank : Module.finrank ℚ (LinearMap.range E.mulVecLin) = 44 := by
      rw [hE_range]; exact hGv_rank
    have hE_sym : Eᵀ = E := by
      have hsym : GvQᵀ = GvQ := by
        ext i j; simp only [GvQ, Matrix.transpose_apply, Matrix.map_apply]
        exact congrArg (Int.cast : ℤ → ℚ)
          (congrArg (fun M : Matrix (Fin 99) (Fin 99) ℤ => M i j) hvg_sym)
      rw [show GvQ = (63 : ℚ) • E from hGv_eq, Matrix.transpose_smul] at hsym
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 99) (Fin 99) ℚ => M i j) hsym
      simp only [Matrix.smul_apply, smul_eq_mul] at hij; linarith
    have hE_idem : E * E = E := by
      have hsq : GvQ * GvQ = (63 : ℚ) • GvQ := by
        ext i j
        have hij := congrArg (fun M : Matrix (Fin 99) (Fin 99) ℤ => M i j) hvg_sq
        simp only [Matrix.mul_apply, Matrix.smul_apply, zsmul_eq_mul] at hij
        simp only [GvQ, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
        exact_mod_cast hij
      rw [show GvQ = (63 : ℚ) • E from hGv_eq, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, smul_smul] at hsq
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 99) (Fin 99) ℚ => M i j) hsq
      simp only [Matrix.smul_apply, smul_eq_mul] at hij; linarith
    -- Take a `ℚ`-basis of `W := range E.mulVecLin` (dimension `44`) and orthogonalize via Gram–Schmidt
    let W := LinearMap.range E.mulVecLin
    let bW := Module.finBasisOfFinrankEq ℚ W hE_rank
    let b : Fin 44 → Fin 99 → ℚ := fun k => (bW k).1
    have hbW : ∀ k, b k ∈ W := fun k => (bW k).2
    have hli : LinearIndependent ℚ b := by
      have h := bW.linearIndependent
      exact LinearIndependent.map' h W.subtype (Submodule.ker_subtype W)
    obtain ⟨u, huW, hune, huorth, huspan⟩ := rat_gram_schmidt W b hbW hli
    have hu_span_W : Submodule.span ℚ (Set.range u) = W := by
      rw [huspan]
      apply le_antisymm
      · exact Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hbW k)
      · intro w hw
        have hrepr := bW.sum_repr ⟨w, hw⟩
        have hval : w = ∑ k : Fin 44, bW.repr ⟨w, hw⟩ k • b k := by
          have hsub := congrArg W.subtype hrepr
          rw [map_sum] at hsub
          simpa [b] using hsub.symm
        rw [hval]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    -- Construct `V i k := u k i` and `d k := (9 / 4 : ℚ) / (u k ⬝ᵥ u k)`
    let V : Matrix (Fin 99) (Fin 44) ℚ := Matrix.of fun i k => u k i
    let d : Fin 44 → ℚ := fun k => (9 / 4 : ℚ) / (u k ⬝ᵥ u k)
    have hd_pos : ∀ k : Fin 44, 0 < d k := fun k =>
      div_pos (by norm_num) (rat_dot_self_pos (hune k))
    -- Prove `V * diag(d) * Vᵀ = (9 / 4) • E` by checking action on all vectors `x = E x + (x - E x)`!
    let c : Fin 44 → ℚ := fun k => (1 : ℚ) / (u k ⬝ᵥ u k)
    let P : Matrix (Fin 99) (Fin 99) ℚ :=
      V * Matrix.diagonal c * Vᵀ
    have hP_apply : ∀ x : Fin 99 → ℚ,
        P.mulVec x = ∑ k : Fin 44, ((u k ⬝ᵥ x) / (u k ⬝ᵥ u k)) • u k := fun x => by
      ext i
      have hP_assoc : P = V * (Matrix.diagonal c * Vᵀ) :=
        Matrix.mul_assoc _ _ _
      have hentry : ∀ j : Fin 99,
          (V * (Matrix.diagonal c * Vᵀ)) i j =
            ∑ k : Fin 44, u k i * (c k * u k j) := fun j => by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => by
          rw [Matrix.diagonal_mul, Matrix.transpose_apply]; rfl
      rw [hP_assoc, Matrix.mulVec, dotProduct]
      simp_rw [hentry, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [c, dotProduct]
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hP_eq_E : P = E := by
      have hmul : ∀ x : Fin 99 → ℚ, P.mulVec x = E.mulVec x := by
        intro x
        have hEx_mem : E.mulVec x ∈ Submodule.span ℚ (Set.range u) := hu_span_W.symm ▸ ⟨x, rfl⟩
        -- For every `k`, `u k ∈ range E`, so `E.mulVec (u k) = u k`
        have hEu : ∀ k : Fin 44, E.mulVec (u k) = u k := fun k => by
          obtain ⟨y, hy⟩ := huW k
          change E.mulVec y = u k at hy
          rw [← hy, Matrix.mulVec_mulVec, hE_idem]
        -- Therefore `u k ⬝ᵥ (x - E x) = 0`, so `P (x - E x) = 0`!
        have hdot_eq : ∀ k : Fin 44, u k ⬝ᵥ x = u k ⬝ᵥ E.mulVec x := fun k => by
          calc u k ⬝ᵥ x = (E.mulVec (u k)) ⬝ᵥ x := by rw [hEu k]
            _ = (Eᵀ.mulVec (u k)) ⬝ᵥ x := by rw [hE_sym]
            _ = u k ⬝ᵥ E.mulVec x := by rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
        -- Write `E.mulVec x = ∑ c_k • u k` and evaluate `P` on each `u k`
        have hP_u : ∀ k : Fin 44, P.mulVec (u k) = u k := fun k => by
          rw [hP_apply, Finset.sum_eq_single k]
          · have hpos : u k ⬝ᵥ u k ≠ 0 := ne_of_gt (rat_dot_self_pos (hune k))
            rw [div_self hpos, one_smul]
          · intro j _ hjk; rw [huorth j k hjk, zero_div, zero_smul]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        have hP_on_span : ∀ w ∈ Submodule.span ℚ (Set.range u), P.mulVec w = w := by
          intro w hw
          refine Submodule.span_induction (p := fun w _ => P.mulVec w = w)
            (by rintro _ ⟨k, rfl⟩; exact hP_u k)
            (by simp)
            (fun a b _ _ ha hb => by rw [Matrix.mulVec_add, ha, hb])
            (fun c a _ ha => by rw [Matrix.mulVec_smul, ha]) hw
        have hP_x_eq : P.mulVec x = P.mulVec (E.mulVec x) := by
          rw [hP_apply x, hP_apply (E.mulVec x)]
          exact Finset.sum_congr rfl fun k _ => by rw [hdot_eq k]
        rw [hP_x_eq, hP_on_span (E.mulVec x) hEx_mem]
      ext i j
      have h := congrFun (hmul (Pi.single j 1)) i
      simpa [Matrix.mulVec_single] using h
    have hG_eq : V * Matrix.diagonal d * Vᵀ = (9 / 4 : ℚ) • E := by
      have hd_smul : Matrix.diagonal d = (9 / 4 : ℚ) • Matrix.diagonal c := by
        ext a b; simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, d, c]
        split_ifs <;> ring
      rw [hd_smul, Matrix.mul_smul, Matrix.smul_mul]
      exact congrArg ((9 / 4 : ℚ) • ·) hP_eq_E
    have hdiag : ∀ i : Fin 99, (V * Matrix.diagonal d * Vᵀ) i i = 1 := fun i => by
      rw [hG_eq]
      simp [E, Em4, SimpleGraph.adjMatrix_apply, allOnesMatrix_apply]; norm_num
    have hoff : ∀ i j : Fin 99, i ≠ j →
        (V * Matrix.diagonal d * Vᵀ) i j = if G₀.Adj i j then (-2 : ℚ) / 7 else 1 / 28 := fun i j hij => by
      rw [hG_eq]
      by_cases hadj : G₀.Adj i j <;>
        simp [E, Em4, SimpleGraph.adjMatrix_apply, allOnesMatrix_apply, hij, hadj] <;> norm_num
    have hsum : ∀ k : Fin 44, ∑ i : Fin 99, V i k = 0 := fun k => by
      obtain ⟨y, hy⟩ := huW k
      change E.mulVec y = u k at hy
      have hE1 : E.mulVec (fun _ => 1) = 0 := by
        ext i
        have h63 : ((63 : ℚ) • E).mulVec (fun _ => 1) i = 0 := by
          rw [← hGv_eq]
          have hi := congrFun hvg_1 i
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, mul_one, Pi.zero_apply] at hi ⊢
          exact_mod_cast hi
        simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h63 ⊢
        linarith
      have hdot : (fun _ : Fin 99 => (1 : ℚ)) ⬝ᵥ u k = 0 := by
        calc (fun _ : Fin 99 => (1 : ℚ)) ⬝ᵥ u k
            = (fun _ : Fin 99 => (1 : ℚ)) ⬝ᵥ E.mulVec y := by rw [← hy]
          _ = (Eᵀ.mulVec (fun _ => 1)) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = 0 := by rw [hE_sym, hE1, zero_dotProduct]
      simpa [V, dotProduct] using hdot
    exact ⟨V, d, hd_pos, hdiag, hoff, hsum⟩
  · rintro ⟨V, d, hd, hdiag, hoff, hsum⟩
    exact (ob44_weighted_forward V d hd G₀ hdiag hoff hsum).1

end BurerMonteiroDefs

end Graphs.Conway99
