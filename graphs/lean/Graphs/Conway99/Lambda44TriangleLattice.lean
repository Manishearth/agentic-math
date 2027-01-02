import Graphs.Common.TraceRank
import Graphs.Conway99.TriangleShellPrismCut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 Even Rank-44 Triangle Lattice `Λ₄₄` (`V5-6`)

Formalizes the vertex `-4`-eigenspace Gram matrix `G_v = 27 I - 9 A + J`, the `231`-triangle even
integral Gram matrix `G_T` (`Λ₄₄`), exact incidence / frame / duality identities (`Mᵀ M = 7 I + A`,
`9 G_T = M G_v Mᵀ`, `G_T² = 21 G_T`, `3 Mᵀ G_T = G_v Mᵀ`, `Mᵀ G_T M = G_v`, `21 Λ* ⊆ Λ`,
`3 Λ ⊆ Λ_u ⊆ Λ`), the exact disjoint-triangle cross-edge profile `(32 - p, 144 + 3p, 36 - 3p, p)`,
and mod-`p` (`p ∤ 21`, `p = 2, 3, 7`) rank and structure laws on **ANY** Conway-99 graph
`G = srg(99, 14, 1, 2)` (**zero symmetry, zero `#L₂(3) = 0`, zero floating point, zero `ℝ`,
zero `native_decide`, zero `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`**):

1. **Vertex `-4`-Eigenspace Gram Matrix `G_v = 27 I - 9 A + J` (`conway99_vertexGram_properties`):**
   - Symmetry (`G_vᵀ = G_v`), exact entries (`28` diagonal, `-8` adjacent, `1` non-adjacent),
     `G_v J = 0`, `G_v 1 = 0`, `G_v A = A G_v = -4 G_v`, `G_v² = 63 G_v`, `tr(G_v) = 2,772 = 63 · 44`;
   - Pure-`ℤ` SoS PSD & kernel-lift: `63 · (vᵀ G_v v) = ∑_x (G_v v)_x² ≥ 0` and
     `vᵀ G_v v = 0 ↔ G_v v = 0`;
   - Rational bridge `G_v = 63 · Em4 G` and exact `ℚ`-rank `Module.finrank ℚ (range G_v) = 44`.
2. **`231`-Triangle Gram Matrix `G_T` (`conway99_triGram_entries_and_prism_iff`):**
   - `|Tri G| = 231`, pure-`ℤ` definition `G_T(T₁, T₂) = 3 |T₁ ∩ T₂| - e(T₁, T₂) + 1`, symmetry,
     and exact bilinear lift `9 · G_T(T₁, T₂) = ∑_{x ∈ T₁} ∑_{y ∈ T₂} G_v(x, y)`;
   - Exact intersection trichotomy (`|T₁ ∩ T₂| ≠ 2`): `G_T(T, T) = 4` (even diagonal),
     `|T₁ ∩ T₂| = 1 ⇒ e(T₁, T₂) = 4 ∧ G_T(T₁, T₂) = 0` (orthogonal!), and disjoint `T₁, T₂` have
     matching cross-edges `m = e(T₁, T₂) ≤ 3`, `G_T(T₁, T₂) = 1 - m ∈ {1, 0, -1, -2}`, with
     `m = 3 ↔ G_T(T₁, T₂) = -2 ↔ IsPrismSet G (T₁ ∪ T₂)`.
3. **Incidence, Frame, Duality & Even `21`-Elementary Lattice (`conway99_triGram_incidence_frame_and_duality`):**
   - Every vertex `x : V` lies in exact `7` mutually orthogonal norm-`4` triangles;
   - Exact pure-`ℤ` identities for the `231 × 99` incidence matrix `M(T, x) = 1_{x ∈ T}`:
     `Mᵀ M = 7 I + A`, `9 G_T = M G_v Mᵀ`, **`G_T² = 21 G_T`**, **`3 Mᵀ G_T = G_v Mᵀ`**,
     **`3 G_T M = M G_v`**, **`Mᵀ G_T M = G_v`**, **`G_T M Mᵀ = 3 G_T`**, `G_T 1 = 0`,
     `tr(G_T) = 924 = 21 · 44`, and exact `ℚ`-rank `Module.finrank ℚ (range G_T) = 44`;
   - Pure-`ℤ` SoS PSD (`21 · cᵀ G_T c = ∑_T (G_T c)_T² ≥ 0`), kernel-lift, **EVEN** quadratic form
     (`2 ∣ cᵀ G_T c` for all `c : Tri G → ℤ`), `21 Λ* ⊆ Λ` (`G_T a = d • k ⇒ G_T (21 a - d k) = 0`),
     isometric embedding `Λ_u ⊆ Λ` (`(M v)ᵀ G_T (M v) = vᵀ G_v v`), and `3 Λ ⊆ Λ_u`
     (`G_T (M Mᵀ c - 3 c) = 0` and `(Mᵀ c)ᵀ G_v (Mᵀ c) = 9 · cᵀ G_T c`).
4. **Exact Disjoint-Triangle Cross-Edge Profile (`conway99_tri_disjoint_cross_edge_profile`):**
   For every triangle `T ∈ trianglesFinset G` lying in `p = triPrismCount G T` prisms,
   `18` triangles share `1` vertex with `T`, `212` triangles are disjoint from `T`, and
   `(n₀, n₁, n₂, n₃) = (32 - p, 144 + 3 p, 36 - 3 p, p)` with `p ≤ 12 ∧ p ≠ 11`.
5. **Mod-`p` Identities & Exact `𝔽_p` Rank Laws (`conway99_lambda44_mod_p_identities_and_ranks`):**
   - For EVERY prime `p` with `¬ (p : ℤ) ∣ 21` (in particular `p = 2`), via `Graphs.Common.TraceRank`:
     `rank_{𝔽_p}(G_T) = 44` and `rank_{𝔽_p}(G_v) = 44` (so `p ∤ det(Λ)` for every prime `p ∉ {3, 7}`);
   - Mod `2`: `G_T mod 2` is symmetric, alternating (`diag = 0`), idempotent (`G_T² = G_T`) of exact rank `44`;
   - Mod `3`: `G_v mod 3 = J` (exact rank `1`), `(G_T mod 3)² = 0`, `Mᵀ G_T M = J`, `1 ≤ rank_{𝔽₃}(G_T) ≤ 44`;
   - Mod `7`: `B₇ = A - 3 I` satisfies `B₇² = 2 J`, `G_v mod 7 = 5 B₇ + J`, `(G_v mod 7)² = 0`,
     `(G_T mod 7)² = 0`, `rank_{𝔽₇}(G_T) = rank_{𝔽₇}(G_v) ≤ 44`, and
     `rank_{𝔽₇}(A - 3 I) = 1 + rank_{𝔽₇}(G_T)`.
-/

open scoped BigOperators Matrix
open Matrix SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Public Definitions & Vertex Gram Matrix `G_v = 27 I - 9 A + J` -/

section VertexGram

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex `-4`-eigenspace Gram matrix `G_v = 27 I - 9 A + J` (`= 63 · E_{-4}`) over `ℤ`. -/
def vertexGram (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℤ :=
  (27 : ℤ) • (1 : Matrix V V ℤ) - (9 : ℤ) • G.adjMatrix ℤ + allOnesMatrix V ℤ

/-- Subtype of all unlabeled triangles `T ∈ trianglesFinset G` (`|Tri G| = 231` on Conway-99). -/
abbrev Tri (G : SimpleGraph V) : Type _ := {T : Finset V // T ∈ trianglesFinset G}

/-- Directed cross-edge count `∑_{u ∈ A} |N_G(u) ∩ B|` between two vertex subsets `A, B : Finset V`. -/
def triCrossEdges (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ u ∈ A, (G.neighborFinset u ∩ B).card

/-- Pure-integer `231 × 231` triangle Gram matrix `G_T(T₁, T₂) = 3 |T₁ ∩ T₂| - e(T₁, T₂) + 1`,
satisfying `9 · G_T(T₁, T₂) = 1_{T₁}ᵀ G_v 1_{T₂}` on Conway-99. -/
def triGram (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix (Tri G) (Tri G) ℤ :=
  Matrix.of fun T₁ T₂ =>
    3 * ((T₁.1 ∩ T₂.1).card : ℤ) - (triCrossEdges G T₁.1 T₂.1 : ℤ) + 1

/-- Triangle-vertex incidence matrix `M : Matrix (Tri G) V ℤ`, `M(T, x) = 1_{x ∈ T}`. -/
def triIncMat (G : SimpleGraph V) : Matrix (Tri G) V ℤ :=
  Matrix.of fun T x => if x ∈ T.1 then 1 else 0

/-- Number of triangles `T' ∈ trianglesFinset G` disjoint from `T` with exact `m` cross-edges to `T`. -/
noncomputable def triDisjCrossCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (m : ℕ) : ℕ :=
  ((trianglesFinset G).filter fun T' => Disjoint T T' ∧ triCrossEdges G T T' = m).card

variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma adjMatrix_sq_int (hG : IsConway99 G) :
    G.adjMatrix ℤ * G.adjMatrix ℤ =
      (12 : ℤ) • (1 : Matrix V V ℤ) - G.adjMatrix ℤ + (2 : ℤ) • allOnesMatrix V ℤ := by
  have h := adjMatrix_sq_add_adjMatrix ℤ hG.srg
  ext u v
  have huv := congrArg (fun M : Matrix V V ℤ => M u v) h
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Nat.cast_ofNat] at huv ⊢
  linarith

private lemma adjMatrix_mul_allOnes_int (hG : IsConway99 G) :
    G.adjMatrix ℤ * allOnesMatrix V ℤ = (14 : ℤ) • allOnesMatrix V ℤ := by
  simpa using adjMatrix_mul_allOnes ℤ hG.srg

private lemma allOnes_mul_adjMatrix_int (hG : IsConway99 G) :
    allOnesMatrix V ℤ * G.adjMatrix ℤ = (14 : ℤ) • allOnesMatrix V ℤ := by
  simpa using allOnes_mul_adjMatrix ℤ hG.srg

private lemma allOnes_mul_allOnes_int (hG : IsConway99 G) :
    allOnesMatrix V ℤ * allOnesMatrix V ℤ = (99 : ℤ) • allOnesMatrix V ℤ := by
  rw [allOnes_mul_allOnes, hG.card_eq]; norm_num

omit [Fintype V] in
private lemma vertexGram_symm : (vertexGram G)ᵀ = vertexGram G := by
  ext u v
  simp only [vertexGram, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, SimpleGraph.adjMatrix_apply,
    allOnesMatrix_apply, eq_comm, G.adj_comm]

private lemma vertexGram_mul_allOnes (hG : IsConway99 G) :
    vertexGram G * allOnesMatrix V ℤ = 0 := by
  dsimp only [vertexGram]
  rw [add_mul, sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    adjMatrix_mul_allOnes_int hG, allOnes_mul_allOnes_int hG, smul_smul]
  ext u v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply, Matrix.zero_apply]
  norm_num

private lemma vertexGram_mulVec_ones (hG : IsConway99 G) :
    (vertexGram G).mulVec (fun _ => 1) = 0 := by
  ext u
  have h0 : (vertexGram G * allOnesMatrix V ℤ) u u = 0 :=
    congrArg (fun M : Matrix V V ℤ => M u u) (vertexGram_mul_allOnes hG)
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, allOnesMatrix_apply] using h0

private lemma vertexGram_mul_adjMatrix (hG : IsConway99 G) :
    vertexGram G * G.adjMatrix ℤ = (-4 : ℤ) • vertexGram G := by
  dsimp only [vertexGram]
  rw [add_mul, sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    adjMatrix_sq_int hG, allOnes_mul_adjMatrix_int hG]
  ext u v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply]
  ring

private lemma adjMatrix_mul_vertexGram (hG : IsConway99 G) :
    G.adjMatrix ℤ * vertexGram G = (-4 : ℤ) • vertexGram G := by
  have ht := congrArg Matrix.transpose (vertexGram_mul_adjMatrix hG)
  rw [Matrix.transpose_mul, Matrix.transpose_smul, vertexGram_symm, G.isSymm_adjMatrix] at ht
  exact ht

private lemma vertexGram_mul_self (hG : IsConway99 G) :
    vertexGram G * vertexGram G = (63 : ℤ) • vertexGram G := by
  calc
    vertexGram G * vertexGram G
      = vertexGram G * ((27 : ℤ) • (1 : Matrix V V ℤ) - (9 : ℤ) • G.adjMatrix ℤ + allOnesMatrix V ℤ) := rfl
    _ = (27 : ℤ) • vertexGram G - (9 : ℤ) • (vertexGram G * G.adjMatrix ℤ) +
          vertexGram G * allOnesMatrix V ℤ := by
        rw [mul_add, mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
    _ = (27 : ℤ) • vertexGram G - (9 : ℤ) • ((-4 : ℤ) • vertexGram G) + 0 := by
        rw [vertexGram_mul_adjMatrix hG, vertexGram_mul_allOnes hG]
    _ = (63 : ℤ) • vertexGram G := by
        ext u v
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply]
        ring

private lemma trace_vertexGram (hG : IsConway99 G) :
    (vertexGram G).trace = 2772 := by
  dsimp only [vertexGram]
  rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, trace_adjMatrix, trace_allOnesMatrix, hG.card_eq]
  norm_num

private lemma symm_sq_smul_sos {α : Type*} [Fintype α]
    (M : Matrix α α ℤ) (c : ℤ) (hc : 0 < c)
    (hsym : Mᵀ = M) (hsq : M * M = c • M) (v : α → ℤ) :
    c * (v ⬝ᵥ M.mulVec v) = ∑ x : α, (M.mulVec v x) ^ 2 ∧
    0 ≤ v ⬝ᵥ M.mulVec v ∧
    (v ⬝ᵥ M.mulVec v = 0 ↔ M.mulVec v = 0) := by
  have hsos : c * (v ⬝ᵥ M.mulVec v) = ∑ x : α, (M.mulVec v x) ^ 2 := by
    calc
      c * (v ⬝ᵥ M.mulVec v)
        = v ⬝ᵥ (c • M.mulVec v) := by rw [dotProduct_smul, smul_eq_mul]
      _ = v ⬝ᵥ (c • M).mulVec v := by rw [Matrix.smul_mulVec]
      _ = v ⬝ᵥ (M * M).mulVec v := by rw [← hsq]
      _ = v ⬝ᵥ M.mulVec (M.mulVec v) := by rw [Matrix.mulVec_mulVec]
      _ = (Mᵀ.mulVec v) ⬝ᵥ (M.mulVec v) := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (M.mulVec v) ⬝ᵥ (M.mulVec v) := by rw [hsym]
      _ = ∑ x : α, (M.mulVec v x) ^ 2 := by
        simp only [dotProduct, sq]
  have hsum_nn : 0 ≤ ∑ x : α, (M.mulVec v x) ^ 2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  have hnn : 0 ≤ v ⬝ᵥ M.mulVec v := by nlinarith
  have hker : v ⬝ᵥ M.mulVec v = 0 ↔ M.mulVec v = 0 := by
    constructor
    · intro h0
      have hsq0 : ∑ x : α, (M.mulVec v x) ^ 2 = 0 := by rw [← hsos, h0, mul_zero]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (M.mulVec v x))).mp hsq0
      funext x
      exact sq_eq_zero_iff.mp (hall x (Finset.mem_univ x))
    · intro h0; rw [h0, dotProduct_zero]
  exact ⟨hsos, hnn, hker⟩

private lemma matrix_map_smul_int {α β R : Type*} [CommRing R]
    (f : ℤ →+* R) (c : ℤ) (M : Matrix α β ℤ) :
    (c • M).map f = (f c) • M.map f := by
  ext i j; simp

private lemma finrank_rat_of_sq_eq_smul {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) (N : ℤ) (hN : N ≠ 0) (r : ℕ)
    (hsq : M * M = N • M) (htr : M.trace = N * (r : ℤ)) :
    Module.finrank ℚ (LinearMap.range (M.map (Int.cast : ℤ → ℚ)).mulVecLin) = r := by
  let MQ : Matrix α α ℚ := M.map (Int.cast : ℤ → ℚ)
  let E : Matrix α α ℚ := ((N : ℚ)⁻¹) • MQ
  have hNq : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN
  have hMQ_sq : MQ * MQ = (N : ℚ) • MQ := by
    have h := congrArg (Matrix.map · (Int.castRingHom ℚ)) hsq
    rw [Matrix.map_mul, matrix_map_smul_int] at h
    simpa [MQ] using h
  have hE_idem : E * E = E := by
    dsimp only [E]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hMQ_sq, smul_smul]
    have hinv : (N : ℚ)⁻¹ * (N : ℚ)⁻¹ * (N : ℚ) = (N : ℚ)⁻¹ := by field_simp [hNq]
    rw [hinv]
  have hE_tr : E.trace = (r : ℚ) := by
    have htrQ : MQ.trace = (N : ℚ) * (r : ℚ) := by
      have h : MQ.trace = (M.trace : ℚ) := by
        simp [MQ, Matrix.trace, Matrix.diag]
      rw [h, htr]; push_cast; rfl
    dsimp only [E]
    rw [Matrix.trace_smul, smul_eq_mul, htrQ]
    field_simp [hNq]
  have htr_eq : LinearMap.trace ℚ (α → ℚ) E.mulVecLin = E.trace := by
    let b := Pi.basisFun ℚ α
    rw [LinearMap.trace_eq_matrix_trace ℚ b]
    congr 1; ext i j; rw [LinearMap.toMatrix_apply]; simp [b]
  have hcomp : E.mulVecLin.comp E.mulVecLin = E.mulVecLin := by
    rw [← Matrix.mulVecLin_mul, hE_idem]
  have hfrE := linearMap_trace_idempotent E.mulVecLin hcomp
  rw [htr_eq, hE_tr] at hfrE
  have hrange : LinearMap.range E.mulVecLin = LinearMap.range MQ.mulVecLin := by
    ext w
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨(N : ℚ)⁻¹ • v, ?_⟩
      dsimp only [E]; rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
    · rintro ⟨v, rfl⟩
      refine ⟨(N : ℚ) • v, ?_⟩
      dsimp only [E]
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hNq, one_smul]
  rw [← hrange]
  exact_mod_cast hfrE.symm

/-- **Theorem 1 (`conway99_vertexGram_properties` — Vertex `-4`-Eigenspace Gram Matrix `G_v`):**
For **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)`, the vertex Gram matrix
`G_v = vertexGram G = 27 I - 9 A + J` satisfies:
1. Symmetry `(vertexGram G)ᵀ = vertexGram G` and exact entries `28` (diagonal), `-8` (adjacent),
   `1` (distinct non-adjacent);
2. `G_v J = 0`, `G_v 1 = 0`, `G_v A = A G_v = -4 G_v`, `G_v² = 63 G_v`, and `tr(G_v) = 2,772 = 63 · 44`;
3. Pure-`ℤ` SoS PSD & kernel-lift: `63 · (vᵀ G_v v) = ∑_x (G_v v)_x² ≥ 0`, `0 ≤ vᵀ G_v v`, and
   `vᵀ G_v v = 0 ↔ G_v v = 0`;
4. Rational bridge `G_v = 63 · Em4 G` and exact `ℚ`-rank `Module.finrank ℚ (range G_v) = 44`. -/
theorem conway99_vertexGram_properties (hG : IsConway99 G) :
    (vertexGram G)ᵀ = vertexGram G ∧
    (∀ x : V, vertexGram G x x = 28) ∧
    (∀ x y : V, G.Adj x y → vertexGram G x y = -8) ∧
    (∀ x y : V, x ≠ y → ¬ G.Adj x y → vertexGram G x y = 1) ∧
    vertexGram G * allOnesMatrix V ℤ = 0 ∧
    (vertexGram G).mulVec (fun _ => 1) = 0 ∧
    vertexGram G * G.adjMatrix ℤ = (-4 : ℤ) • vertexGram G ∧
    G.adjMatrix ℤ * vertexGram G = (-4 : ℤ) • vertexGram G ∧
    vertexGram G * vertexGram G = (63 : ℤ) • vertexGram G ∧
    (vertexGram G).trace = 2772 ∧
    (∀ v : V → ℤ,
      63 * (v ⬝ᵥ (vertexGram G).mulVec v) = ∑ x : V, ((vertexGram G).mulVec v x) ^ 2 ∧
      0 ≤ v ⬝ᵥ (vertexGram G).mulVec v ∧
      (v ⬝ᵥ (vertexGram G).mulVec v = 0 ↔ (vertexGram G).mulVec v = 0)) ∧
    (vertexGram G).map (Int.cast : ℤ → ℚ) = (63 : ℚ) • Em4 G ∧
    Module.finrank ℚ (LinearMap.range ((vertexGram G).map (Int.cast : ℤ → ℚ)).mulVecLin) = 44 := by
  have hdiag : ∀ x : V, vertexGram G x x = 28 := fun x => by
    simp only [vertexGram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, SimpleGraph.adjMatrix_apply, allOnesMatrix_apply]
    simp
  have hadj : ∀ x y : V, G.Adj x y → vertexGram G x y = -8 := fun x y hxy => by
    simp only [vertexGram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne (G.ne_of_adj hxy), SimpleGraph.adjMatrix_apply, hxy, ↓reduceIte,
      allOnesMatrix_apply]
    norm_num
  have hnonadj : ∀ x y : V, x ≠ y → ¬ G.Adj x y → vertexGram G x y = 1 := fun x y hne hna => by
    simp only [vertexGram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne hne, SimpleGraph.adjMatrix_apply, hna, ↓reduceIte, allOnesMatrix_apply]
    norm_num
  have hEm4 : (vertexGram G).map (Int.cast : ℤ → ℚ) = (63 : ℚ) • Em4 G := by
    ext u v
    simp only [vertexGram, Em4, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, allOnesMatrix_apply, Matrix.one_apply,
      SimpleGraph.adjMatrix_apply]
    by_cases huv : u = v <;> by_cases ha : G.Adj u v <;> simp [huv, ha] <;> ring
  have hrank : Module.finrank ℚ (LinearMap.range ((vertexGram G).map (Int.cast : ℤ → ℚ)).mulVecLin) = 44 :=
    finrank_rat_of_sq_eq_smul (vertexGram G) 63 (by norm_num) 44
      (vertexGram_mul_self hG) (by rw [trace_vertexGram hG]; norm_num)
  exact ⟨vertexGram_symm, hdiag, hadj, hnonadj,
    vertexGram_mul_allOnes hG, vertexGram_mulVec_ones hG,
    vertexGram_mul_adjMatrix hG, adjMatrix_mul_vertexGram hG,
    vertexGram_mul_self hG, trace_vertexGram hG,
    fun v => symm_sq_smul_sos (vertexGram G) 63 (by norm_num) vertexGram_symm (vertexGram_mul_self hG) v,
    hEm4, hrank⟩

end VertexGram

/-! ### Section 2: `231`-Triangle Gram Matrix `G_T` & Pairwise Classification -/

section TriGramClassification

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma card_tri_eq_231 (hG : IsConway99 G) : Fintype.card (Tri G) = 231 := by
  rw [Fintype.card_coe]
  exact (conway99_c4_partition_and_prism_counts hG).1

private lemma triCrossEdges_symm (A B : Finset V) :
    triCrossEdges G A B = triCrossEdges G B A := by
  unfold triCrossEdges
  have h1 : ∀ u ∈ A, (G.neighborFinset u ∩ B).card = ∑ v ∈ B, if G.Adj u v then 1 else 0 := fun u _ => by
    rw [← Finset.card_filter]
    congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, and_comm]
  have h2 : ∀ v ∈ B, (G.neighborFinset v ∩ A).card = ∑ u ∈ A, if G.Adj u v then 1 else 0 := fun v _ => by
    rw [← Finset.card_filter]
    congr 1; ext u; simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl fun v hv => (h2 v hv).symm]

private lemma triGram_symm : (triGram G)ᵀ = triGram G := by
  ext T₁ T₂
  simp only [triGram, Matrix.transpose_apply, Matrix.of_apply, Finset.inter_comm, triCrossEdges_symm]

private lemma nine_mul_triGram_eq_sum (T₁ T₂ : Tri G) :
    9 * triGram G T₁ T₂ = ∑ x ∈ T₁.1, ∑ y ∈ T₂.1, vertexGram G x y := by
  classical
  have hc1 : T₁.1.card = 3 := (Finset.mem_filter.mp T₁.2).2.1
  have hc2 : T₂.1.card = 3 := (Finset.mem_filter.mp T₂.2).2.1
  have hpt : ∀ x ∈ T₁.1, ∑ y ∈ T₂.1, vertexGram G x y =
      27 * (if x ∈ T₂.1 then (1 : ℤ) else 0) - 9 * ((G.neighborFinset x ∩ T₂.1).card : ℤ) + 3 := by
    intro x _
    have hexp : ∀ y ∈ T₂.1, vertexGram G x y =
        (if x = y then (27 : ℤ) else 0) - (if G.Adj x y then (9 : ℤ) else 0) + 1 := fun y _ => by
      simp only [vertexGram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, SimpleGraph.adjMatrix_apply, allOnesMatrix_apply]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hI : (∑ y ∈ T₂.1, if x = y then (27 : ℤ) else 0) =
        27 * (if x ∈ T₂.1 then (1 : ℤ) else 0) := by
      rw [Finset.sum_ite_eq]; split_ifs <;> norm_num
    have hA : (∑ y ∈ T₂.1, if G.Adj x y then (9 : ℤ) else 0) =
        9 * ((G.neighborFinset x ∩ T₂.1).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hflt : T₂.1.filter (fun y => G.Adj x y) = G.neighborFinset x ∩ T₂.1 := by
        ext y; simp [SimpleGraph.mem_neighborFinset, and_comm]
      rw [hflt]; ring
    have hJ : (∑ _y ∈ T₂.1, (1 : ℤ)) = 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, hc2]; norm_num
    rw [hI, hA, hJ]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hI_sum : (∑ x ∈ T₁.1, if x ∈ T₂.1 then (1 : ℤ) else 0) = ((T₁.1 ∩ T₂.1).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
  have hA_sum : (∑ x ∈ T₁.1, ((G.neighborFinset x ∩ T₂.1).card : ℤ)) = (triCrossEdges G T₁.1 T₂.1 : ℤ) := by
    simp [triCrossEdges, Nat.cast_sum]
  have hJ_sum : (∑ _x ∈ T₁.1, (3 : ℤ)) = 9 := by
    rw [Finset.sum_const, nsmul_eq_mul, hc1]; norm_num
  rw [hI_sum, hA_sum, hJ_sum]
  simp only [triGram, Matrix.of_apply]; ring

private lemma tri_inter_card_ne_two (hG : IsConway99 G) {T₁ T₂ : Finset V}
    (h1 : IsTriangleSet G T₁) (h2 : IsTriangleSet G T₂) :
    (T₁ ∩ T₂).card ≠ 2 := by
  intro hcard
  obtain ⟨u, v, huv, hinter⟩ := Finset.card_eq_two.mp hcard
  have hu_in : u ∈ T₁ ∩ T₂ := by rw [hinter]; simp
  have hv_in : v ∈ T₁ ∩ T₂ := by rw [hinter]; simp
  have hu1 : u ∈ T₁ := (Finset.mem_inter.mp hu_in).1
  have hu2 : u ∈ T₂ := (Finset.mem_inter.mp hu_in).2
  have hv1 : v ∈ T₁ := (Finset.mem_inter.mp hv_in).1
  have hv2 : v ∈ T₂ := (Finset.mem_inter.mp hv_in).2
  have hadj : G.Adj u v := h1.2 u hu1 v hv1 huv
  have hsub1 : ({u, v} : Finset V) ⊆ T₁ := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exact hu1; exact hv1
  have hsub2 : ({u, v} : Finset V) ⊆ T₂ := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exact hu2; exact hv2
  obtain ⟨w₁, hw1_eq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset hsub1, h1.1, Finset.card_pair huv] : (T₁ \ {u, v}).card = 1)
  obtain ⟨w₂, hw2_eq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset hsub2, h2.1, Finset.card_pair huv] : (T₂ \ {u, v}).card = 1)
  have hw1_sd : w₁ ∈ T₁ \ {u, v} := by rw [hw1_eq]; simp
  have hw2_sd : w₂ ∈ T₂ \ {u, v} := by rw [hw2_eq]; simp
  obtain ⟨hw1_T1, hw1_not⟩ := Finset.mem_sdiff.mp hw1_sd
  obtain ⟨hw2_T2, hw2_not⟩ := Finset.mem_sdiff.mp hw2_sd
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw1_not hw2_not
  have hw1_cn : w₁ ∈ G.neighborFinset u ∩ G.neighborFinset v :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (h1.2 u hu1 w₁ hw1_T1 fun h => hw1_not.1 h.symm),
      (SimpleGraph.mem_neighborFinset G _ _).mpr (h1.2 v hv1 w₁ hw1_T1 fun h => hw1_not.2 h.symm)⟩
  have hw2_cn : w₂ ∈ G.neighborFinset u ∩ G.neighborFinset v :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (h2.2 u hu2 w₂ hw2_T2 fun h => hw2_not.1 h.symm),
      (SimpleGraph.mem_neighborFinset G _ _).mpr (h2.2 v hv2 w₂ hw2_T2 fun h => hw2_not.2 h.symm)⟩
  have hw_eq : w₁ = w₂ :=
    Finset.card_le_one.mp (by rw [hG.srg.adj_common hadj]) w₁ hw1_cn w₂ hw2_cn
  have hw1_in_inter : w₁ ∈ T₁ ∩ T₂ := Finset.mem_inter.mpr ⟨hw1_T1, hw_eq ▸ hw2_T2⟩
  rw [hinter] at hw1_in_inter
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in_inter
  exact hw1_in_inter.elim hw1_not.1 hw1_not.2

private lemma tri_self_crossEdges {T : Finset V} (hT : IsTriangleSet G T) :
    triCrossEdges G T T = 6 := by
  unfold triCrossEdges
  have hpt : ∀ u ∈ T, (G.neighborFinset u ∩ T).card = 2 := by
    intro u hu
    have heq : G.neighborFinset u ∩ T = T.erase u := by
      ext v
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      exact ⟨fun ⟨hadj, hv⟩ => ⟨(G.ne_of_adj hadj).symm, hv⟩,
        fun ⟨hne, hv⟩ => ⟨hT.2 u hu v hv hne.symm, hv⟩⟩
    rw [heq, Finset.card_erase_of_mem hu, hT.1]
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hT.1]

private lemma tri_shareOne_crossEdges (hG : IsConway99 G) {T₁ T₂ : Finset V}
    (h1 : IsTriangleSet G T₁) (h2 : IsTriangleSet G T₂)
    (hinter1 : (T₁ ∩ T₂).card = 1) :
    triCrossEdges G T₁ T₂ = 4 := by
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hinter1
  have ha_in : a ∈ T₁ ∩ T₂ := by rw [ha_eq]; simp
  have ha1 : a ∈ T₁ := (Finset.mem_inter.mp ha_in).1
  have ha2 : a ∈ T₂ := (Finset.mem_inter.mp ha_in).2
  -- No edge between `T₁.erase a` and `T₂.erase a` by `λ = 1`
  have hno_cross : ∀ u ∈ T₁.erase a, ∀ v ∈ T₂.erase a, ¬ G.Adj u v := by
    intro u hu v hv huv
    obtain ⟨hua, hu1⟩ := Finset.mem_erase.mp hu
    obtain ⟨hva, hv2⟩ := Finset.mem_erase.mp hv
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (by
      have hsub : ({a, u} : Finset V) ⊆ T₁ := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact ha1; exact hu1
      rw [Finset.card_sdiff_of_subset hsub, h1.1, Finset.card_pair hua.symm] : (T₁ \ {a, u}).card = 1)
    have hc_sd : c ∈ T₁ \ {a, u} := by rw [hc_eq]; simp
    obtain ⟨hc1, hc_not⟩ := Finset.mem_sdiff.mp hc_sd
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_not
    have hau : G.Adj a u := h1.2 a ha1 u hu1 hua.symm
    have hc_cn : c ∈ G.neighborFinset a ∩ G.neighborFinset u :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (h1.2 a ha1 c hc1 fun h => hc_not.1 h.symm),
        (SimpleGraph.mem_neighborFinset G _ _).mpr (h1.2 u hu1 c hc1 fun h => hc_not.2 h.symm)⟩
    have hv_cn : v ∈ G.neighborFinset a ∩ G.neighborFinset u :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (h2.2 a ha2 v hv2 hva.symm),
        (SimpleGraph.mem_neighborFinset G _ _).mpr huv⟩
    have hcv : c = v := Finset.card_le_one.mp (by rw [hG.srg.adj_common hau]) c hc_cn v hv_cn
    have hv_in_inter : v ∈ T₁ ∩ T₂ := Finset.mem_inter.mpr ⟨hcv ▸ hc1, hv2⟩
    rw [ha_eq, Finset.mem_singleton] at hv_in_inter
    exact hva hv_in_inter
  unfold triCrossEdges
  rw [← Finset.add_sum_erase _ _ ha1]
  have ha_deg : (G.neighborFinset a ∩ T₂).card = 2 := by
    have heq : G.neighborFinset a ∩ T₂ = T₂.erase a := by
      ext v
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      exact ⟨fun ⟨hadj, hv⟩ => ⟨(G.ne_of_adj hadj).symm, hv⟩,
        fun ⟨hne, hv⟩ => ⟨h2.2 a ha2 v hv hne.symm, hv⟩⟩
    rw [heq, Finset.card_erase_of_mem ha2, h2.1]
  have hother : ∀ u ∈ T₁.erase a, (G.neighborFinset u ∩ T₂).card = 1 := by
    intro u hu
    obtain ⟨hua, hu1⟩ := Finset.mem_erase.mp hu
    have heq : G.neighborFinset u ∩ T₂ = {a} := by
      ext v
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨huv, hv2⟩
        by_contra hva
        exact hno_cross u hu v (Finset.mem_erase.mpr ⟨hva, hv2⟩) huv
      · rintro rfl
        exact ⟨h1.2 u hu1 v ha1 hua, ha2⟩
    rw [heq, Finset.card_singleton]
  rw [ha_deg, Finset.sum_congr rfl hother, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem ha1, h1.1]

private lemma tri_disjoint_deg_le_one (hG : IsConway99 G) {T₁ T₂ : Finset V}
    (h2 : IsTriangleSet G T₂) (hdisj : Disjoint T₁ T₂) {u : V} (hu : u ∈ T₁) :
    (G.neighborFinset u ∩ T₂).card ≤ 1 := by
  by_contra hgt
  have hge2 : 2 ≤ (G.neighborFinset u ∩ T₂).card := by omega
  obtain ⟨v₁, hv1, v₂, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset u ∩ T₂).card)
  obtain ⟨huv1, hv1_T2⟩ := Finset.mem_inter.mp hv1
  obtain ⟨huv2, hv2_T2⟩ := Finset.mem_inter.mp hv2
  have hadj1 : G.Adj u v₁ := (SimpleGraph.mem_neighborFinset G _ _).mp huv1
  have hadj2 : G.Adj u v₂ := (SimpleGraph.mem_neighborFinset G _ _).mp huv2
  have hv12_adj : G.Adj v₁ v₂ := h2.2 v₁ hv1_T2 v₂ hv2_T2 hv12
  have hsub : ({v₁, v₂} : Finset V) ⊆ T₂ := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exact hv1_T2; exact hv2_T2
  obtain ⟨v₃, hv3_eq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset hsub, h2.1, Finset.card_pair hv12] : (T₂ \ {v₁, v₂}).card = 1)
  have hv3_sd : v₃ ∈ T₂ \ {v₁, v₂} := by rw [hv3_eq]; simp
  obtain ⟨hv3_T2, hv3_not⟩ := Finset.mem_sdiff.mp hv3_sd
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv3_not
  have hu_cn : u ∈ G.neighborFinset v₁ ∩ G.neighborFinset v₂ :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj1.symm,
      (SimpleGraph.mem_neighborFinset G _ _).mpr hadj2.symm⟩
  have hv3_cn : v₃ ∈ G.neighborFinset v₁ ∩ G.neighborFinset v₂ :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (h2.2 v₁ hv1_T2 v₃ hv3_T2 fun h => hv3_not.1 h.symm),
      (SimpleGraph.mem_neighborFinset G _ _).mpr (h2.2 v₂ hv2_T2 v₃ hv3_T2 fun h => hv3_not.2 h.symm)⟩
  have huv3 : u = v₃ := Finset.card_le_one.mp (by rw [hG.srg.adj_common hv12_adj]) u hu_cn v₃ hv3_cn
  exact Finset.disjoint_left.mp hdisj hu (huv3 ▸ hv3_T2)

private lemma prismGraph_tri_dichotomy :
    ∀ S : Finset (Fin 6),
      S.card = 3 → (∀ u ∈ S, ∀ v ∈ S, u ≠ v → prismGraph.Adj u v) →
      S = {0, 1, 2} ∨ S = {3, 4, 5} := by
  decide

private lemma prismGraph_tri_cross_eq_three :
    (∑ u ∈ ({0, 1, 2} : Finset (Fin 6)), (prismGraph.neighborFinset u ∩ {3, 4, 5}).card) = 3 ∧
    (∑ u ∈ ({3, 4, 5} : Finset (Fin 6)), (prismGraph.neighborFinset u ∩ {0, 1, 2}).card) = 3 := by
  decide

private lemma prismGraph_compl_tri :
    IsTriangleSet prismGraph ({0, 1, 2} : Finset (Fin 6))ᶜ ∧
    IsTriangleSet prismGraph ({3, 4, 5} : Finset (Fin 6))ᶜ :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private lemma tri_disjoint_crossEdges_eq_three_iff_prism (hG : IsConway99 G)
    {T₁ T₂ : Finset V} (h1 : IsTriangleSet G T₁) (h2 : IsTriangleSet G T₂)
    (hdisj : Disjoint T₁ T₂) :
    triCrossEdges G T₁ T₂ = 3 ↔ IsPrismSet G (T₁ ∪ T₂) := by
  constructor
  · intro hm3
    -- Every `u ∈ T₁` has exact `1` neighbor in `T₂`
    have hdeg1 : ∀ u ∈ T₁, (G.neighborFinset u ∩ T₂).card = 1 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨u₀, hu₀, hne1⟩ := hnot
      have hle0 : (G.neighborFinset u₀ ∩ T₂).card = 0 := by
        have := tri_disjoint_deg_le_one hG h2 hdisj hu₀; omega
      have hlt : triCrossEdges G T₁ T₂ ≤ 2 := by
        unfold triCrossEdges
        rw [← Finset.add_sum_erase _ _ hu₀, hle0, zero_add]
        calc
          ∑ u ∈ T₁.erase u₀, (G.neighborFinset u ∩ T₂).card
            ≤ ∑ _u ∈ T₁.erase u₀, 1 := Finset.sum_le_sum fun u hu =>
                tri_disjoint_deg_le_one hG h2 hdisj (Finset.mem_of_mem_erase hu)
          _ = 2 := by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hu₀, h1.1]
      omega
    obtain ⟨a₀, ha0⟩ := Finset.card_pos.mp (by rw [h1.1]; omega : 0 < T₁.card)
    obtain ⟨a₁, a₂, ha12, ha_er⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_erase_of_mem ha0, h1.1] : (T₁.erase a₀).card = 2)
    have ha1_er : a₁ ∈ T₁.erase a₀ := by rw [ha_er]; simp
    have ha2_er : a₂ ∈ T₁.erase a₀ := by rw [ha_er]; simp
    have ha01 : a₀ ≠ a₁ := (Finset.mem_erase.mp ha1_er).1.symm
    have ha02 : a₀ ≠ a₂ := (Finset.mem_erase.mp ha2_er).1.symm
    have ha1 : a₁ ∈ T₁ := Finset.mem_of_mem_erase ha1_er
    have ha2 : a₂ ∈ T₁ := Finset.mem_of_mem_erase ha2_er
    have hT1_eq : T₁ = {a₀, a₁, a₂} := by
      have := Finset.insert_erase ha0; rw [ha_er] at this; exact this.symm
    obtain ⟨b₀, hb0_eq⟩ := Finset.card_eq_one.mp (hdeg1 a₀ ha0)
    obtain ⟨b₁, hb1_eq⟩ := Finset.card_eq_one.mp (hdeg1 a₁ ha1)
    obtain ⟨b₂, hb2_eq⟩ := Finset.card_eq_one.mp (hdeg1 a₂ ha2)
    have hb0_m : b₀ ∈ G.neighborFinset a₀ ∩ T₂ := by rw [hb0_eq]; simp
    have hb1_m : b₁ ∈ G.neighborFinset a₁ ∩ T₂ := by rw [hb1_eq]; simp
    have hb2_m : b₂ ∈ G.neighborFinset a₂ ∩ T₂ := by rw [hb2_eq]; simp
    have hab0 : G.Adj a₀ b₀ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hb0_m).1
    have hab1 : G.Adj a₁ b₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hb1_m).1
    have hab2 : G.Adj a₂ b₂ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hb2_m).1
    have hb0_T2 : b₀ ∈ T₂ := (Finset.mem_inter.mp hb0_m).2
    have hb1_T2 : b₁ ∈ T₂ := (Finset.mem_inter.mp hb1_m).2
    have hb2_T2 : b₂ ∈ T₂ := (Finset.mem_inter.mp hb2_m).2
    have hb_inj : ∀ {x y z : V}, x ∈ T₁ → y ∈ T₁ → z ∈ T₂ → G.Adj x z → G.Adj y z → x = y := by
      intro x y z hx hy hz hxz hyz
      have hle := tri_disjoint_deg_le_one hG h1 hdisj.symm hz
      exact Finset.card_le_one.mp hle
        x (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxz.symm, hx⟩)
        y (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hyz.symm, hy⟩)
    have hb01 : b₀ ≠ b₁ := fun h => ha01 (hb_inj ha0 ha1 hb0_T2 hab0 (h ▸ hab1))
    have hb02 : b₀ ≠ b₂ := fun h => ha02 (hb_inj ha0 ha2 hb0_T2 hab0 (h ▸ hab2))
    have hb12 : b₁ ≠ b₂ := fun h => ha12 (hb_inj ha1 ha2 hb1_T2 hab1 (h ▸ hab2))
    have hT2_eq : T₂ = {b₀, b₁, b₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl; exact hb0_T2; exact hb1_T2; exact hb2_T2
      · rw [Finset.card_insert_of_notMem (by simp [hb01, hb02]), Finset.card_pair hb12, h2.1]
    have hno_cross : ∀ {u b b' : V}, G.neighborFinset u ∩ T₂ = {b} → b' ∈ T₂ → b' ≠ b → ¬ G.Adj u b' := by
      intro u b b' heq hb' hne hadj
      have hm : b' ∈ ({b} : Finset V) := heq ▸ Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hb'⟩
      exact hne (Finset.mem_singleton.mp hm)
    let f : Fin 6 → V := ![a₀, a₁, a₂, b₀, b₁, b₂]
    have hdisj_ne : ∀ {x y : V}, x ∈ T₁ → y ∈ T₂ → x ≠ y := fun hx hy h =>
      Finset.disjoint_left.mp hdisj hx (h ▸ hy)
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      all_goals
        first
        | exact ha01 hij | exact ha01 hij.symm
        | exact ha02 hij | exact ha02 hij.symm
        | exact ha12 hij | exact ha12 hij.symm
        | exact hb01 hij | exact hb01 hij.symm
        | exact hb02 hij | exact hb02 hij.symm
        | exact hb12 hij | exact hb12 hij.symm
        | exact hdisj_ne ha0 hb0_T2 hij | exact hdisj_ne ha0 hb0_T2 hij.symm
        | exact hdisj_ne ha0 hb1_T2 hij | exact hdisj_ne ha0 hb1_T2 hij.symm
        | exact hdisj_ne ha0 hb2_T2 hij | exact hdisj_ne ha0 hb2_T2 hij.symm
        | exact hdisj_ne ha1 hb0_T2 hij | exact hdisj_ne ha1 hb0_T2 hij.symm
        | exact hdisj_ne ha1 hb1_T2 hij | exact hdisj_ne ha1 hb1_T2 hij.symm
        | exact hdisj_ne ha1 hb2_T2 hij | exact hdisj_ne ha1 hb2_T2 hij.symm
        | exact hdisj_ne ha2 hb0_T2 hij | exact hdisj_ne ha2 hb0_T2 hij.symm
        | exact hdisj_ne ha2 hb1_T2 hij | exact hdisj_ne ha2 hb1_T2 hij.symm
        | exact hdisj_ne ha2 hb2_T2 hij | exact hdisj_ne ha2 hb2_T2 hij.symm
    have hf_mem : ∀ i : Fin 6, f i ∈ T₁ ∪ T₂ := by
      intro i; fin_cases i <;> simp [f, hT1_eq, hT2_eq]
    have hf_surj : ∀ y : (T₁ ∪ T₂ : Finset V), ∃ i : Fin 6, f i = y.1 := by
      rintro ⟨y, hy⟩
      rw [hT1_eq, hT2_eq] at hy
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with (rfl | rfl | rfl) | (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    have hf_adj : ∀ i j : Fin 6, prismGraph.Adj i j ↔ G.Adj (f i) (f j) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [f, prismGraph, prismAdj]
      all_goals
        first
        | exact h1.2 a₀ ha0 a₁ ha1 ha01 | exact h1.2 a₁ ha1 a₀ ha0 ha01.symm
        | exact h1.2 a₀ ha0 a₂ ha2 ha02 | exact h1.2 a₂ ha2 a₀ ha0 ha02.symm
        | exact h1.2 a₁ ha1 a₂ ha2 ha12 | exact h1.2 a₂ ha2 a₁ ha1 ha12.symm
        | exact h2.2 b₀ hb0_T2 b₁ hb1_T2 hb01 | exact h2.2 b₁ hb1_T2 b₀ hb0_T2 hb01.symm
        | exact h2.2 b₀ hb0_T2 b₂ hb2_T2 hb02 | exact h2.2 b₂ hb2_T2 b₀ hb0_T2 hb02.symm
        | exact h2.2 b₁ hb1_T2 b₂ hb2_T2 hb12 | exact h2.2 b₂ hb2_T2 b₁ hb1_T2 hb12.symm
        | exact hab0 | exact hab0.symm
        | exact hab1 | exact hab1.symm
        | exact hab2 | exact hab2.symm
        | exact hno_cross hb0_eq hb1_T2 hb01.symm
        | exact hno_cross hb0_eq hb2_T2 hb02.symm
        | exact hno_cross hb1_eq hb0_T2 hb01
        | exact hno_cross hb1_eq hb2_T2 hb12.symm
        | exact hno_cross hb2_eq hb0_T2 hb02
        | exact hno_cross hb2_eq hb1_T2 hb12
        | exact fun h => hno_cross hb0_eq hb1_T2 hb01.symm h.symm
        | exact fun h => hno_cross hb0_eq hb2_T2 hb02.symm h.symm
        | exact fun h => hno_cross hb1_eq hb0_T2 hb01 h.symm
        | exact fun h => hno_cross hb1_eq hb2_T2 hb12.symm h.symm
        | exact fun h => hno_cross hb2_eq hb0_T2 hb02 h.symm
        | exact fun h => hno_cross hb2_eq hb1_T2 hb12 h.symm
    refine ⟨{
      toEquiv := Equiv.ofBijective (fun i => ⟨f i, Finset.mem_coe.mpr (hf_mem i)⟩)
        ⟨fun _ _ h => hf_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
          obtain ⟨i, hi⟩ := hf_surj ⟨y, Finset.mem_coe.mp hy⟩
          exact ⟨i, Subtype.ext hi⟩⟩
      map_rel_iff' := fun {i j} => (hf_adj i j).symm
    }⟩
  · rintro ⟨e⟩
    let S₁ : Finset (Fin 6) := Finset.univ.filter fun i => (e i).1 ∈ T₁
    let S₂ : Finset (Fin 6) := Finset.univ.filter fun i => (e i).1 ∈ T₂
    have hS1_img : S₁.image (fun i => (e i).1) = T₁ := by
      ext v; simp only [Finset.mem_image, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hv
        have hvU : v ∈ (T₁ ∪ T₂ : Finset V) := Finset.mem_union_left T₂ hv
        let i := e.symm ⟨v, Finset.mem_coe.mpr hvU⟩
        have hei : (e i).1 = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, Finset.mem_coe.mpr hvU⟩)
        exact ⟨i, hei ▸ hv, hei⟩
    have hS2_img : S₂.image (fun i => (e i).1) = T₂ := by
      ext v; simp only [Finset.mem_image, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hv
        have hvU : v ∈ (T₁ ∪ T₂ : Finset V) := Finset.mem_union_right T₁ hv
        let i := e.symm ⟨v, Finset.mem_coe.mpr hvU⟩
        have hei : (e i).1 = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, Finset.mem_coe.mpr hvU⟩)
        exact ⟨i, hei ▸ hv, hei⟩
    have he_inj : Function.Injective (fun i : Fin 6 => (e i).1) :=
      fun _ _ h => e.injective (Subtype.ext h)
    have hS1_c : S₁.card = 3 := by
      rw [← Finset.card_image_of_injective S₁ he_inj, hS1_img, h1.1]
    have hS2_c : S₂.card = 3 := by
      rw [← Finset.card_image_of_injective S₂ he_inj, hS2_img, h2.1]
    have hS1_tri : S₁ = {0, 1, 2} ∨ S₁ = {3, 4, 5} :=
      prismGraph_tri_dichotomy S₁ hS1_c fun u hu v hv huv =>
        e.map_rel_iff.mp (h1.2 (e u).1 (Finset.mem_filter.mp hu).2 (e v).1 (Finset.mem_filter.mp hv).2
          (fun h => huv (he_inj h)))
    have hS2_tri : S₂ = {0, 1, 2} ∨ S₂ = {3, 4, 5} :=
      prismGraph_tri_dichotomy S₂ hS2_c fun u hu v hv huv =>
        e.map_rel_iff.mp (h2.2 (e u).1 (Finset.mem_filter.mp hu).2 (e v).1 (Finset.mem_filter.mp hv).2
          (fun h => huv (he_inj h)))
    have hS_disj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2
    have hdeg_eq : ∀ i ∈ S₁, (G.neighborFinset (e i).1 ∩ T₂).card = (prismGraph.neighborFinset i ∩ S₂).card := by
      intro i _
      suffices h : (G.neighborFinset (e i).1 ∩ S₂.image (fun j => (e j).1)).card =
          (prismGraph.neighborFinset i ∩ S₂).card by rwa [hS2_img] at h
      refine (Finset.card_bij (fun j _ => (e j).1) ?_ (fun _ _ _ _ h => he_inj h) ?_).symm
      · intro j hj
        obtain ⟨hadj, hj2⟩ := Finset.mem_inter.mp hj
        exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
              (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset prismGraph _ _).mp hadj)),
           Finset.mem_image_of_mem _ hj2⟩
      · intro y hy
        obtain ⟨hadj, hy2⟩ := Finset.mem_inter.mp hy
        obtain ⟨j, hj2, rfl⟩ := Finset.mem_image.mp hy2
        exact ⟨j, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset prismGraph _ _).mpr
              (e.map_rel_iff.mp ((SimpleGraph.mem_neighborFinset G _ _).mp hadj)), hj2⟩, rfl⟩
    unfold triCrossEdges
    rw [← hS1_img, Finset.sum_image (fun x _ y _ h => he_inj h), Finset.sum_congr rfl hdeg_eq]
    rcases hS1_tri with h1' | h1' <;> rcases hS2_tri with h2' | h2'
    · exfalso; rw [h1', h2'] at hS_disj
      exact Finset.disjoint_left.mp hS_disj
        (by decide : (0 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6)))
        (by decide : (0 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6)))
    · rw [h1', h2']; exact prismGraph_tri_cross_eq_three.1
    · rw [h1', h2']; exact prismGraph_tri_cross_eq_three.2
    · exfalso; rw [h1', h2'] at hS_disj
      exact Finset.disjoint_left.mp hS_disj
        (by decide : (3 : Fin 6) ∈ ({3, 4, 5} : Finset (Fin 6)))
        (by decide : (3 : Fin 6) ∈ ({3, 4, 5} : Finset (Fin 6)))

/-- **Theorem 2 (`conway99_triGram_entries_and_prism_iff` — `231`-Triangle Gram Matrix `G_T`):**
For **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)`:
1. `Fintype.card (Tri G) = 231`, `(triGram G)ᵀ = triGram G`, and
   `9 * triGram G T₁ T₂ = ∑ x ∈ T₁.1, ∑ y ∈ T₂.1, vertexGram G x y`;
2. `triGram G T T = 4` (even diagonal) and `(T₁.1 ∩ T₂.1).card ≠ 2` for all triangles `T₁, T₂`;
3. `(T₁.1 ∩ T₂.1).card = 1 → triCrossEdges G T₁.1 T₂.1 = 4 ∧ triGram G T₁ T₂ = 0`;
4. For disjoint `T₁, T₂`: every vertex of each triangle has `≤ 1` neighbor in the other,
   `triCrossEdges G T₁.1 T₂.1 ≤ 3`, `triGram G T₁ T₂ = 1 - (triCrossEdges G T₁.1 T₂.1 : ℤ)`
   (`∈ {1, 0, -1, -2}`), and
   `triCrossEdges G T₁.1 T₂.1 = 3 ↔ triGram G T₁ T₂ = -2 ↔ IsPrismSet G (T₁.1 ∪ T₂.1)`. -/
theorem conway99_triGram_entries_and_prism_iff (hG : IsConway99 G) :
    Fintype.card (Tri G) = 231 ∧
    (triGram G)ᵀ = triGram G ∧
    (∀ T₁ T₂ : Tri G, 9 * triGram G T₁ T₂ = ∑ x ∈ T₁.1, ∑ y ∈ T₂.1, vertexGram G x y) ∧
    (∀ T : Tri G, triGram G T T = 4) ∧
    (∀ T₁ T₂ : Tri G, (T₁.1 ∩ T₂.1).card ≠ 2) ∧
    (∀ T₁ T₂ : Tri G, (T₁.1 ∩ T₂.1).card = 1 →
      triCrossEdges G T₁.1 T₂.1 = 4 ∧ triGram G T₁ T₂ = 0) ∧
    (∀ T₁ T₂ : Tri G, Disjoint T₁.1 T₂.1 →
      (∀ u ∈ T₁.1, (G.neighborFinset u ∩ T₂.1).card ≤ 1) ∧
      (∀ v ∈ T₂.1, (G.neighborFinset v ∩ T₁.1).card ≤ 1) ∧
      triCrossEdges G T₁.1 T₂.1 ≤ 3 ∧
      triGram G T₁ T₂ = 1 - (triCrossEdges G T₁.1 T₂.1 : ℤ) ∧
      (triCrossEdges G T₁.1 T₂.1 = 3 ↔ IsPrismSet G (T₁.1 ∪ T₂.1)) ∧
      (triGram G T₁ T₂ = -2 ↔ IsPrismSet G (T₁.1 ∪ T₂.1))) := by
  classical
  refine ⟨card_tri_eq_231 hG, triGram_symm, nine_mul_triGram_eq_sum, ?_, ?_, ?_, ?_⟩
  · intro T
    have hT := (Finset.mem_filter.mp T.2).2
    simp only [triGram, Matrix.of_apply, Finset.inter_self, hT.1, tri_self_crossEdges hT]
    norm_num
  · intro T₁ T₂
    exact tri_inter_card_ne_two hG (Finset.mem_filter.mp T₁.2).2 (Finset.mem_filter.mp T₂.2).2
  · intro T₁ T₂ hinter1
    have hce := tri_shareOne_crossEdges hG (Finset.mem_filter.mp T₁.2).2
      (Finset.mem_filter.mp T₂.2).2 hinter1
    refine ⟨hce, ?_⟩
    simp only [triGram, Matrix.of_apply, hinter1, hce]; norm_num
  · intro T₁ T₂ hdisj
    have h1 := (Finset.mem_filter.mp T₁.2).2
    have h2 := (Finset.mem_filter.mp T₂.2).2
    have hd1 : ∀ u ∈ T₁.1, (G.neighborFinset u ∩ T₂.1).card ≤ 1 := fun u hu =>
      tri_disjoint_deg_le_one hG h2 hdisj hu
    have hd2 : ∀ v ∈ T₂.1, (G.neighborFinset v ∩ T₁.1).card ≤ 1 := fun v hv =>
      tri_disjoint_deg_le_one hG h1 hdisj.symm hv
    have hm_le : triCrossEdges G T₁.1 T₂.1 ≤ 3 := by
      unfold triCrossEdges
      calc
        ∑ u ∈ T₁.1, (G.neighborFinset u ∩ T₂.1).card
          ≤ ∑ _u ∈ T₁.1, 1 := Finset.sum_le_sum hd1
        _ = 3 := by rw [Finset.sum_const, smul_eq_mul, mul_one, h1.1]
    have hgt : triGram G T₁ T₂ = 1 - (triCrossEdges G T₁.1 T₂.1 : ℤ) := by
      have hi0 : (T₁.1 ∩ T₂.1).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj)
      simp only [triGram, Matrix.of_apply, hi0]; omega
    have hprism := tri_disjoint_crossEdges_eq_three_iff_prism hG h1 h2 hdisj
    refine ⟨hd1, hd2, hm_le, hgt, hprism, ?_⟩
    rw [hgt, ← hprism]; omega

end TriGramClassification

/-! ### Section 3: Exact Incidence, Frame, Duality & Even `21`-Elementary Lattice -/

section IncidenceFrameDuality

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma card_triangles_containing_edge (hG : IsConway99 G) {x y : V} (hxy : G.Adj x y) :
    ((trianglesFinset G).filter fun T => x ∈ T ∧ y ∈ T).card = 1 := by
  classical
  let w := triMate hG.srg x y
  have hxw : G.Adj x w := triMate_adj_left hG.srg hxy
  have hyw : G.Adj y w := triMate_adj_right hG.srg hxy
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hxw_ne : x ≠ w := G.ne_of_adj hxw
  have hyw_ne : y ≠ w := G.ne_of_adj hyw
  have heq : ((trianglesFinset G).filter fun T => x ∈ T ∧ y ∈ T) = {{x, y, w}} := by
    ext T
    simp only [Finset.mem_filter, trianglesFinset, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hc3, hcl⟩, hxT, hyT⟩
      have hsub : ({x, y} : Finset V) ⊆ T := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hxT; exact hyT
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_sdiff_of_subset hsub, hc3, Finset.card_pair hxy_ne] : (T \ {x, y}).card = 1)
      have hz_sd : z ∈ T \ {x, y} := by rw [hz_eq]; simp
      obtain ⟨hzT, hz_not⟩ := Finset.mem_sdiff.mp hz_sd
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
      have hzw : z = w := triMate_eq_of_adj hG.srg hxy
        (hcl x hxT z hzT fun h => hz_not.1 h.symm) (hcl y hyT z hzT fun h => hz_not.2 h.symm)
      have hT_eq : T = {x, y, z} := by
        have h1 := Finset.sdiff_union_of_subset hsub
        rw [hz_eq] at h1
        ext u; rw [← h1]; simp [or_comm]
      rw [hT_eq, hzw]
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, by simp, by simp⟩
      · rw [Finset.card_insert_of_notMem (by simp [hxy_ne, hxw_ne]), Finset.card_pair hyw_ne]
      · intro u hu v hv huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        all_goals
          first
          | exact (huv rfl).elim
          | exact hxy | exact hxy.symm
          | exact hxw | exact hxw.symm
          | exact hyw | exact hyw.symm
  rw [heq, Finset.card_singleton]

private lemma card_triangles_containing_vertex (hG : IsConway99 G) (x : V) :
    ((trianglesFinset G).filter fun T => x ∈ T).card = 7 := by
  classical
  let Tx := (trianglesFinset G).filter fun T => x ∈ T
  have hdc : ∑ u ∈ G.neighborFinset x, (Tx.filter fun T => u ∈ T).card =
      ∑ T ∈ Tx, ((G.neighborFinset x).filter fun u => u ∈ T).card := by
    have h1 : ∀ u ∈ G.neighborFinset x, (Tx.filter fun T => u ∈ T).card =
        ∑ T ∈ Tx, if u ∈ T then 1 else 0 := fun u _ => Finset.card_filter _ Tx
    have h2 : ∀ T ∈ Tx, ((G.neighborFinset x).filter fun u => u ∈ T).card =
        ∑ u ∈ G.neighborFinset x, if u ∈ T then 1 else 0 := fun T _ => Finset.card_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl fun T hT => (h2 T hT).symm]
  have hL : ∀ u ∈ G.neighborFinset x, (Tx.filter fun T => u ∈ T).card = 1 := by
    intro u hu
    have hxu : G.Adj x u := (SimpleGraph.mem_neighborFinset G _ _).mp hu
    have hflt : Tx.filter (fun T => u ∈ T) = (trianglesFinset G).filter fun T => x ∈ T ∧ u ∈ T := by
      ext T; simp [Tx, and_assoc]
    rw [hflt, card_triangles_containing_edge hG hxu]
  have hR : ∀ T ∈ Tx, ((G.neighborFinset x).filter fun u => u ∈ T).card = 2 := by
    intro T hT
    obtain ⟨hTri, hxT⟩ := Finset.mem_filter.mp hT
    obtain ⟨hc3, hcl⟩ := (Finset.mem_filter.mp hTri).2
    have heq : (G.neighborFinset x).filter (fun u => u ∈ T) = T.erase x := by
      ext u
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      exact ⟨fun ⟨hadj, huT⟩ => ⟨(G.ne_of_adj hadj).symm, huT⟩,
        fun ⟨hne, huT⟩ => ⟨hcl x hxT u huT hne.symm, huT⟩⟩
    rw [heq, Finset.card_erase_of_mem hxT, hc3]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, mul_one, hG.srg.deg x] at hdc
  dsimp only [Tx] at hdc
  omega

private lemma triIncMat_transpose_mul_self (hG : IsConway99 G) :
    (triIncMat G)ᵀ * triIncMat G = (7 : ℤ) • (1 : Matrix V V ℤ) + G.adjMatrix ℤ := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  have hsum : (∑ T : Tri G, (triIncMat G)ᵀ x T * triIncMat G T y) =
      (((trianglesFinset G).filter fun T => x ∈ T ∧ y ∈ T).card : ℤ) := by
    have hpt : ∀ T : Tri G, (triIncMat G)ᵀ x T * triIncMat G T y =
        if x ∈ T.1 ∧ y ∈ T.1 then (1 : ℤ) else 0 := fun T => by
      simp only [Matrix.transpose_apply, triIncMat, Matrix.of_apply]
      by_cases hx : x ∈ T.1 <;> by_cases hy : y ∈ T.1 <;> simp [hx, hy]
    simp_rw [hpt]
    rw [Finset.sum_coe_sort (trianglesFinset G) (fun T => if x ∈ T ∧ y ∈ T then (1 : ℤ) else 0),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    SimpleGraph.adjMatrix_apply]
  by_cases hxy : x = y
  · subst hxy
    have hflt : ((trianglesFinset G).filter fun T => x ∈ T ∧ x ∈ T) =
        (trianglesFinset G).filter fun T => x ∈ T := by ext T; simp
    rw [hflt, card_triangles_containing_vertex hG x]; simp
  · simp only [hxy, ↓reduceIte, mul_zero, zero_add]
    by_cases hadj : G.Adj x y
    · rw [card_triangles_containing_edge hG hadj]; simp [hadj]
    · have hempty : ((trianglesFinset G).filter fun T => x ∈ T ∧ y ∈ T) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro T hT
        obtain ⟨hTri, hx, hy⟩ := Finset.mem_filter.mp hT
        exact hadj ((Finset.mem_filter.mp hTri).2.2 x hx y hy hxy)
      rw [hempty, Finset.card_empty]; simp [hadj]

private lemma nine_smul_triGram_eq :
    (9 : ℤ) • triGram G = triIncMat G * vertexGram G * (triIncMat G)ᵀ := by
  ext T₁ T₂
  simp only [Matrix.smul_apply, smul_eq_mul, nine_mul_triGram_eq_sum]
  rw [Matrix.mul_apply]
  have h1 : ∀ y : V, (triIncMat G * vertexGram G) T₁ y * (triIncMat G)ᵀ y T₂ =
      if y ∈ T₂.1 then ∑ x ∈ T₁.1, vertexGram G x y else 0 := by
    intro y
    rw [Matrix.mul_apply]
    have hrow : (∑ x : V, triIncMat G T₁ x * vertexGram G x y) = ∑ x ∈ T₁.1, vertexGram G x y := by
      have hpt : ∀ x : V, triIncMat G T₁ x * vertexGram G x y =
          if x ∈ T₁.1 then vertexGram G x y else 0 := fun x => by
        simp only [triIncMat, Matrix.of_apply]; split_ifs <;> ring
      simp_rw [hpt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hrow]
    simp only [Matrix.transpose_apply, triIncMat, Matrix.of_apply]
    split_ifs <;> ring
  simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_comm

private lemma triGram_mul_self (hG : IsConway99 G) :
    triGram G * triGram G = (21 : ℤ) • triGram G := by
  have h81 : (81 : ℤ) • (triGram G * triGram G) = (81 : ℤ) • ((21 : ℤ) • triGram G) := by
    let M := triIncMat G
    have hMTM := triIncMat_transpose_mul_self hG
    have h9 := nine_smul_triGram_eq (G := G)
    calc
      (81 : ℤ) • (triGram G * triGram G)
        = ((9 : ℤ) • triGram G) * ((9 : ℤ) • triGram G) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
      _ = (M * vertexGram G * Mᵀ) * (M * vertexGram G * Mᵀ) := by rw [h9]
      _ = M * (vertexGram G * (Mᵀ * M)) * vertexGram G * Mᵀ := by
          simp only [Matrix.mul_assoc]
      _ = M * (vertexGram G * ((7 : ℤ) • (1 : Matrix V V ℤ) + G.adjMatrix ℤ)) * vertexGram G * Mᵀ := by
          rw [hMTM]
      _ = M * ((3 : ℤ) • vertexGram G) * vertexGram G * Mᵀ := by
          have h3 : vertexGram G * ((7 : ℤ) • (1 : Matrix V V ℤ) + G.adjMatrix ℤ) =
              (3 : ℤ) • vertexGram G := by
            rw [mul_add, Matrix.mul_smul, Matrix.mul_one, vertexGram_mul_adjMatrix hG]
            ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
          rw [h3]
      _ = (3 : ℤ) • (M * (vertexGram G * vertexGram G) * Mᵀ) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (189 : ℤ) • (M * vertexGram G * Mᵀ) := by
          rw [vertexGram_mul_self hG]
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]; norm_num
      _ = (189 : ℤ) • ((9 : ℤ) • triGram G) := by rw [← h9]
      _ = (81 : ℤ) • ((21 : ℤ) • triGram G) := by rw [smul_smul, smul_smul]; norm_num
  ext T₁ T₂
  have h := congrArg (fun X : Matrix (Tri G) (Tri G) ℤ => X T₁ T₂) h81
  simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
  linarith

private lemma three_smul_triIncMat_transpose_mul_triGram (hG : IsConway99 G) :
    (3 : ℤ) • ((triIncMat G)ᵀ * triGram G) = vertexGram G * (triIncMat G)ᵀ := by
  have h9 : (9 : ℤ) • ((triIncMat G)ᵀ * triGram G) = (3 : ℤ) • (vertexGram G * (triIncMat G)ᵀ) := by
    let M := triIncMat G
    calc
      (9 : ℤ) • (Mᵀ * triGram G)
        = Mᵀ * ((9 : ℤ) • triGram G) := by rw [Matrix.mul_smul]
      _ = Mᵀ * (M * vertexGram G * Mᵀ) := by rw [nine_smul_triGram_eq]
      _ = (Mᵀ * M) * vertexGram G * Mᵀ := by simp only [Matrix.mul_assoc]
      _ = ((7 : ℤ) • (1 : Matrix V V ℤ) + G.adjMatrix ℤ) * vertexGram G * Mᵀ := by
          rw [triIncMat_transpose_mul_self hG]
      _ = ((3 : ℤ) • vertexGram G) * Mᵀ := by
          have h3 : ((7 : ℤ) • (1 : Matrix V V ℤ) + G.adjMatrix ℤ) * vertexGram G =
              (3 : ℤ) • vertexGram G := by
            rw [add_mul, Matrix.smul_mul, Matrix.one_mul, adjMatrix_mul_vertexGram hG]
            ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
          rw [h3]
      _ = (3 : ℤ) • (vertexGram G * Mᵀ) := by rw [Matrix.smul_mul]
  ext x T
  have h := congrArg (fun X : Matrix V (Tri G) ℤ => X x T) h9
  simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
  linarith

private lemma three_smul_triGram_mul_triIncMat (hG : IsConway99 G) :
    (3 : ℤ) • (triGram G * triIncMat G) = triIncMat G * vertexGram G := by
  have ht := congrArg Matrix.transpose (three_smul_triIncMat_transpose_mul_triGram hG)
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, triGram_symm, vertexGram_symm] at ht
  exact ht

private lemma triIncMat_transpose_mul_triGram_mul (hG : IsConway99 G) :
    (triIncMat G)ᵀ * triGram G * triIncMat G = vertexGram G := by
  have h3 : (3 : ℤ) • ((triIncMat G)ᵀ * triGram G * triIncMat G) = (3 : ℤ) • vertexGram G := by
    let M := triIncMat G
    calc
      (3 : ℤ) • (Mᵀ * triGram G * M)
        = ((3 : ℤ) • (Mᵀ * triGram G)) * M := by rw [Matrix.smul_mul]
      _ = (vertexGram G * Mᵀ) * M := by rw [three_smul_triIncMat_transpose_mul_triGram hG]
      _ = vertexGram G * (Mᵀ * M) := by rw [Matrix.mul_assoc]
      _ = vertexGram G * ((7 : ℤ) • (1 : Matrix V V ℤ) + G.adjMatrix ℤ) := by
          rw [triIncMat_transpose_mul_self hG]
      _ = (3 : ℤ) • vertexGram G := by
          rw [mul_add, Matrix.mul_smul, Matrix.mul_one, vertexGram_mul_adjMatrix hG]
          ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  ext u v
  have h := congrArg (fun X : Matrix V V ℤ => X u v) h3
  simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
  linarith

private lemma triGram_mul_triIncMat_mul_transpose (hG : IsConway99 G) :
    triGram G * (triIncMat G * (triIncMat G)ᵀ) = (3 : ℤ) • triGram G := by
  have h3 : (3 : ℤ) • (triGram G * (triIncMat G * (triIncMat G)ᵀ)) =
      (3 : ℤ) • ((3 : ℤ) • triGram G) := by
    calc
      (3 : ℤ) • (triGram G * (triIncMat G * (triIncMat G)ᵀ))
        = ((3 : ℤ) • (triGram G * triIncMat G)) * (triIncMat G)ᵀ := by
          rw [← Matrix.mul_assoc, Matrix.smul_mul]
      _ = (triIncMat G * vertexGram G) * (triIncMat G)ᵀ := by
          rw [three_smul_triGram_mul_triIncMat hG]
      _ = (9 : ℤ) • triGram G := nine_smul_triGram_eq.symm
      _ = (3 : ℤ) • ((3 : ℤ) • triGram G) := by rw [smul_smul]; norm_num
  ext T₁ T₂
  have h := congrArg (fun X : Matrix (Tri G) (Tri G) ℤ => X T₁ T₂) h3
  simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
  linarith

private lemma triGram_mulVec_ones (hG : IsConway99 G) :
    (triGram G).mulVec (fun _ => 1) = 0 := by
  have hMT1 : (triIncMat G)ᵀ.mulVec (fun _ => 1) = fun _ => (7 : ℤ) := by
    ext x
    rw [Matrix.mulVec, dotProduct]
    have hpt : ∀ T : Tri G, (triIncMat G)ᵀ x T * 1 = if x ∈ T.1 then (1 : ℤ) else 0 := fun T => by
      simp [triIncMat]
    simp_rw [hpt]
    rw [Finset.sum_coe_sort (trianglesFinset G) (fun T => if x ∈ T then (1 : ℤ) else 0),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_triangles_containing_vertex hG x]
    norm_num
  have h9 : (9 : ℤ) • (triGram G).mulVec (fun _ => 1) = 0 := by
    calc
      (9 : ℤ) • (triGram G).mulVec (fun _ => 1)
        = ((9 : ℤ) • triGram G).mulVec (fun _ => 1) := (Matrix.smul_mulVec ..).symm
      _ = (triIncMat G * vertexGram G * (triIncMat G)ᵀ).mulVec (fun _ => 1) := by
          rw [nine_smul_triGram_eq]
      _ = (triIncMat G).mulVec ((vertexGram G).mulVec ((triIncMat G)ᵀ.mulVec (fun _ => 1))) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (triIncMat G).mulVec ((vertexGram G).mulVec ((7 : ℤ) • fun _ => 1)) := by
          rw [hMT1]; rfl
      _ = 0 := by
          rw [Matrix.mulVec_smul, vertexGram_mulVec_ones hG, smul_zero, Matrix.mulVec_zero]
  ext T
  have h := congrFun h9 T
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
  linarith

private lemma trace_triGram (hG : IsConway99 G) :
    (triGram G).trace = 924 := by
  have hdiag : ∀ T : Tri G, triGram G T T = 4 := (conway99_triGram_entries_and_prism_iff hG).2.2.2.1
  simp only [Matrix.trace, Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ,
    card_tri_eq_231 hG, nsmul_eq_mul]
  norm_num

private lemma even_quad_of_symm_even_diag {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) (hsym : Mᵀ = M) (hdiag : ∀ i : α, 2 ∣ M i i) (c : α → ℤ) :
    2 ∣ (c ⬝ᵥ M.mulVec c) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let f : α → α → ℤ := fun i j => c i * (M i j * c j)
  have hf_sym : ∀ i j : α, f i j = f j i := fun i j => by
    dsimp only [f]
    have hji : M j i = M i j := congrArg (fun X : Matrix α α ℤ => X i j) hsym
    rw [hji]; ring
  have hsplit : c ⬝ᵥ M.mulVec c =
      (∑ i : α, f i i) +
      (∑ i : α, ∑ j ∈ Finset.univ.filter (fun j => e i < e j), f i j) +
      (∑ i : α, ∑ j ∈ Finset.univ.filter (fun j => e j < e i), f i j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hrow : ∀ i : α, (∑ j : α, f i j) =
        f i i + (∑ j ∈ Finset.univ.filter (fun j => e i < e j), f i j) +
        (∑ j ∈ Finset.univ.filter (fun j => e j < e i), f i j) := by
      intro i
      have h1 : (∑ j : α, f i j) =
          (∑ j ∈ Finset.univ.filter (fun j => e j = e i), f i j) +
          (∑ j ∈ Finset.univ.filter (fun j => e j ≠ e i), f i j) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => e j = e i) (f i)).symm
      have hdiag_f : Finset.univ.filter (fun j : α => e j = e i) = {i} := by
        ext j; simp [e.injective.eq_iff]
      have hne_split : Finset.univ.filter (fun j : α => e j ≠ e i) =
          Finset.univ.filter (fun j : α => e i < e j) ∪ Finset.univ.filter (fun j : α => e j < e i) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ⟨fun h => lt_or_gt_of_ne h.symm, fun h => h.elim ne_of_gt ne_of_lt⟩
      have hdisj : Disjoint (Finset.univ.filter fun j : α => e i < e j)
          (Finset.univ.filter fun j : α => e j < e i) := by
        rw [Finset.disjoint_left]; intro j h1' h2'
        exact lt_asymm (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2').2
      rw [h1, hdiag_f, Finset.sum_singleton, hne_split, Finset.sum_union hdisj, add_assoc]
    simp_rw [f] at hrow
    simp_rw [hrow, Finset.sum_add_distrib]
    rfl
  have hgt_eq : (∑ i : α, ∑ j ∈ Finset.univ.filter (fun j => e j < e i), f i j) =
      ∑ i : α, ∑ j ∈ Finset.univ.filter (fun j => e i < e j), f i j := by
    have hL : (∑ i : α, ∑ j ∈ Finset.univ.filter (fun j => e j < e i), f i j) =
        ∑ i : α, ∑ j : α, if e j < e i then f i j else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
    have hR : (∑ i : α, ∑ j ∈ Finset.univ.filter (fun j => e i < e j), f i j) =
        ∑ i : α, ∑ j : α, if e i < e j then f i j else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hf_sym j i]
  rw [hsplit, hgt_eq, add_assoc]
  refine dvd_add (Finset.dvd_sum fun i _ => ?_) ?_
  · obtain ⟨k, hk⟩ := hdiag i
    exact ⟨c i * (k * c i), by dsimp only [f]; rw [hk]; ring⟩
  · exact ⟨∑ i : α, ∑ j ∈ Finset.univ.filter (fun j => e i < e j), f i j, by ring⟩

/-- **Theorem 3 (`conway99_triGram_incidence_frame_and_duality` — Incidence, Frame, Duality & `Λ₄₄`):**
For **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)`, letting `M := triIncMat G` (`231 × 99`):
1. Every vertex `x : V` lies in exact `7` mutually orthogonal norm-`4` triangles;
2. Pure-`ℤ` matrix algebra:
   - `Mᵀ * M = 7 I + A`,
   - `9 • triGram G = M * vertexGram G * Mᵀ`,
   - **`triGram G * triGram G = 21 • triGram G`**,
   - **`3 • (Mᵀ * triGram G) = vertexGram G * Mᵀ`** and **`3 • (triGram G * M) = M * vertexGram G`**,
   - **`Mᵀ * triGram G * M = vertexGram G`** and **`triGram G * (M * Mᵀ) = 3 • triGram G`**,
   - `(triGram G).mulVec (fun _ => 1) = 0`, `(triGram G).trace = 924` (`= 21 · 44`), and
     `Module.finrank ℚ (LinearMap.range ((triGram G).map (Int.cast : ℤ → ℚ)).mulVecLin) = 44`;
3. Even integral PSD lattice & `21`-elementary duality:
   - `21 * (c ⬝ᵥ G_T c) = ∑_T (G_T c)_T² ≥ 0`, `0 ≤ c ⬝ᵥ G_T c`, `c ⬝ᵥ G_T c = 0 ↔ G_T c = 0`,
     and **`2 ∣ (c ⬝ᵥ G_T c)`** (even lattice);
   - **`21 Λ* ⊆ Λ`:** `G_T a = d • k → G_T (21 a - d k) = 0` for all `d : ℤ`, `a k : Tri G → ℤ`;
   - **`Λ_u ⊆ Λ`:** `(M v) ⬝ᵥ G_T (M v) = v ⬝ᵥ G_v v` for all `v : V → ℤ`;
   - **`3 Λ ⊆ Λ_u`:** `G_T (M (Mᵀ c) - 3 c) = 0` and `(Mᵀ c) ⬝ᵥ G_v (Mᵀ c) = 9 * (c ⬝ᵥ G_T c)` for all `c`. -/
theorem conway99_triGram_incidence_frame_and_duality (hG : IsConway99 G) :
    let M := triIncMat G
    (∀ x : V, ((trianglesFinset G).filter fun T => x ∈ T).card = 7) ∧
    Mᵀ * M = (7 : ℤ) • (1 : Matrix V V ℤ) + G.adjMatrix ℤ ∧
    (9 : ℤ) • triGram G = M * vertexGram G * Mᵀ ∧
    triGram G * triGram G = (21 : ℤ) • triGram G ∧
    (3 : ℤ) • (Mᵀ * triGram G) = vertexGram G * Mᵀ ∧
    (3 : ℤ) • (triGram G * M) = M * vertexGram G ∧
    Mᵀ * triGram G * M = vertexGram G ∧
    triGram G * (M * Mᵀ) = (3 : ℤ) • triGram G ∧
    (triGram G).mulVec (fun _ => 1) = 0 ∧
    (triGram G).trace = 924 ∧
    Module.finrank ℚ (LinearMap.range ((triGram G).map (Int.cast : ℤ → ℚ)).mulVecLin) = 44 ∧
    (∀ c : Tri G → ℤ,
      21 * (c ⬝ᵥ (triGram G).mulVec c) = ∑ T : Tri G, ((triGram G).mulVec c T) ^ 2 ∧
      0 ≤ c ⬝ᵥ (triGram G).mulVec c ∧
      (c ⬝ᵥ (triGram G).mulVec c = 0 ↔ (triGram G).mulVec c = 0) ∧
      2 ∣ (c ⬝ᵥ (triGram G).mulVec c)) ∧
    (∀ (d : ℤ) (a k : Tri G → ℤ), (triGram G).mulVec a = d • k →
      (triGram G).mulVec ((21 : ℤ) • a - d • k) = 0) ∧
    (∀ v : V → ℤ, (M.mulVec v) ⬝ᵥ (triGram G).mulVec (M.mulVec v) = v ⬝ᵥ (vertexGram G).mulVec v) ∧
    (∀ c : Tri G → ℤ,
      (triGram G).mulVec (M.mulVec (Mᵀ.mulVec c) - (3 : ℤ) • c) = 0 ∧
      (Mᵀ.mulVec c) ⬝ᵥ (vertexGram G).mulVec (Mᵀ.mulVec c) = 9 * (c ⬝ᵥ (triGram G).mulVec c)) := by
  intro M
  have hsq := triGram_mul_self hG
  have htr := trace_triGram hG
  have hrank : Module.finrank ℚ (LinearMap.range ((triGram G).map (Int.cast : ℤ → ℚ)).mulVecLin) = 44 :=
    finrank_rat_of_sq_eq_smul (triGram G) 21 (by norm_num) 44 hsq (by rw [htr]; norm_num)
  have hdiag2 : ∀ T : Tri G, 2 ∣ triGram G T T := fun T => by
    rw [(conway99_triGram_entries_and_prism_iff hG).2.2.2.1 T]; exact ⟨2, by norm_num⟩
  have h21dual : ∀ (d : ℤ) (a k : Tri G → ℤ), (triGram G).mulVec a = d • k →
      (triGram G).mulVec ((21 : ℤ) • a - d • k) = 0 := by
    intro d a k hda
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, ← hda, Matrix.mulVec_mulVec, hsq, Matrix.smul_mulVec,
      sub_self]
  have hLu_sub : ∀ v : V → ℤ,
      (M.mulVec v) ⬝ᵥ (triGram G).mulVec (M.mulVec v) = v ⬝ᵥ (vertexGram G).mulVec v := by
    intro v
    dsimp only [M]
    calc
      ((triIncMat G).mulVec v) ⬝ᵥ (triGram G).mulVec ((triIncMat G).mulVec v)
        = (v ᵥ* (triIncMat G)ᵀ) ⬝ᵥ (triGram G * triIncMat G).mulVec v := by
          rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose]
      _ = v ⬝ᵥ ((triIncMat G)ᵀ * (triGram G * triIncMat G)).mulVec v := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = v ⬝ᵥ (vertexGram G).mulVec v := by
          rw [← Matrix.mul_assoc, triIncMat_transpose_mul_triGram_mul hG]
  have h3L_sub : ∀ c : Tri G → ℤ,
      (triGram G).mulVec (M.mulVec (Mᵀ.mulVec c) - (3 : ℤ) • c) = 0 ∧
      (Mᵀ.mulVec c) ⬝ᵥ (vertexGram G).mulVec (Mᵀ.mulVec c) = 9 * (c ⬝ᵥ (triGram G).mulVec c) := by
    intro c
    dsimp only [M]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, triGram_mul_triIncMat_mul_transpose hG, Matrix.smul_mulVec, sub_self]
    · calc
        ((triIncMat G)ᵀ.mulVec c) ⬝ᵥ (vertexGram G).mulVec ((triIncMat G)ᵀ.mulVec c)
          = (c ᵥ* triIncMat G) ⬝ᵥ (vertexGram G * (triIncMat G)ᵀ).mulVec c := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
        _ = c ⬝ᵥ (triIncMat G * (vertexGram G * (triIncMat G)ᵀ)).mulVec c := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = c ⬝ᵥ ((9 : ℤ) • triGram G).mulVec c := by
            rw [← Matrix.mul_assoc, ← nine_smul_triGram_eq]
        _ = 9 * (c ⬝ᵥ (triGram G).mulVec c) := by
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact ⟨card_triangles_containing_vertex hG, triIncMat_transpose_mul_self hG,
    nine_smul_triGram_eq, hsq, three_smul_triIncMat_transpose_mul_triGram hG,
    three_smul_triGram_mul_triIncMat hG, triIncMat_transpose_mul_triGram_mul hG,
    triGram_mul_triIncMat_mul_transpose hG, triGram_mulVec_ones hG, htr, hrank,
    fun c =>
      let ⟨h1, h2, h3⟩ := symm_sq_smul_sos (triGram G) 21 (by norm_num) triGram_symm hsq c
      ⟨h1, h2, h3, even_quad_of_symm_even_diag (triGram G) triGram_symm hdiag2 c⟩,
    h21dual, hLu_sub, h3L_sub⟩

end IncidenceFrameDuality

/-! ### Section 4: Exact Disjoint-Triangle Cross-Edge Profile -/

section DisjointProfile

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma card_shareOne_triangles (hG : IsConway99 G) {T : Finset V}
    (hT : T ∈ trianglesFinset G) :
    ((trianglesFinset G).filter fun T' => (T ∩ T').card = 1).card = 18 := by
  classical
  let S1 := (trianglesFinset G).filter fun T' => (T ∩ T').card = 1
  have hT_tri := (Finset.mem_filter.mp hT).2
  have hdc : ∑ x ∈ T, (S1.filter fun T' => x ∈ T').card =
      ∑ T' ∈ S1, (T.filter fun x => x ∈ T').card := by
    have h1 : ∀ x ∈ T, (S1.filter fun T' => x ∈ T').card = ∑ T' ∈ S1, if x ∈ T' then 1 else 0 :=
      fun x _ => Finset.card_filter _ S1
    have h2 : ∀ T' ∈ S1, (T.filter fun x => x ∈ T').card = ∑ x ∈ T, if x ∈ T' then 1 else 0 :=
      fun T' _ => Finset.card_filter _ T
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl fun T' hT' => (h2 T' hT').symm]
  have hL : ∀ x ∈ T, (S1.filter fun T' => x ∈ T').card = 6 := by
    intro x hx
    have heq : S1.filter (fun T' => x ∈ T') = ((trianglesFinset G).filter fun T' => x ∈ T').erase T := by
      ext T'
      simp only [Finset.mem_filter, Finset.mem_erase, S1]
      constructor
      · rintro ⟨⟨hT', hc1⟩, hx'⟩
        refine ⟨?_, hT', hx'⟩
        intro hEq; subst hEq; rw [Finset.inter_self, hT_tri.1] at hc1; omega
      · rintro ⟨hne, hT', hx'⟩
        refine ⟨⟨hT', ?_⟩, hx'⟩
        have hT'_tri := (Finset.mem_filter.mp hT').2
        have hpos : 1 ≤ (T ∩ T').card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hx'⟩⟩
        have hle3 : (T ∩ T').card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hT_tri.1
        have hne2 : (T ∩ T').card ≠ 2 := tri_inter_card_ne_two hG hT_tri hT'_tri
        have hne3 : (T ∩ T').card ≠ 3 := by
          intro h3
          have hsub1 : T ∩ T' = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hT_tri.1, h3])
          have hsub2 : T ∩ T' = T' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hT'_tri.1, h3])
          exact hne (hsub2.symm.trans hsub1)
        omega
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hT, hx⟩),
      card_triangles_containing_vertex hG x]
  have hR : ∀ T' ∈ S1, (T.filter fun x => x ∈ T').card = 1 := by
    intro T' hT'
    have hflt : T.filter (fun x => x ∈ T') = T ∩ T' := by ext x; simp
    rw [hflt, (Finset.mem_filter.mp hT').2]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, mul_one, hT_tri.1] at hdc
  dsimp only [S1] at hdc
  omega

private lemma triDisjCrossCount_three_eq_prism (hG : IsConway99 G) {T : Finset V}
    (hT : T ∈ trianglesFinset G) :
    triDisjCrossCount G T 3 = triPrismCount G T := by
  classical
  have hT_tri := (Finset.mem_filter.mp hT).2
  unfold triDisjCrossCount triPrismCount
  refine Finset.card_bij (fun T' _ => T ∪ T') ?_ ?_ ?_
  · intro T' hT'
    obtain ⟨hT'm, hdisj, hm3⟩ := Finset.mem_filter.mp hT'
    have hprism := (tri_disjoint_crossEdges_eq_three_iff_prism hG hT_tri
      (Finset.mem_filter.mp hT'm).2 hdisj).mp hm3
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprism⟩, Finset.subset_union_left⟩
  · intro T₁ hT₁ T₂ hT₂ hEq
    have hd1 := (Finset.mem_filter.mp hT₁).2.1
    have hd2 := (Finset.mem_filter.mp hT₂).2.1
    have hs1 : (T ∪ T₁) \ T = T₁ := Finset.union_sdiff_cancel_left hd1
    have hs2 : (T ∪ T₂) \ T = T₂ := Finset.union_sdiff_cancel_left hd2
    rw [← hs1, ← hs2, hEq]
  · intro K hK
    obtain ⟨hKm, hTK⟩ := Finset.mem_filter.mp hK
    obtain ⟨e⟩ := (Finset.mem_filter.mp hKm).2
    let T' : Finset V := K \ T
    have hdisj : Disjoint T T' := Finset.disjoint_sdiff
    have hunion : T ∪ T' = K := Finset.union_sdiff_of_subset hTK
    -- Show `T'` is the complementary triangle of the prism `K`
    let S₁ : Finset (Fin 6) := Finset.univ.filter fun i => (e i).1 ∈ T
    let S₂ : Finset (Fin 6) := Finset.univ.filter fun i => (e i).1 ∈ T'
    have he_inj : Function.Injective (fun i : Fin 6 => (e i).1) :=
      fun _ _ h => e.injective (Subtype.ext h)
    have hS1_img : S₁.image (fun i => (e i).1) = T := by
      ext v; simp only [Finset.mem_image, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hv
        let i := e.symm ⟨v, Finset.mem_coe.mpr (hTK hv)⟩
        have hei : (e i).1 = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, Finset.mem_coe.mpr (hTK hv)⟩)
        exact ⟨i, hei ▸ hv, hei⟩
    have hS2_img : S₂.image (fun i => (e i).1) = T' := by
      ext v; simp only [Finset.mem_image, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hv
        have hvK : v ∈ K := (Finset.mem_sdiff.mp hv).1
        let i := e.symm ⟨v, Finset.mem_coe.mpr hvK⟩
        have hei : (e i).1 = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, Finset.mem_coe.mpr hvK⟩)
        exact ⟨i, hei ▸ hv, hei⟩
    have hS1_c : S₁.card = 3 := by
      rw [← Finset.card_image_of_injective S₁ he_inj, hS1_img, hT_tri.1]
    have hS1_tri : S₁ = {0, 1, 2} ∨ S₁ = {3, 4, 5} :=
      prismGraph_tri_dichotomy S₁ hS1_c fun u hu v hv huv =>
        e.map_rel_iff.mp (hT_tri.2 (e u).1 (Finset.mem_filter.mp hu).2 (e v).1 (Finset.mem_filter.mp hv).2
          (fun h => huv (he_inj h)))
    have hS2_eq : S₂ = S₁ᶜ := by
      ext i
      simp only [S₁, S₂, T', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_sdiff]
      exact ⟨And.right, fun h => ⟨Finset.mem_coe.mp (e i).2, h⟩⟩
    have hS2_tri : IsTriangleSet prismGraph S₂ := by
      rw [hS2_eq]
      rcases hS1_tri with h1' | h1'
      · rw [h1']; exact prismGraph_compl_tri.1
      · rw [h1']; exact prismGraph_compl_tri.2
    have hT'_tri : IsTriangleSet G T' := by
      refine ⟨?_, ?_⟩
      · rw [← hS2_img, Finset.card_image_of_injective S₂ he_inj, hS2_tri.1]
      · intro u hu v hv huv
        rw [← hS2_img] at hu hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        exact e.map_rel_iff.mpr (hS2_tri.2 i hi j hj (fun h => huv (congrArg (fun k => (e k).1) h)))
    have hm3 : triCrossEdges G T T' = 3 :=
      (tri_disjoint_crossEdges_eq_three_iff_prism hG hT_tri hT'_tri hdisj).mpr (hunion.symm ▸ ⟨e⟩)
    exact ⟨T', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'_tri⟩, hdisj, hm3⟩, hunion⟩

/-- **Theorem 4 (`conway99_tri_disjoint_cross_edge_profile` — Exact Disjoint-Triangle Cross-Edge Profile):**
For **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)` and **ANY** triangle `T ∈ trianglesFinset G`,
letting `p := triPrismCount G T`:
- `18` triangles share `1` vertex with `T`, and `212` triangles are disjoint from `T`;
- `(n₀, n₁, n₂, n₃) = (32 - p, 144 + 3 * p, 36 - 3 * p, p)` where `n_m = triDisjCrossCount G T m`;
- `p ≤ 12` (directly from `G_T² = 21 G_T` via `n₂ = 36 - 3 p ≥ 0`) and `p ≠ 11`. -/
theorem conway99_tri_disjoint_cross_edge_profile (hG : IsConway99 G) {T : Finset V}
    (hT : T ∈ trianglesFinset G) :
    let p := triPrismCount G T
    ((trianglesFinset G).filter fun T' => (T ∩ T').card = 1).card = 18 ∧
    ((trianglesFinset G).filter fun T' => Disjoint T T').card = 212 ∧
    triDisjCrossCount G T 3 = p ∧
    triDisjCrossCount G T 0 = 32 - p ∧
    triDisjCrossCount G T 1 = 144 + 3 * p ∧
    triDisjCrossCount G T 2 = 36 - 3 * p ∧
    p ≤ 12 ∧ p ≠ 11 := by
  classical
  intro p
  have hT_tri := (Finset.mem_filter.mp hT).2
  have hTri231 : (trianglesFinset G).card = 231 := (conway99_c4_partition_and_prism_counts hG).1
  have hS1_18 := card_shareOne_triangles hG hT
  let t0 : Tri G := ⟨T, hT⟩
  -- Partition `trianglesFinset G` into `{T}`, `Share1`, and `Disj`
  let S0 : Finset (Finset V) := {T}
  let S1 : Finset (Finset V) := (trianglesFinset G).filter fun T' => (T ∩ T').card = 1
  let D : Finset (Finset V) := (trianglesFinset G).filter fun T' => Disjoint T T'
  have hpart_eq : trianglesFinset G = S0 ∪ (S1 ∪ D) := by
    ext T'
    simp only [S0, S1, D, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
    constructor
    · intro hT'
      by_cases hEq : T' = T
      · exact Or.inl hEq
      · right
        have hT'_tri := (Finset.mem_filter.mp hT').2
        have hle3 : (T ∩ T').card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hT_tri.1
        have hne2 := tri_inter_card_ne_two hG hT_tri hT'_tri
        have hne3 : (T ∩ T').card ≠ 3 := by
          intro h3
          have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hT_tri.1, h3])
          have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hT'_tri.1, h3])
          exact hEq (h2.symm.trans h1)
        by_cases h0 : (T ∩ T').card = 0
        · exact Or.inr ⟨hT', Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)⟩
        · exact Or.inl ⟨hT', by omega⟩
    · rintro (rfl | ⟨hT', _⟩ | ⟨hT', _⟩) <;> assumption
  have hd_S1_D : Disjoint S1 D := by
    rw [Finset.disjoint_left]; intro T' h1 h2
    have h0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp (Finset.mem_filter.mp h2).2)
    have h1' := (Finset.mem_filter.mp h1).2
    omega
  have hd_S0_rest : Disjoint S0 (S1 ∪ D) := by
    rw [Finset.disjoint_left]; intro T' h0 hrest
    rw [Finset.mem_singleton.mp h0] at hrest
    rcases Finset.mem_union.mp hrest with h1 | h2
    · have hc := (Finset.mem_filter.mp h1).2; rw [Finset.inter_self, hT_tri.1] at hc; omega
    · have hd := (Finset.mem_filter.mp h2).2
      have h0' := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hd)
      rw [Finset.inter_self, hT_tri.1] at h0'; omega
  have hD212 : D.card = 212 := by
    have h := congrArg Finset.card hpart_eq
    rw [hTri231, Finset.card_union_of_disjoint hd_S0_rest, Finset.card_union_of_disjoint hd_S1_D,
      Finset.card_singleton, hS1_18] at h
    omega
  -- Partition `D` into `D0 ⊔ D1 ⊔ D2 ⊔ D3` by `triCrossEdges G T T' ∈ {0, 1, 2, 3}`
  let Dm : ℕ → Finset (Finset V) := fun m => (trianglesFinset G).filter fun T' =>
    Disjoint T T' ∧ triCrossEdges G T T' = m
  have hD_part : D = Dm 0 ∪ (Dm 1 ∪ (Dm 2 ∪ Dm 3)) := by
    ext T'
    simp only [D, Dm, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hT', hdisj⟩
      have hm_le : triCrossEdges G T T' ≤ 3 :=
        (conway99_triGram_entries_and_prism_iff hG).2.2.2.2.2.2 t0 ⟨T', hT'⟩ hdisj |>.2.2.1
      have hm_cases : triCrossEdges G T T' = 0 ∨ triCrossEdges G T T' = 1 ∨
          triCrossEdges G T T' = 2 ∨ triCrossEdges G T T' = 3 := by omega
      rcases hm_cases with h | h | h | h
      · exact Or.inl ⟨hT', hdisj, h⟩
      · exact Or.inr (Or.inl ⟨hT', hdisj, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hT', hdisj, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hT', hdisj, h⟩))
    · rintro (⟨hT', hdisj, _⟩ | ⟨hT', hdisj, _⟩ | ⟨hT', hdisj, _⟩ | ⟨hT', hdisj, _⟩) <;>
        exact ⟨hT', hdisj⟩
  have hDm_disj : ∀ {a b : ℕ}, a ≠ b → Disjoint (Dm a) (Dm b) := fun hab => by
    rw [Finset.disjoint_left]; intro T' ha hb
    exact hab ((Finset.mem_filter.mp ha).2.2.symm.trans (Finset.mem_filter.mp hb).2.2)
  have hn_sum : (Dm 0).card + (Dm 1).card + (Dm 2).card + (Dm 3).card = 212 := by
    have h := congrArg Finset.card hD_part
    rw [hD212,
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨hDm_disj (by decide), Finset.disjoint_union_right.mpr ⟨hDm_disj (by decide), hDm_disj (by decide)⟩⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨hDm_disj (by decide), hDm_disj (by decide)⟩),
      Finset.card_union_of_disjoint (hDm_disj (by decide))] at h
    omega
  -- Helper to sum any function `f : ℤ → ℤ` of `triGram G t0 T'` over `T' : Tri G`
  have hsum_triGram : ∀ f : ℤ → ℤ,
      (∑ T' : Tri G, f (triGram G t0 T')) =
        f 4 + 18 * f 0 + ((Dm 0).card : ℤ) * f 1 + ((Dm 1).card : ℤ) * f 0 +
        ((Dm 2).card : ℤ) * f (-1) + ((Dm 3).card : ℤ) * f (-2) := by
    intro f
    let g : Finset V → ℤ := fun T' => f (3 * ((T ∩ T').card : ℤ) - (triCrossEdges G T T' : ℤ) + 1)
    have hcoe : (∑ T' : Tri G, f (triGram G t0 T')) = ∑ T' ∈ trianglesFinset G, g T' := by
      rw [← Finset.sum_coe_sort (trianglesFinset G) g]
      exact Finset.sum_congr rfl fun T' _ => rfl
    rw [hcoe, hpart_eq, Finset.sum_union hd_S0_rest, Finset.sum_union hd_S1_D,
      hD_part,
      Finset.sum_union (Finset.disjoint_union_right.mpr
        ⟨hDm_disj (by decide), Finset.disjoint_union_right.mpr ⟨hDm_disj (by decide), hDm_disj (by decide)⟩⟩),
      Finset.sum_union (Finset.disjoint_union_right.mpr
        ⟨hDm_disj (by decide), hDm_disj (by decide)⟩),
      Finset.sum_union (hDm_disj (by decide))]
    have h0 : ∑ T' ∈ S0, g T' = f 4 := by
      simp only [S0, Finset.sum_singleton, g]
      have hce := tri_self_crossEdges hT_tri
      rw [Finset.inter_self, hT_tri.1, hce]; norm_num
    have h1 : ∑ T' ∈ S1, g T' = 18 * f 0 := by
      have hpt : ∀ T' ∈ S1, g T' = f 0 := fun T' hT' => by
        obtain ⟨hT'm, hc1⟩ := Finset.mem_filter.mp hT'
        have hce := tri_shareOne_crossEdges hG hT_tri (Finset.mem_filter.mp hT'm).2 hc1
        dsimp only [g]; rw [hc1, hce]; norm_num
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, hS1_18]; norm_num
    have hDm_sum : ∀ m : ℕ, ∑ T' ∈ Dm m, g T' = ((Dm m).card : ℤ) * f (1 - (m : ℤ)) := fun m => by
      have hpt : ∀ T' ∈ Dm m, g T' = f (1 - (m : ℤ)) := fun T' hT' => by
        obtain ⟨_, hdisj, hm⟩ := Finset.mem_filter.mp hT'
        have hi0 : (T ∩ T').card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj)
        dsimp only [g]; rw [hi0, hm]; congr 1; omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    rw [h0, h1, hDm_sum 0, hDm_sum 1, hDm_sum 2, hDm_sum 3]
    norm_num; ring
  -- `1`-st moment from `(triGram G).mulVec 1 = 0`
  have hmom1 : (4 : ℤ) + ((Dm 0).card : ℤ) - ((Dm 2).card : ℤ) - 2 * ((Dm 3).card : ℤ) = 0 := by
    have h0 := congrFun (triGram_mulVec_ones hG) t0
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at h0
    have hs := hsum_triGram id
    dsimp only [id] at hs
    rw [h0] at hs
    linarith
  -- `2`-nd moment from `(triGram G * triGram G) t0 t0 = 21 * 4 = 84`
  have hmom2 : (16 : ℤ) + ((Dm 0).card : ℤ) + ((Dm 2).card : ℤ) + 4 * ((Dm 3).card : ℤ) = 84 := by
    have hsq_entry := congrArg (fun X : Matrix (Tri G) (Tri G) ℤ => X t0 t0) (triGram_mul_self hG)
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      (conway99_triGram_entries_and_prism_iff hG).2.2.2.1 t0] at hsq_entry
    have hsym_sq : (∑ T' : Tri G, triGram G t0 T' * triGram G T' t0) =
        ∑ T' : Tri G, (triGram G t0 T') ^ 2 := by
      refine Finset.sum_congr rfl fun T' _ => ?_
      have hsym : triGram G T' t0 = triGram G t0 T' :=
        congrArg (fun X : Matrix (Tri G) (Tri G) ℤ => X t0 T') triGram_symm
      rw [hsym, sq]
    rw [hsym_sq] at hsq_entry
    have hs := hsum_triGram (fun x => x ^ 2)
    rw [hsq_entry] at hs
    linarith
  have hn3_eq : (Dm 3).card = p := triDisjCrossCount_three_eq_prism hG hT
  have hp_ne11 : p ≠ 11 := (conway99_triangle_shell_per_triangle_cut hG hT).2.1
  change S1.card = 18 ∧ D.card = 212 ∧ (Dm 3).card = p ∧ (Dm 0).card = 32 - p ∧
    (Dm 1).card = 144 + 3 * p ∧ (Dm 2).card = 36 - 3 * p ∧ p ≤ 12 ∧ p ≠ 11
  exact ⟨hS1_18, hD212, hn3_eq, by omega, by omega, by omega, by omega, hp_ne11⟩

end DisjointProfile

/-! ### Section 5: Mod-`p` Identities & Exact `𝔽_p` Rank Laws (`p ∤ 21`, `p = 2, 3, 7`) -/

section ModPRankLaws

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Elementary rank reduction inequality: for ANY integer matrix `M` and ANY prime `p`,
`rank_{ZMod p}(M mod p) ≤ rank_ℚ(M)`. -/
private lemma finrank_zmod_le_finrank_rat {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β ℤ) (p : ℕ) [hp : Fact p.Prime] :
    Module.finrank (ZMod p) (LinearMap.range (M.map (Int.cast : ℤ → ZMod p)).mulVecLin) ≤
      Module.finrank ℚ (LinearMap.range (M.map (Int.cast : ℤ → ℚ)).mulVecLin) := by
  classical
  let Mp : Matrix α β (ZMod p) := M.map (Int.cast : ℤ → ZMod p)
  let MQ : Matrix α β ℚ := M.map (Int.cast : ℤ → ℚ)
  let r := Module.finrank (ZMod p) (LinearMap.range Mp.mulVecLin)
  let b := Module.finBasis (ZMod p) (LinearMap.range Mp.mulVecLin)
  have hpre : ∀ i : Fin r, ∃ x : β → ZMod p, Mp.mulVec x = (b i : α → ZMod p) := fun i =>
    (b i).2
  let xZ : Fin r → (β → ℤ) := fun i j => ((Classical.choose (hpre i) j).val : ℤ)
  have hxZ_mod : ∀ i : Fin r, ∀ a : α, (((M.mulVec (xZ i) a : ℤ) : ZMod p)) = (b i : α → ZMod p) a := by
    intro i a
    have h1 : Mp.mulVec (Classical.choose (hpre i)) a = (b i : α → ZMod p) a :=
      congrFun (Classical.choose_spec (hpre i)) a
    rw [← h1]
    simp only [Matrix.mulVec, dotProduct, Mp, Matrix.map_apply, xZ, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  let wQ : Fin r → LinearMap.range MQ.mulVecLin := fun i =>
    ⟨MQ.mulVec (fun j => (xZ i j : ℚ)), ⟨fun j => (xZ i j : ℚ), rfl⟩⟩
  have hwQ_li : LinearIndependent ℚ wQ := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    by_contra hnot0
    push Not at hnot0
    -- Clear denominators using `D = ∏ i, (q i).den > 0`
    let D : ℕ := ∏ i : Fin r, (q i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (q i).den_nz
    have hDq_int : ∀ i : Fin r, ∃ z : ℤ, (D : ℚ) * q i = (z : ℚ) := fun i => by
      have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨(k : ℤ) * (q i).num, ?_⟩
      have hden_ne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
      have hmul_den : ((q i).den : ℚ) * q i = ((q i).num : ℚ) := by
        have hq_eq : q i = ((q i).num : ℚ) / ((q i).den : ℚ) := (Rat.num_div_den (q i)).symm
        calc
          ((q i).den : ℚ) * q i = ((q i).den : ℚ) * (((q i).num : ℚ) / ((q i).den : ℚ)) :=
            congrArg (((q i).den : ℚ) * ·) hq_eq
          _ = ((q i).num : ℚ) := mul_div_cancel₀ _ hden_ne
      calc
        (D : ℚ) * q i = (k : ℚ) * (((q i).den : ℚ) * q i) := by rw [hk]; push_cast; ring
        _ = (((k : ℤ) * (q i).num : ℤ) : ℚ) := by rw [hmul_den]; push_cast; ring
    let c : Fin r → ℤ := fun i => Classical.choose (hDq_int i)
    have hc_spec : ∀ i : Fin r, (D : ℚ) * q i = (c i : ℚ) := fun i => Classical.choose_spec (hDq_int i)
    have hc_ne0 : ∃ i : Fin r, c i ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := hnot0
      refine ⟨i₀, fun hc0 => hi₀ ?_⟩
      have h1 := hc_spec i₀
      rw [hc0, Int.cast_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
    have hc_sum : ∀ a : α, ∑ i : Fin r, c i * M.mulVec (xZ i) a = 0 := by
      intro a
      have hqa : (∑ i : Fin r, q i * MQ.mulVec (fun j => (xZ i j : ℚ)) a) = 0 := by
        have h := congrFun (congrArg Subtype.val hq) a
        simpa [wQ] using h
      have hmul : (D : ℚ) * (∑ i : Fin r, q i * MQ.mulVec (fun j => (xZ i j : ℚ)) a) = 0 := by
        rw [hqa, mul_zero]
      rw [Finset.mul_sum] at hmul
      have hterm : ∀ i : Fin r, (D : ℚ) * (q i * MQ.mulVec (fun j => (xZ i j : ℚ)) a) =
          ((c i * M.mulVec (xZ i) a : ℤ) : ℚ) := fun i => by
        have hMQx : MQ.mulVec (fun j => (xZ i j : ℚ)) a = ((M.mulVec (xZ i) a : ℤ) : ℚ) := by
          simp [MQ, Matrix.mulVec, dotProduct]
        rw [hMQx, ← mul_assoc, hc_spec i]; push_cast; rfl
      simp_rw [hterm] at hmul
      rw [← Int.cast_sum] at hmul
      exact_mod_cast hmul
    -- Divide out `g = Finset.univ.gcd (fun i => (c i).natAbs) > 0`
    let g : ℕ := Finset.univ.gcd fun i : Fin r => (c i).natAbs
    have hg_pos : 0 < g := by
      obtain ⟨i₀, hi₀⟩ := hc_ne0
      have hdvd : g ∣ (c i₀).natAbs := Finset.gcd_dvd (Finset.mem_univ i₀)
      have hpos0 : 0 < (c i₀).natAbs := Int.natAbs_pos.mpr hi₀
      exact Nat.pos_of_dvd_of_pos hdvd hpos0
    have hg_dvd : ∀ i : Fin r, (g : ℤ) ∣ c i := fun i =>
      Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    let c' : Fin r → ℤ := fun i => c i / (g : ℤ)
    have hc'_mul : ∀ i : Fin r, (g : ℤ) * c' i = c i := fun i =>
      Int.mul_ediv_cancel' (hg_dvd i)
    have hc'_sum : ∀ a : α, ∑ i : Fin r, c' i * M.mulVec (xZ i) a = 0 := by
      intro a
      have h1 : (g : ℤ) * ∑ i : Fin r, c' i * M.mulVec (xZ i) a = 0 := by
        rw [Finset.mul_sum]
        have hpt : ∀ i : Fin r, (g : ℤ) * (c' i * M.mulVec (xZ i) a) = c i * M.mulVec (xZ i) a :=
          fun i => by rw [← mul_assoc, hc'_mul i]
        simp_rw [hpt]; exact hc_sum a
      exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hg_pos.ne')
    have hnot_all_p : ∃ i : Fin r, ((c' i : ℤ) : ZMod p) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hpdvd : ∀ i : Fin r, (p : ℤ) ∣ c' i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd (c' i) p).mp (hall i)
      have hpg_dvd : ∀ i : Fin r, p * g ∣ (c i).natAbs := fun i => by
        obtain ⟨k, hk⟩ := hpdvd i
        have hci : c i = ((p * g : ℕ) : ℤ) * k := by
          rw [← hc'_mul i, hk]; push_cast; ring
        exact Int.natCast_dvd.mp ⟨k, hci⟩
      have hpg_g : p * g ∣ g := Finset.dvd_gcd fun i _ => hpg_dvd i
      have hle : p * g ≤ g := Nat.le_of_dvd hg_pos hpg_g
      have hp2 : 2 ≤ p := hp.out.two_le
      nlinarith
    have hlin_p : ∑ i : Fin r, ((c' i : ℤ) : ZMod p) • b i = 0 := by
      apply Subtype.ext; funext a
      have ha0 := congrArg (Int.cast : ℤ → ZMod p) (hc'_sum a)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, hxZ_mod] at ha0
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ha0
    have hall0 := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => (c' i : ZMod p)) hlin_p
    obtain ⟨i₀, hi₀⟩ := hnot_all_p
    exact hi₀ (hall0 i₀)
  calc
    r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
    _ ≤ Module.finrank ℚ (LinearMap.range MQ.mulVecLin) := hwQ_li.fintype_card_le_finrank

/-- For any integer matrix `M` satisfying `M * M = N • M` with `M.trace = N * r` and any prime `p`
with `¬ (p : ℤ) ∣ N`, the `ZMod p`-rank of `M mod p` equals `r` (via `Graphs.Common.TraceRank`). -/
private lemma finrank_zmod_of_sq_eq_smul {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) (N : ℤ) (r : ℕ) (p : ℕ) [Fact p.Prime] (hN : ¬ ((p : ℤ) ∣ N))
    (hsq : M * M = N • M) (htr : M.trace = N * (r : ℤ)) :
    Module.finrank (ZMod p) (LinearMap.range (M.map (Int.cast : ℤ → ZMod p)).mulVecLin) = r := by
  let R := Localization.Away N
  let invN : R := IsLocalization.mk' R (1 : ℤ) ⟨N, Submonoid.mem_powers N⟩
  have hmulN : algebraMap ℤ R N * invN = 1 := by
    have h := IsLocalization.mk'_spec' R (1 : ℤ) ⟨N, Submonoid.mem_powers N⟩
    simpa [invN] using h
  let MR : Matrix α α R := M.map (algebraMap ℤ R)
  let E : Matrix α α R := invN • MR
  have hMR_sq : MR * MR = (algebraMap ℤ R N) • MR := by
    have h := congrArg (Matrix.map · (algebraMap ℤ R)) hsq
    rw [Matrix.map_mul, matrix_map_smul_int] at h
    exact h
  have hE_idem : E * E = E := by
    have h1 : invN * invN * algebraMap ℤ R N = invN := by
      calc invN * invN * algebraMap ℤ R N = invN * (algebraMap ℤ R N * invN) := by ring
        _ = invN * 1 := by rw [hmulN]
        _ = invN := mul_one invN
    calc
      E * E = (invN • MR) * (invN • MR) := rfl
      _ = (invN * invN) • (MR * MR) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      _ = (invN * invN * algebraMap ℤ R N) • MR := by rw [hMR_sq, smul_smul]
      _ = E := by rw [h1]
  have hE_comm : Graphs.Common.permMatrix R (1 : Equiv.Perm α) * E =
      E * Graphs.Common.permMatrix R (1 : Equiv.Perm α) := by
    rw [Graphs.Common.permMatrix_one, Matrix.one_mul, Matrix.mul_one]
  have hTR := Graphs.Common.trace_perm_mul_idempotent_eq_finrank (V := α) (p := p) (N := N) hN
    (1 : Equiv.Perm α) (one_pow p) E hE_idem hE_comm
  have hN0 : N ≠ 0 := Graphs.Common.ne_zero_of_not_dvd p N hN
  have hNq : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN0
  have hNp : (N : ZMod p) ≠ 0 := fun h0 => hN ((ZMod.intCast_zmod_eq_zero_iff_dvd N p).mp h0)
  have hinvQ : Graphs.Common.awayToRat N hN0 invN = (N : ℚ)⁻¹ := by
    have h := congrArg (Graphs.Common.awayToRat N hN0) hmulN
    rw [map_mul, map_one, Graphs.Common.awayToRat_algebraMap] at h
    exact eq_inv_of_mul_eq_one_right h
  have hinvP : Graphs.Common.awayToZMod p N hN invN = (N : ZMod p)⁻¹ := by
    have h := congrArg (Graphs.Common.awayToZMod p N hN) hmulN
    rw [map_mul, map_one, Graphs.Common.awayToZMod_algebraMap] at h
    exact eq_inv_of_mul_eq_one_right h
  have hLHS : Matrix.trace (Graphs.Common.permMatrix ℚ (1 : Equiv.Perm α) *
      E.map (Graphs.Common.awayToRat N hN0)) = (r : ℚ) := by
    rw [Graphs.Common.permMatrix_one, Matrix.one_mul]
    have hmapE : E.map (Graphs.Common.awayToRat N hN0) = ((N : ℚ)⁻¹) • M.map (Int.cast : ℤ → ℚ) := by
      ext i j
      simp [E, MR, hinvQ]
    rw [hmapE, Matrix.trace_smul, smul_eq_mul]
    have htrQ : (M.map (Int.cast : ℤ → ℚ)).trace = (N : ℚ) * (r : ℚ) := by
      have h : (M.map (Int.cast : ℤ → ℚ)).trace = (M.trace : ℚ) := by
        simp [Matrix.trace, Matrix.diag]
      rw [h, htr]; push_cast; rfl
    rw [htrQ]; field_simp [hNq]
  -- Identify the `Fix 1` submatrix finrank with the full `M.map Int.cast` finrank
  let Ep : Matrix α α (ZMod p) := E.map (Graphs.Common.awayToZMod p N hN)
  have hEp_eq : Ep = ((N : ZMod p)⁻¹) • M.map (Int.cast : ℤ → ZMod p) := by
    ext i j; simp [Ep, E, MR, hinvP]
  let eFix : { v : α // (1 : Equiv.Perm α) v = v } ≃ α := Equiv.subtypeUnivEquiv fun _ => rfl
  let φ : ({ v : α // (1 : Equiv.Perm α) v = v } → ZMod p) ≃ₗ[ZMod p] (α → ZMod p) :=
    LinearEquiv.funCongrLeft (ZMod p) (ZMod p) eFix.symm
  let subEp : Matrix { v : α // (1 : Equiv.Perm α) v = v }
      { v : α // (1 : Equiv.Perm α) v = v } (ZMod p) := Ep.submatrix Subtype.val Subtype.val
  have hsub_eq : subEp.mulVecLin =
      φ.symm.toLinearMap.comp (Ep.mulVecLin.comp φ.toLinearMap) := by
    apply LinearMap.ext; intro v; ext ⟨a, ha⟩
    simp only [subEp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Matrix.submatrix_apply, φ, LinearEquiv.funCongrLeft_symm,
      LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Equiv.symm_symm, eFix]
    exact Fintype.sum_equiv eFix (fun x => Ep a x.1 * v x)
      (fun x => Ep a x * v (eFix.symm x)) fun x => by rw [eFix.symm_apply_apply]; rfl
  have hfr_sub : Module.finrank (ZMod p) (LinearMap.range subEp.mulVecLin) =
      Module.finrank (ZMod p) (LinearMap.range Ep.mulVecLin) := by
    rw [hsub_eq, LinearMap.range_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr φ.surjective, Submodule.map_top,
      ← (Submodule.equivMapOfInjective φ.symm.toLinearMap φ.symm.injective _).finrank_eq]
  have hrange_Ep : LinearMap.range Ep.mulVecLin =
      LinearMap.range (M.map (Int.cast : ℤ → ZMod p)).mulVecLin := by
    rw [hEp_eq]
    ext w
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨(N : ZMod p)⁻¹ • v, by rw [Matrix.smul_mulVec, Matrix.mulVec_smul]⟩
    · rintro ⟨v, rfl⟩
      exact ⟨(N : ZMod p) • v, by rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
        inv_mul_cancel₀ hNp, one_smul]⟩
  rw [hLHS] at hTR
  have hr_eq : r = Module.finrank (ZMod p) (LinearMap.range subEp.mulVecLin) := by
    exact_mod_cast hTR
  rw [← hrange_Ep, ← hfr_sub, ← hr_eq]

private lemma finrank_zmod_mul_le_left {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {p : ℕ} [Fact p.Prime] (A : Matrix α β (ZMod p)) (B : Matrix β γ (ZMod p)) :
    Module.finrank (ZMod p) (LinearMap.range (A * B).mulVecLin) ≤
      Module.finrank (ZMod p) (LinearMap.range A.mulVecLin) := by
  refine Submodule.finrank_mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨B.mulVec v, by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩

private lemma finrank_zmod_mul_le_right {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {p : ℕ} [Fact p.Prime] (A : Matrix α β (ZMod p)) (B : Matrix β γ (ZMod p)) :
    Module.finrank (ZMod p) (LinearMap.range (A * B).mulVecLin) ≤
      Module.finrank (ZMod p) (LinearMap.range B.mulVecLin) := by
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

private lemma prime_seven_p2 : Nat.Prime 7 := by decide
private lemma not_dvd_two_21 : ¬ ((2 : ℤ) ∣ 21) := by decide
private lemma zmod7_four_ne_zero : ((4 : ℤ) : ZMod 7) ≠ 0 := by decide
private lemma zmod7_ar :
    (-(1 : ZMod 7) - 3 - 3 = 0) ∧ ((28 : ZMod 7) = -(5 * 3) + 1) ∧ ((-8 : ZMod 7) = 5 + 1) := by
  decide

/-- **Theorem 5 (`conway99_lambda44_mod_p_identities_and_ranks` — Mod-`p` Identities & `𝔽_p` Rank Laws):**
For **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)`:
1. **All primes `p ∤ 21` (in particular `p = 2`):**
   `rank_{𝔽_p}(G_T) = 44` and `rank_{𝔽_p}(G_v) = 44`;
2. **Mod `2` (`ZMod 2`):** `G_T₂ := (triGram G).map Int.cast` is symmetric, alternating
   (`∀ T, G_T₂ T T = 0`), idempotent (`G_T₂ * G_T₂ = G_T₂`) of exact rank `44`, and `G_v₂` is
   idempotent of exact rank `44`;
3. **Mod `3` (`ZMod 3`):** `G_v₃ = allOnesMatrix V (ZMod 3)` (exact rank `1`), `G_T₃ * G_T₃ = 0`,
   `M₃ᵀ * G_T₃ * M₃ = allOnesMatrix V (ZMod 3)`, and `1 ≤ rank_{𝔽₃}(G_T₃) ≤ 44`;
4. **Mod `7` (`ZMod 7`):** `B₇ := G.adjMatrix (ZMod 7) - (3 : ZMod 7) • 1` satisfies
   `B₇ * B₇ = (2 : ZMod 7) • allOnesMatrix V (ZMod 7)`, `G_v₇ = (5 : ZMod 7) • B₇ + allOnesMatrix V (ZMod 7)`,
   `G_v₇ * G_v₇ = 0`, `G_T₇ * G_T₇ = 0`, **`rank_{𝔽₇}(G_T₇) = rank_{𝔽₇}(G_v₇)`**,
   **`rank_{𝔽₇}(B₇) = 1 + rank_{𝔽₇}(G_T₇)`**, and `1 ≤ rank_{𝔽₇}(G_T₇) ≤ 44`. -/
theorem conway99_lambda44_mod_p_identities_and_ranks (hG : IsConway99 G) :
    let G_T2 := (triGram G).map (Int.cast : ℤ → ZMod 2)
    let G_v2 := (vertexGram G).map (Int.cast : ℤ → ZMod 2)
    let G_T3 := (triGram G).map (Int.cast : ℤ → ZMod 3)
    let G_v3 := (vertexGram G).map (Int.cast : ℤ → ZMod 3)
    let M3 := (triIncMat G).map (Int.cast : ℤ → ZMod 3)
    let G_T7 := (triGram G).map (Int.cast : ℤ → ZMod 7)
    let G_v7 := (vertexGram G).map (Int.cast : ℤ → ZMod 7)
    let B7 : Matrix V V (ZMod 7) := G.adjMatrix (ZMod 7) - (3 : ZMod 7) • (1 : Matrix V V (ZMod 7))
    (∀ (p : ℕ) [Fact p.Prime], ¬ ((p : ℤ) ∣ 21) →
      Module.finrank (ZMod p) (LinearMap.range ((triGram G).map (Int.cast : ℤ → ZMod p)).mulVecLin) = 44 ∧
      Module.finrank (ZMod p) (LinearMap.range ((vertexGram G).map (Int.cast : ℤ → ZMod p)).mulVecLin) = 44) ∧
    (G_T2ᵀ = G_T2 ∧ (∀ T : Tri G, G_T2 T T = 0) ∧ G_T2 * G_T2 = G_T2 ∧
      Module.finrank (ZMod 2) (LinearMap.range G_T2.mulVecLin) = 44 ∧
      G_v2 * G_v2 = G_v2 ∧ Module.finrank (ZMod 2) (LinearMap.range G_v2.mulVecLin) = 44) ∧
    (G_v3 = allOnesMatrix V (ZMod 3) ∧
      Module.finrank (ZMod 3) (LinearMap.range G_v3.mulVecLin) = 1 ∧
      G_T3 * G_T3 = 0 ∧ M3ᵀ * G_T3 * M3 = allOnesMatrix V (ZMod 3) ∧
      1 ≤ Module.finrank (ZMod 3) (LinearMap.range G_T3.mulVecLin) ∧
      Module.finrank (ZMod 3) (LinearMap.range G_T3.mulVecLin) ≤ 44) ∧
    (B7 * B7 = (2 : ZMod 7) • allOnesMatrix V (ZMod 7) ∧
      G_v7 = (5 : ZMod 7) • B7 + allOnesMatrix V (ZMod 7) ∧
      G_v7 * G_v7 = 0 ∧ G_T7 * G_T7 = 0 ∧
      Module.finrank (ZMod 7) (LinearMap.range G_T7.mulVecLin) =
        Module.finrank (ZMod 7) (LinearMap.range G_v7.mulVecLin) ∧
      Module.finrank (ZMod 7) (LinearMap.range B7.mulVecLin) =
        1 + Module.finrank (ZMod 7) (LinearMap.range G_T7.mulVecLin) ∧
      1 ≤ Module.finrank (ZMod 7) (LinearMap.range G_T7.mulVecLin) ∧
      Module.finrank (ZMod 7) (LinearMap.range G_T7.mulVecLin) ≤ 44) := by
  intro G_T2 G_v2 G_T3 G_v3 M3 G_T7 G_v7 B7
  have hGv_sq := vertexGram_mul_self hG
  have hGv_tr := trace_vertexGram hG
  have hGT_sq := triGram_mul_self hG
  have hGT_tr := trace_triGram hG
  have hV_nonempty : Nonempty V := Fintype.card_pos_iff.mp (by rw [hG.card_eq]; omega : 0 < Fintype.card V)
  obtain ⟨v₀⟩ := hV_nonempty
  -- 1. All primes `p ∤ 21`
  have hall_p : ∀ (p : ℕ) [Fact p.Prime], ¬ ((p : ℤ) ∣ 21) →
      Module.finrank (ZMod p) (LinearMap.range ((triGram G).map (Int.cast : ℤ → ZMod p)).mulVecLin) = 44 ∧
      Module.finrank (ZMod p) (LinearMap.range ((vertexGram G).map (Int.cast : ℤ → ZMod p)).mulVecLin) = 44 := by
    intro p hp h21
    have h63 : ¬ ((p : ℤ) ∣ 63) := fun h => by
      have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
      have h3_21 : (63 : ℤ) = 3 * 21 := by norm_num
      rw [h3_21] at h
      rcases hp_prime.dvd_or_dvd h with h3 | h21'
      · exact h21 (h3.trans ⟨7, by norm_num⟩)
      · exact h21 h21'
    exact ⟨finrank_zmod_of_sq_eq_smul (triGram G) 21 44 p h21 hGT_sq (by rw [hGT_tr]; norm_num),
      finrank_zmod_of_sq_eq_smul (vertexGram G) 63 44 p h63 hGv_sq (by rw [hGv_tr]; norm_num)⟩
  -- 2. Mod 2
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 7) := ⟨prime_seven_p2⟩
  have h2_ranks := hall_p 2 not_dvd_two_21
  have hGT2_sym : G_T2ᵀ = G_T2 := by
    ext T₁ T₂; simp only [G_T2, Matrix.transpose_apply, Matrix.map_apply]
    exact congrArg (Int.cast : ℤ → ZMod 2) (congrArg (fun X : Matrix (Tri G) (Tri G) ℤ => X T₁ T₂) triGram_symm)
  have hGT2_diag : ∀ T : Tri G, G_T2 T T = 0 := fun T => by
    simp only [G_T2, Matrix.map_apply, (conway99_triGram_entries_and_prism_iff hG).2.2.2.1 T]
    rfl
  have hGT2_sq : G_T2 * G_T2 = G_T2 := by
    have h := congrArg (Matrix.map · (Int.castRingHom (ZMod 2))) hGT_sq
    rw [Matrix.map_mul, matrix_map_smul_int] at h
    rw [show (Int.castRingHom (ZMod 2)) 21 = 1 from rfl, one_smul] at h
    exact h
  have hGv2_sq : G_v2 * G_v2 = G_v2 := by
    have h := congrArg (Matrix.map · (Int.castRingHom (ZMod 2))) hGv_sq
    rw [Matrix.map_mul, matrix_map_smul_int] at h
    rw [show (Int.castRingHom (ZMod 2)) 63 = 1 from rfl, one_smul] at h
    exact h
  -- 3. Mod 3
  have hGv3_eq : G_v3 = allOnesMatrix V (ZMod 3) := by
    ext u v
    simp only [G_v3, vertexGram, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, allOnesMatrix_apply, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_one]
    have h27 : ((27 : ℤ) : ZMod 3) = 0 := rfl
    have h9 : ((9 : ℤ) : ZMod 3) = 0 := rfl
    rw [h27, h9]; ring
  have hJ3_rank : Module.finrank (ZMod 3) (LinearMap.range G_v3.mulVecLin) = 1 := by
    rw [hGv3_eq]
    let ones : V → ZMod 3 := fun _ => 1
    have hrange : LinearMap.range (allOnesMatrix V (ZMod 3)).mulVecLin = Submodule.span (ZMod 3) {ones} := by
      ext w; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨∑ v : V, x v, by funext u; simp [Matrix.mulVec, dotProduct, ones]⟩
      · rintro ⟨c, rfl⟩
        refine ⟨Pi.single v₀ c, ?_⟩
        funext u
        simp [Matrix.mulVec, dotProduct, ones, Pi.single_apply]
    rw [hrange]
    exact finrank_span_singleton (fun h => by
      have := congrFun h v₀; exact one_ne_zero this)
  have hGT3_sq : G_T3 * G_T3 = 0 := by
    have h := congrArg (Matrix.map · (Int.castRingHom (ZMod 3))) hGT_sq
    rw [Matrix.map_mul, matrix_map_smul_int] at h
    rw [show (Int.castRingHom (ZMod 3)) 21 = 0 from rfl, zero_smul] at h
    exact h
  have hM3_eq : M3ᵀ * G_T3 * M3 = allOnesMatrix V (ZMod 3) := by
    have h := congrArg (Matrix.map · (Int.castRingHom (ZMod 3))) (triIncMat_transpose_mul_triGram_mul hG)
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at h
    rw [← hGv3_eq]; exact h
  have hGT3_ge1 : 1 ≤ Module.finrank (ZMod 3) (LinearMap.range G_T3.mulVecLin) := by
    calc
      1 = Module.finrank (ZMod 3) (LinearMap.range G_v3.mulVecLin) := hJ3_rank.symm
      _ = Module.finrank (ZMod 3) (LinearMap.range (M3ᵀ * G_T3 * M3).mulVecLin) := by rw [hM3_eq, hGv3_eq]
      _ ≤ Module.finrank (ZMod 3) (LinearMap.range (M3ᵀ * G_T3).mulVecLin) := finrank_zmod_mul_le_left _ _
      _ ≤ Module.finrank (ZMod 3) (LinearMap.range G_T3.mulVecLin) := finrank_zmod_mul_le_right _ _
  have hGT3_le44 : Module.finrank (ZMod 3) (LinearMap.range G_T3.mulVecLin) ≤ 44 := by
    rw [← (conway99_triGram_incidence_frame_and_duality hG).2.2.2.2.2.2.2.2.2.2.1]
    exact finrank_zmod_le_finrank_rat (triGram G) 3
  -- 4. Mod 7
  have hA7_sq : G.adjMatrix (ZMod 7) * G.adjMatrix (ZMod 7) =
      (5 : ZMod 7) • (1 : Matrix V V (ZMod 7)) - G.adjMatrix (ZMod 7) +
      (2 : ZMod 7) • allOnesMatrix V (ZMod 7) := by
    have h := congrArg (Matrix.map · (Int.castRingHom (ZMod 7))) (adjMatrix_sq_int hG)
    have hAmap : (G.adjMatrix ℤ).map (Int.castRingHom (ZMod 7)) = G.adjMatrix (ZMod 7) := by
      ext u v; simp [SimpleGraph.adjMatrix_apply]
    rw [Matrix.map_mul, hAmap] at h
    rw [h]
    ext u v
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, allOnesMatrix_apply, map_add, map_sub, map_mul, map_one]
    have h1uv : (Int.castRingHom (ZMod 7)) ((1 : Matrix V V ℤ) u v) =
        (1 : Matrix V V (ZMod 7)) u v := by
      by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
    have hauv : (Int.castRingHom (ZMod 7)) (G.adjMatrix ℤ u v) = G.adjMatrix (ZMod 7) u v := by
      by_cases ha : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, ha]
    rw [h1uv, hauv, show (Int.castRingHom (ZMod 7)) 12 = (5 : ZMod 7) from rfl,
      show (Int.castRingHom (ZMod 7)) 2 = (2 : ZMod 7) from rfl]
  have hB7_sq : B7 * B7 = (2 : ZMod 7) • allOnesMatrix V (ZMod 7) := by
    dsimp only [B7]
    rw [sub_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hA7_sq]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      allOnesMatrix_apply, Matrix.one_apply]
    have h1 : (5 : ZMod 7) + (3 : ZMod 7) * 3 = 0 := rfl
    have h2 : -(1 : ZMod 7) - 3 - 3 = 0 := zmod7_ar.1
    linear_combination (if u = v then (1 : ZMod 7) else 0) * h1 + G.adjMatrix (ZMod 7) u v * h2
  have hGv7_eq : G_v7 = (5 : ZMod 7) • B7 + allOnesMatrix V (ZMod 7) := by
    ext u v
    simp only [G_v7, vertexGram, B7, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, SimpleGraph.adjMatrix_apply,
      allOnesMatrix_apply]
    by_cases huv : u = v
    · subst huv; simp; exact zmod7_ar.2.1
    · by_cases ha : G.Adj u v
      · simp [huv, ha]; exact zmod7_ar.2.2
      · simp [huv, ha]
  have hGv7_sq : G_v7 * G_v7 = 0 := by
    have h := congrArg (Matrix.map · (Int.castRingHom (ZMod 7))) hGv_sq
    rw [Matrix.map_mul, matrix_map_smul_int,
      show (Int.castRingHom (ZMod 7)) 63 = 0 from rfl, zero_smul] at h
    exact h
  have hGT7_sq : G_T7 * G_T7 = 0 := by
    have h := congrArg (Matrix.map · (Int.castRingHom (ZMod 7))) hGT_sq
    rw [Matrix.map_mul, matrix_map_smul_int,
      show (Int.castRingHom (ZMod 7)) 21 = 0 from rfl, zero_smul] at h
    exact h
  let M7 := (triIncMat G).map (Int.cast : ℤ → ZMod 7)
  have hM7_Gv : M7ᵀ * G_T7 * M7 = G_v7 := by
    have h := congrArg (Matrix.map · (Int.castRingHom (ZMod 7))) (triIncMat_transpose_mul_triGram_mul hG)
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at h
    exact h
  have hM7_GT : (2 : ZMod 7) • G_T7 = M7 * G_v7 * M7ᵀ := by
    have h := congrArg (Matrix.map · (Int.castRingHom (ZMod 7))) (nine_smul_triGram_eq (G := G))
    rw [matrix_map_smul_int, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
      show (Int.castRingHom (ZMod 7)) 9 = 2 from rfl] at h
    exact h
  have hGT7_eq_Gv7 : Module.finrank (ZMod 7) (LinearMap.range G_T7.mulVecLin) =
      Module.finrank (ZMod 7) (LinearMap.range G_v7.mulVecLin) := by
    apply le_antisymm
    · have h4 : G_T7 = (4 : ZMod 7) • (M7 * G_v7 * M7ᵀ) := by
        rw [← hM7_GT, smul_smul, show (4 : ZMod 7) * 2 = 1 from rfl, one_smul]
      rw [h4]
      have hsc : LinearMap.range (((4 : ZMod 7) • (M7 * G_v7 * M7ᵀ)).mulVecLin) =
          LinearMap.range (M7 * G_v7 * M7ᵀ).mulVecLin := by
        ext w; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
        constructor
        · rintro ⟨x, rfl⟩; exact ⟨(4 : ZMod 7) • x, by rw [Matrix.smul_mulVec, Matrix.mulVec_smul]⟩
        · rintro ⟨x, rfl⟩
          exact ⟨(2 : ZMod 7) • x, by rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
            show (4 : ZMod 7) * 2 = 1 from rfl, one_smul]⟩
      rw [hsc]
      exact (finrank_zmod_mul_le_left _ _).trans (finrank_zmod_mul_le_right _ _)
    · rw [← hM7_Gv]
      exact (finrank_zmod_mul_le_left _ _).trans (finrank_zmod_mul_le_right _ _)
  -- Prove `range B7 = (ZMod 7 · 1) ⊕ range G_v7` so `rank B7 = 1 + rank G_v7`
  have hB7_rank : Module.finrank (ZMod 7) (LinearMap.range B7.mulVecLin) =
      1 + Module.finrank (ZMod 7) (LinearMap.range G_T7.mulVecLin) := by
    rw [hGT7_eq_Gv7]
    let ones7 : V → ZMod 7 := fun _ => 1
    let L1 : Submodule (ZMod 7) (V → ZMod 7) := Submodule.span (ZMod 7) {ones7}
    have hcard7 : (Fintype.card V : ZMod 7) = 1 := by rw [hG.card_eq]; rfl
    have hB7_ones : B7.mulVec ones7 = (4 : ZMod 7) • ones7 := by
      ext u
      have hAJ7 : (G.adjMatrix (ZMod 7)).mulVec ones7 = 0 := by
        ext v
        have h := congrArg (fun X : Matrix V V ℤ => (X v v : ZMod 7)) (adjMatrix_mul_allOnes_int hG)
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, allOnesMatrix_apply,
          mul_one, Int.cast_sum] at h
        rw [show ((14 : ℤ) : ZMod 7) = 0 from rfl] at h
        simp only [Matrix.mulVec, dotProduct, ones7, mul_one, Pi.zero_apply]
        rw [← h]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases ha : G.Adj v w <;> simp [SimpleGraph.adjMatrix_apply, ha]
      simp only [B7, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAJ7,
        Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, ones7]
      rfl
    have hGv7_ones : G_v7.mulVec ones7 = 0 := by
      have h := congrArg (fun f : V → ℤ => fun u => (f u : ZMod 7)) (vertexGram_mulVec_ones hG)
      ext u
      simpa [G_v7, Matrix.mulVec, dotProduct, ones7] using congrFun h u
    have hGv7_sum0 : ∀ x : V → ZMod 7, ∑ u : V, G_v7.mulVec x u = 0 := by
      intro x
      have hsym : G_v7ᵀ = G_v7 := by
        ext u v; simp only [G_v7, Matrix.transpose_apply, Matrix.map_apply]
        exact congrArg (Int.cast : ℤ → ZMod 7) (congrArg (fun X : Matrix V V ℤ => X u v) vertexGram_symm)
      calc
        ∑ u : V, G_v7.mulVec x u = ones7 ⬝ᵥ G_v7.mulVec x := by simp [dotProduct, ones7]
        _ = (G_v7ᵀ.mulVec ones7) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = 0 := by rw [hsym, hGv7_ones, zero_dotProduct]
    have hdisj : Disjoint L1 (LinearMap.range G_v7.mulVecLin) := by
      rw [Submodule.disjoint_def]
      intro w hw1 hw2
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw1
      obtain ⟨x, hx⟩ := hw2
      have hsum : ∑ u : V, (c • ones7) u = 0 := by
        rw [← hx]; exact hGv7_sum0 x
      have hc0 : c = 0 := by
        simp only [Pi.smul_apply, smul_eq_mul, ones7, mul_one, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, hcard7, one_mul] at hsum
        exact hsum
      simp [hc0]
    have hsup : LinearMap.range B7.mulVecLin = L1 ⊔ LinearMap.range G_v7.mulVecLin := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        let s : ZMod 7 := ∑ u : V, x u
        let y : V → ZMod 7 := x - s • ones7
        have hsy : ∑ u : V, y u = 0 := by
          simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ones7, mul_one,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard7,
            one_mul, s, sub_self]
        have hJy : (allOnesMatrix V (ZMod 7)).mulVec y = 0 := by
          ext u; simpa [Matrix.mulVec, dotProduct] using hsy
        have hGvy : G_v7.mulVec y = (5 : ZMod 7) • B7.mulVec y := by
          rw [hGv7_eq, Matrix.add_mulVec, Matrix.smul_mulVec, hJy, add_zero]
        have hB7x : B7.mulVec x = (4 * s) • ones7 + G_v7.mulVec ((3 : ZMod 7) • y) := by
          have hx_eq : x = s • ones7 + y := by dsimp only [y]; abel
          rw [hx_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hB7_ones, smul_smul,
            Matrix.mulVec_smul, hGvy, smul_smul, show (3 : ZMod 7) * 5 = 1 from rfl,
            one_smul, mul_comm]
        change B7.mulVec x ∈ L1 ⊔ LinearMap.range G_v7.mulVecLin
        rw [hB7x]
        exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
          ⟨(3 : ZMod 7) • y, rfl⟩
      · refine sup_le ?_ ?_
        · rw [Submodule.span_singleton_le_iff_mem]
          refine ⟨(2 : ZMod 7) • ones7, ?_⟩
          change B7.mulVec ((2 : ZMod 7) • ones7) = ones7
          rw [Matrix.mulVec_smul, hB7_ones, smul_smul, show (2 : ZMod 7) * 4 = 1 from rfl, one_smul]
        · rintro _ ⟨x, rfl⟩
          let s : ZMod 7 := ∑ u : V, x u
          refine ⟨(5 : ZMod 7) • x + (2 * s) • ones7, ?_⟩
          change B7.mulVec ((5 : ZMod 7) • x + (2 * s) • ones7) = G_v7.mulVec x
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hB7_ones, smul_smul,
            hGv7_eq, Matrix.add_mulVec, Matrix.smul_mulVec]
          ext u
          have hJx : (allOnesMatrix V (ZMod 7)).mulVec x u = s := by
            simp [Matrix.mulVec, dotProduct, s]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ones7, mul_one, hJx]
          have h24 : (2 * s) * (4 : ZMod 7) = s := by
            have : (2 : ZMod 7) * 4 = 1 := rfl
            linear_combination s * this
          rw [h24]
    have hL1_dim : Module.finrank (ZMod 7) L1 = 1 :=
      finrank_span_singleton (fun h => one_ne_zero (congrFun h v₀))
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq L1 (LinearMap.range G_v7.mulVecLin)
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hL1_dim] at hadd
    rw [hsup, hadd]
  have hGT7_ge1 : 1 ≤ Module.finrank (ZMod 7) (LinearMap.range G_T7.mulVecLin) := by
    have hne : LinearMap.range G_T7.mulVecLin ≠ ⊥ := by
      intro hbot
      have ht_ne : Nonempty (Tri G) := Fintype.card_pos_iff.mp (by rw [card_tri_eq_231 hG]; omega)
      obtain ⟨T₀⟩ := ht_ne
      have hmem : G_T7.mulVec (Pi.single T₀ 1) ∈ (⊥ : Submodule (ZMod 7) (Tri G → ZMod 7)) :=
        hbot ▸ ⟨Pi.single T₀ 1, rfl⟩
      have h0 : G_T7.mulVec (Pi.single T₀ 1) = 0 := by rwa [Submodule.mem_bot] at hmem
      have hdiag := congrFun h0 T₀
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply, G_T7, Matrix.map_apply,
        (conway99_triGram_entries_and_prism_iff hG).2.2.2.1 T₀] at hdiag
      exact zmod7_four_ne_zero hdiag
    exact Nat.pos_of_ne_zero fun h0 => hne (Submodule.finrank_eq_zero.mp h0)
  have hGT7_le44 : Module.finrank (ZMod 7) (LinearMap.range G_T7.mulVecLin) ≤ 44 := by
    rw [← (conway99_triGram_incidence_frame_and_duality hG).2.2.2.2.2.2.2.2.2.2.1]
    exact finrank_zmod_le_finrank_rat (triGram G) 7
  exact ⟨hall_p,
    ⟨hGT2_sym, hGT2_diag, hGT2_sq, h2_ranks.1, hGv2_sq, h2_ranks.2⟩,
    ⟨hGv3_eq, hJ3_rank, hGT3_sq, hM3_eq, hGT3_ge1, hGT3_le44⟩,
    ⟨hB7_sq, hGv7_eq, hGv7_sq, hGT7_sq, hGT7_eq_Gv7, hB7_rank, hGT7_ge1, hGT7_le44⟩⟩

end ModPRankLaws

end Graphs.Conway99
