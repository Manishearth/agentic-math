import Graphs.Conway99.K13MPlusKernel
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 `p = 2` Unified `50 × 50` Zero-`√2` `V_+`/`V_-` PSD, `z_{v₀}, w_{v₀}` Kernels, & Wave-34 Twin-Pair Double-Counting

Formalizes two pure-`ℤ`/`ℚ` foundational theorems (**zero floating point, zero `√2`, zero `ℝ`,
zero `native_decide`, zero extra axioms**):

1. **Unified `50 × 50` Zero-`√2` `p = 2` (`InvolutionFrame`) `V_+` and `V_-` Quotient PSD &
   Global Kernel-Lifts** (matching Wave 31 `0x0b` `REC_SPECTRAL` `spec_id ∈ {0, 1, 2, 3}`):
   In the unified `50`-coordinate quotient basis `Fin 50` (`0 = v₀` mult `1`, `1..=7 = G₁` pairs
   mult `2`, `8..=49 = G₂` orbits mult `2`, Gram `G = diag(1, 2, …, 2)`, weight `d = (1, 2, …, 2)`):
   - **`p2_vplus_mminus_psd_and_kernel_lift`**: `27 G - 9 A_+ + d dᵀ ⪰ 0` and
     `297 G - 99 A_+ + 11 d dᵀ ⪰ 0` (`spec_id = 0`: `99(3I - A_+) + 11 J`), with vanishing iff
     all `50` row equations hold globally;
   - **`p2_vplus_mplus_psd_and_kernel_lift`**: `44 G + 11 A_+ - 2 d dᵀ ⪰ 0` and
     `396 G + 99 A_+ - 18 d dᵀ ⪰ 0` (`spec_id = 1`: `99(4I + A_+) - 18 J`), with vanishing iff
     all `50` row equations hold globally;
   - **`p2_vminus_psd_and_kernel_lift`**: exact `3 G₀ - A_- ⪰ 0`, `4 G₀ + A_- ⪰ 0` with global
     kernel-lifts, and Wave 31 `0x0b` `spec_id = 2, 3` conservative forms `3 G - A_- ⪰ 0` and
     `4 G + A_- ⪰ 0` (non-negative `+3 y₀²` / `+4 y₀²` diagonal padding at coordinate `0`);
   - **`p2_vplus_v0_kernels_global`**, **`p2_vplus_ker8_exact_and_finrank`**, and
     **`p2_vplus_g1_7_pos_def`**: proves `z_{v₀} = (4, 1⁷, 0⁴²)` and `w_{v₀} = (-3, 1⁷, 0⁴²)`
     annihilate `M₋` and `M₊` globally on all `50` coordinates, proves
     `Module.finrank ℚ (LinearMap.ker p2MMinus8Mat.mulVecLin) = 1` and
     `Module.finrank ℚ (LinearMap.ker p2MPlus8Mat.mulVecLin) = 1` on `{v₀} ∪ G₁`, and proves that
     omitting `v₀` leaves the `7 × 7` `G₁`-only blocks strictly positive definite with exact
     Rayleigh lower bounds `198 · (2 ∑ y_i²) ≤ 11 M₋|_{7}` and `27 · (2 ∑ y_i²) ≤ M₊|_{7}`.
2. **Wave-34 Universal `U_w`-`N(26)` Twin-Pair Double-Counting Inequality & Conway-99 Obstruction**
   (`twin_pair_double_count_and_zero_slack`, `conway99_twin_pair_s_obstruction`):
   - For **ANY** finite graph `G`, **ANY** `w₁, w₂ : V`, and **ANY** `X, U : Finset V` with
     `Disjoint (G.neighborFinset w₁ ∩ U) (G.neighborFinset w₂ ∩ U)` (so `u_v ∈ {0, 1}` on `U`),
     proves `∑_{v ∈ U} u_v (d_X(v) - 1) ≤ ∑_{v ∈ U} C(d_X(v), 2)` in pure integer common-neighbor
     form together with the exact zero-slack equality characterization
     (`u_v = 0 ⇒ d_X(v) ≤ 1`, `u_v = 1 ⇒ d_X(v) ∈ {1, 2}`);
   - Specializes to **ANY** induced subgraph `S` of **ANY** Conway-99 graph with a non-adjacent
     twin pair `w₁, w₂ ∈ S` having `|N(w₁) ∩ N(w₂) ∩ S| = 2`, giving a pure `G[S]`-only integer
     extension obstruction (`LHS(G[S]) ≤ RHS(G[S])`, zero `Sᶜ ↔ Sᶜ` edges).
-/

open scoped BigOperators Matrix
open Matrix SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Unified `Fin 50` Coordinates, Gram Weights, and `V_+` / `V_-` Quotient Matrices -/

section P2Unified50

/-- Diagonal Gram weight `G_{xx} = d_x` on `Fin 50`: `1` at `0 = v₀`, `2` on `1..=49`. -/
def p2Weight (x : Fin 50) : ℤ :=
  if x.val = 0 then 1 else 2

/-- Antisymmetric (`V_-`) diagonal Gram weight `G₀`: `0` at `0 = v₀`, `2` on `1..=49`. -/
def p2VMinusWeight (x : Fin 50) : ℤ :=
  if x.val = 0 then 0 else 2

/-- Linear weight sum `dᵀ y = y 0 + 2 ∑_{x ≠ 0} y x`. -/
def p2LinearSum (y : Fin 50 → ℤ) : ℤ :=
  ∑ x : Fin 50, p2Weight x * y x

/-- Diagonal Gram quadratic form `yᵀ G y = (y 0)² + 2 ∑_{x ≠ 0} (y x)²`. -/
def p2GramQuad (y : Fin 50 → ℤ) : ℤ :=
  ∑ x : Fin 50, p2Weight x * (y x * y x)

/-- Exact `V_-` Gram quadratic form `yᵀ G₀ y = 2 ∑_{x ≠ 0} (y x)²`. -/
def p2VMinusGramQuad (y : Fin 50 → ℤ) : ℤ :=
  ∑ x : Fin 50, p2VMinusWeight x * (y x * y x)

/-- Sign of the `G₁`-to-`Γ₂` adjacency entry in `V_-` (matching Wave 31 `checker/src/lib.rs`
`g1_entry`): `+1` if `orbitRep F u` attaches to `F.edge p false`, `-1` if to `F.edge p true`,
and `0` otherwise. -/
def p2G1MinusSign (p : Fin 7) (u : Fin 42) : ℤ :=
  if orbitI u = p then 1
  else if orbitJ u = p then (if orbitSide u then -1 else 1)
  else 0

/-- Equivalence splitting `Fin 50` into `{0} ⊕ Fin 7 (1..=7) ⊕ Fin 42 (8..=49)`. -/
def p2IdxEquiv : (Unit ⊕ Fin 7 ⊕ Fin 42) ≃ Fin 50 where
  toFun
    | Sum.inl () => 0
    | Sum.inr (Sum.inl p) => ⟨p.val + 1, by omega⟩
    | Sum.inr (Sum.inr u) => ⟨u.val + 8, by omega⟩
  invFun x :=
    if h0 : x.val = 0 then Sum.inl ()
    else if h1 : x.val ≤ 7 then Sum.inr (Sum.inl ⟨x.val - 1, by omega⟩)
    else Sum.inr (Sum.inr ⟨x.val - 8, by omega⟩)
  left_inv x := by
    rcases x with ⟨⟩ | (p | u)
    · simp
    · dsimp only
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg Sum.inr (congrArg Sum.inl (Fin.ext (Nat.add_sub_cancel p.val 1)))
    · dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      exact congrArg Sum.inr (congrArg Sum.inr (Fin.ext (Nat.add_sub_cancel u.val 8)))
  right_inv x := by
    dsimp only
    by_cases h0 : x.val = 0
    · rw [dite_eq_left h0]; ext; exact h0.symm
    · rw [dite_eq_right h0]
      by_cases h1 : x.val ≤ 7
      · rw [dite_eq_left h1]; ext; dsimp; omega
      · rw [dite_eq_right h1]; ext; dsimp; omega

private lemma p2_sum_fin50 (g : Fin 50 → ℤ) :
    ∑ x : Fin 50, g x =
      g 0 + (∑ p : Fin 7, g ⟨p.val + 1, by omega⟩) +
        (∑ u : Fin 42, g ⟨u.val + 8, by omega⟩) := by
  rw [← Fintype.sum_equiv p2IdxEquiv (fun a => g (p2IdxEquiv a)) g (fun _ => rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]
  rfl

section FrameQuotient50

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G} (F : InvolutionFrame G t)

/-- Same-side indicator `s(u, v) = 1` iff `orbitRep F u ~ orbitRep F v`. -/
noncomputable def orbitSame (u v : Fin 42) : ℤ :=
  if G.Adj (orbitRep F u) (orbitRep F v) then 1 else 0

/-- Opposite-side indicator `o(u, v) = 1` iff `orbitRep F u ~ t (orbitRep F v)`. -/
noncomputable def orbitOpp (u v : Fin 42) : ℤ :=
  if G.Adj (orbitRep F u) (t (orbitRep F v)) then 1 else 0

/-- Antisymmetric (`V_-`) orbit adjacency difference `B(u, v) = s(u, v) - o(u, v)`. -/
noncomputable def orbitDiff (u v : Fin 42) : ℤ :=
  orbitSame F u v - orbitOpp F u v

/-- Lift a `50`-coordinate vector `y : Fin 50 → ℤ` to a `t`-invariant (`V_+`) function on `V`. -/
noncomputable def InvolutionFrame.liftVPlus (y : Fin 50 → ℤ) (v : V) : ℤ :=
  (if v = F.v₀ then y 0 else 0) +
  (∑ p : Fin 7, if v = F.edge p false ∨ v = F.edge p true then y ⟨p.val + 1, by omega⟩ else 0) +
  (∑ u : Fin 42, if v ∈ orbitSet F u then y ⟨u.val + 8, by omega⟩ else 0)

/-- Lift a `50`-coordinate vector `y : Fin 50 → ℤ` to a `t`-anti-invariant (`V_-`) function on `V`
(`v₀ ↦ 0`, `edge p false/true ↦ ±y(p+1)`, `orbitRep u / t(orbitRep u) ↦ ±y(u+8)`). -/
noncomputable def InvolutionFrame.liftVMinus (y : Fin 50 → ℤ) (v : V) : ℤ :=
  (∑ p : Fin 7,
    ((if v = F.edge p false then y ⟨p.val + 1, by omega⟩ else 0) -
     (if v = F.edge p true then y ⟨p.val + 1, by omega⟩ else 0))) +
  (∑ u : Fin 42,
    ((if v = orbitRep F u then y ⟨u.val + 8, by omega⟩ else 0) -
     (if v = t (orbitRep F u) then y ⟨u.val + 8, by omega⟩ else 0)))

/-- Symmetric unnormalized `50 × 50` `V_+` quotient adjacency matrix `A_+`
(matching Wave 31 `0x0b` `spec_id ∈ {0, 1}`):
- `A_+(0, p+1) = A_+(p+1, 0) = 2`
- `A_+(p+1, p+1) = 2`
- `A_+(p+1, u+8) = A_+(u+8, p+1) = 2` if `orbitTouch p u` else `0`
- `A_+(u+8, v+8) = 2 · orbitQ F u v`. -/
noncomputable def InvolutionFrame.vPlusAdj (x y : Fin 50) : ℤ :=
  match p2IdxEquiv.symm x, p2IdxEquiv.symm y with
  | Sum.inl (), Sum.inr (Sum.inl _) => 2
  | Sum.inr (Sum.inl _), Sum.inl () => 2
  | Sum.inr (Sum.inl p), Sum.inr (Sum.inl q) => if p = q then 2 else 0
  | Sum.inr (Sum.inl p), Sum.inr (Sum.inr u) => if orbitTouch p u then 2 else 0
  | Sum.inr (Sum.inr u), Sum.inr (Sum.inl p) => if orbitTouch p u then 2 else 0
  | Sum.inr (Sum.inr u), Sum.inr (Sum.inr v) => 2 * orbitQ F u v
  | _, _ => 0

/-- Symmetric unnormalized `50 × 50` `V_-` quotient adjacency matrix `A_-`
(matching Wave 31 `0x0b` `spec_id ∈ {2, 3}`):
- `A_-(p+1, p+1) = -2`
- `A_-(p+1, u+8) = A_-(u+8, p+1) = 2 · p2G1MinusSign p u`
- `A_-(u+8, v+8) = 2 · orbitDiff F u v = 2 · (s(u, v) - o(u, v))`
- row/col `0` identically `0`. -/
noncomputable def InvolutionFrame.vMinusAdj (x y : Fin 50) : ℤ :=
  match p2IdxEquiv.symm x, p2IdxEquiv.symm y with
  | Sum.inr (Sum.inl p), Sum.inr (Sum.inl q) => if p = q then -2 else 0
  | Sum.inr (Sum.inl p), Sum.inr (Sum.inr u) => 2 * p2G1MinusSign p u
  | Sum.inr (Sum.inr u), Sum.inr (Sum.inl p) => 2 * p2G1MinusSign p u
  | Sum.inr (Sum.inr u), Sum.inr (Sum.inr v) => 2 * orbitDiff F u v
  | _, _ => 0

/-- Matrix-vector product `(A_+ y)_x`. -/
noncomputable def InvolutionFrame.vPlusAdjMul (y : Fin 50 → ℤ) (x : Fin 50) : ℤ :=
  ∑ z : Fin 50, F.vPlusAdj x z * y z

/-- Adjacency quadratic form `yᵀ A_+ y`. -/
noncomputable def InvolutionFrame.vPlusAdjQuad (y : Fin 50 → ℤ) : ℤ :=
  ∑ x : Fin 50, y x * F.vPlusAdjMul y x

/-- Reduced `M₋` row entry `((27 G - 9 A_+ + d dᵀ) y)_x` on `V_+`. -/
noncomputable def InvolutionFrame.vPlusMMinusRow (y : Fin 50 → ℤ) (x : Fin 50) : ℤ :=
  27 * p2Weight x * y x - 9 * F.vPlusAdjMul y x + p2Weight x * p2LinearSum y

/-- Reduced `M₋` quadratic form `yᵀ (27 G - 9 A_+ + d dᵀ) y` on `V_+`. -/
noncomputable def InvolutionFrame.vPlusMMinusQuad (y : Fin 50 → ℤ) : ℤ :=
  27 * p2GramQuad y - 9 * F.vPlusAdjQuad y + p2LinearSum y * p2LinearSum y

/-- Wave-31 `0x0b` `spec_id = 0` form `yᵀ (297 G - 99 A_+ + 11 d dᵀ) y = 11 * vPlusMMinusQuad y`. -/
noncomputable def InvolutionFrame.vPlusMMinus99Quad (y : Fin 50 → ℤ) : ℤ :=
  297 * p2GramQuad y - 99 * F.vPlusAdjQuad y + 11 * (p2LinearSum y * p2LinearSum y)

/-- Reduced `M₊` row entry `((44 G + 11 A_+ - 2 d dᵀ) y)_x` on `V_+`. -/
noncomputable def InvolutionFrame.vPlusMPlusRow (y : Fin 50 → ℤ) (x : Fin 50) : ℤ :=
  44 * p2Weight x * y x + 11 * F.vPlusAdjMul y x - 2 * p2Weight x * p2LinearSum y

/-- Reduced `M₊` quadratic form `yᵀ (44 G + 11 A_+ - 2 d dᵀ) y` on `V_+`. -/
noncomputable def InvolutionFrame.vPlusMPlusQuad (y : Fin 50 → ℤ) : ℤ :=
  44 * p2GramQuad y + 11 * F.vPlusAdjQuad y - 2 * (p2LinearSum y * p2LinearSum y)

/-- Wave-31 `0x0b` `spec_id = 1` form `yᵀ (396 G + 99 A_+ - 18 d dᵀ) y = 9 * vPlusMPlusQuad y`. -/
noncomputable def InvolutionFrame.vPlusMPlus99Quad (y : Fin 50 → ℤ) : ℤ :=
  396 * p2GramQuad y + 99 * F.vPlusAdjQuad y - 18 * (p2LinearSum y * p2LinearSum y)

/-- Matrix-vector product `(A_- y)_x`. -/
noncomputable def InvolutionFrame.vMinusAdjMul (y : Fin 50 → ℤ) (x : Fin 50) : ℤ :=
  ∑ z : Fin 50, F.vMinusAdj x z * y z

/-- Adjacency quadratic form `yᵀ A_- y`. -/
noncomputable def InvolutionFrame.vMinusAdjQuad (y : Fin 50 → ℤ) : ℤ :=
  ∑ x : Fin 50, y x * F.vMinusAdjMul y x

/-- Row entry `((3 G₀ - A_-) y)_x` on `V_-`. -/
noncomputable def InvolutionFrame.vMinusMMinusRow (y : Fin 50 → ℤ) (x : Fin 50) : ℤ :=
  3 * p2VMinusWeight x * y x - F.vMinusAdjMul y x

/-- Row entry `((4 G₀ + A_-) y)_x` on `V_-`. -/
noncomputable def InvolutionFrame.vMinusMPlusRow (y : Fin 50 → ℤ) (x : Fin 50) : ℤ :=
  4 * p2VMinusWeight x * y x + F.vMinusAdjMul y x

/-- Exact `V_-` `M₋` form `yᵀ (3 G₀ - A_-) y` (independent of `y 0`). -/
noncomputable def InvolutionFrame.vMinusMMinusExactQuad (y : Fin 50 → ℤ) : ℤ :=
  3 * p2VMinusGramQuad y - F.vMinusAdjQuad y

/-- Wave-31 `0x0b` `spec_id = 2` form `yᵀ (3 G - A_-) y = vMinusMMinusExactQuad y + 3 (y 0)²`. -/
noncomputable def InvolutionFrame.vMinusMMinusQuad (y : Fin 50 → ℤ) : ℤ :=
  3 * p2GramQuad y - F.vMinusAdjQuad y

/-- Exact `V_-` `M₊` form `yᵀ (4 G₀ + A_-) y` (independent of `y 0`). -/
noncomputable def InvolutionFrame.vMinusMPlusExactQuad (y : Fin 50 → ℤ) : ℤ :=
  4 * p2VMinusGramQuad y + F.vMinusAdjQuad y

/-- Wave-31 `0x0b` `spec_id = 3` form `yᵀ (4 G + A_-) y = vMinusMPlusExactQuad y + 4 (y 0)²`. -/
noncomputable def InvolutionFrame.vMinusMPlusQuad (y : Fin 50 → ℤ) : ℤ :=
  4 * p2GramQuad y + F.vMinusAdjQuad y

/-! #### Internal Sum-Partition & Lift Evaluation Lemmas -/

private lemma InvolutionFrame.sum_univ_p2 (h : V → ℤ) :
    ∑ v : V, h v =
      h F.v₀ + (∑ p : Fin 7, (h (F.edge p false) + h (F.edge p true))) +
      (∑ u : Fin 42, (h (orbitRep F u) + h (t (orbitRep F u)))) := by
  have hv0_not_N0 : F.v₀ ∉ G.neighborFinset F.v₀ := by simp [SimpleGraph.mem_neighborFinset]
  have hdisj_g2 : Disjoint (insert F.v₀ (G.neighborFinset F.v₀)) (gamma2 G F.v₀) :=
    Finset.disjoint_sdiff
  have huniv : (Finset.univ : Finset V) = insert F.v₀ (G.neighborFinset F.v₀) ∪ gamma2 G F.v₀ := by
    ext x; simp [gamma2]
  rw [huniv, Finset.sum_union hdisj_g2, Finset.sum_insert hv0_not_N0]
  have hN0 : ∑ x ∈ G.neighborFinset F.v₀, h x =
      ∑ p : Fin 7, (h (F.edge p false) + h (F.edge p true)) := by
    rw [F.neighborFinset_v0_eq, Finset.sum_image (fun _ _ _ _ h' => F.edge_inj h'),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [Function.uncurry, add_comm]
  have hG2 : ∑ x ∈ gamma2 G F.v₀, h x =
      ∑ u : Fin 42, (h (orbitRep F u) + h (t (orbitRep F u))) := by
    rw [gamma2_eq_biUnion_orbitSet, Finset.sum_biUnion (orbitSet_pairwiseDisjoint F)]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [orbitSet]
    rw [Finset.sum_pair (orbitRep_ne_t F u)]
  rw [hN0, hG2]

private lemma InvolutionFrame.v0_notMem_orbitSet (u : Fin 42) : F.v₀ ∉ orbitSet F u := by
  intro hmem
  have hg2 : F.v₀ ∈ gamma2 G F.v₀ := by
    rw [gamma2_eq_biUnion_orbitSet]; exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hmem⟩
  simp [gamma2] at hg2

private lemma InvolutionFrame.edge_notMem_orbitSet (p : Fin 7) (s : Bool) (u : Fin 42) :
    F.edge p s ∉ orbitSet F u := by
  intro hmem
  have hg2 : F.edge p s ∈ gamma2 G F.v₀ := by
    rw [gamma2_eq_biUnion_orbitSet]; exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hmem⟩
  simp [gamma2, SimpleGraph.mem_neighborFinset, F.edge_adj p s] at hg2

private lemma InvolutionFrame.orbitSet_ne_v0_and_edge (u : Fin 42) {x : V} (hx : x ∈ orbitSet F u) :
    x ≠ F.v₀ ∧ ∀ (p : Fin 7) (s : Bool), x ≠ F.edge p s :=
  ⟨fun h => F.v0_notMem_orbitSet u (h ▸ hx),
   fun p s h => F.edge_notMem_orbitSet p s u (h ▸ hx)⟩

private lemma InvolutionFrame.liftVPlus_v0 (y : Fin 50 → ℤ) :
    F.liftVPlus y F.v₀ = y 0 := by
  dsimp only [InvolutionFrame.liftVPlus]
  have h1 : (∑ p : Fin 7, if F.v₀ = F.edge p false ∨ F.v₀ = F.edge p true then y ⟨p.val + 1, by omega⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun p _ => by simp [(F.edge_ne_v0 p false).symm, (F.edge_ne_v0 p true).symm]
  have h2 : (∑ u : Fin 42, if F.v₀ ∈ orbitSet F u then y ⟨u.val + 8, by omega⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun u _ => by simp [F.v0_notMem_orbitSet u]
  simp [h1, h2]

private lemma InvolutionFrame.liftVPlus_edge (y : Fin 50 → ℤ) (p : Fin 7) (s : Bool) :
    F.liftVPlus y (F.edge p s) = y ⟨p.val + 1, by omega⟩ := by
  dsimp only [InvolutionFrame.liftVPlus]
  have h0 : F.edge p s ≠ F.v₀ := F.edge_ne_v0 p s
  have h1 : (∑ q : Fin 7, if F.edge p s = F.edge q false ∨ F.edge p s = F.edge q true then y ⟨q.val + 1, by omega⟩ else 0) =
      y ⟨p.val + 1, by omega⟩ := by
    rw [Finset.sum_eq_single p]
    · cases s <;> simp
    · intro q _ hqp
      have hF : F.edge p s ≠ F.edge q false := F.edge_ne_of_ne (fun h => hqp (Prod.mk.inj h).1.symm)
      have hT : F.edge p s ≠ F.edge q true := F.edge_ne_of_ne (fun h => hqp (Prod.mk.inj h).1.symm)
      simp [hF, hT]
    · intro hp; exact (hp (Finset.mem_univ _)).elim
  have h2 : (∑ u : Fin 42, if F.edge p s ∈ orbitSet F u then y ⟨u.val + 8, by omega⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun u _ => by simp [F.edge_notMem_orbitSet p s u]
  simp [h0, h1, h2]

private lemma InvolutionFrame.liftVPlus_orb (y : Fin 50 → ℤ) (u : Fin 42) {x : V} (hx : x ∈ orbitSet F u) :
    F.liftVPlus y x = y ⟨u.val + 8, by omega⟩ := by
  obtain ⟨hnev0, hneed⟩ := F.orbitSet_ne_v0_and_edge u hx
  dsimp only [InvolutionFrame.liftVPlus]
  have h1 : (∑ p : Fin 7, if x = F.edge p false ∨ x = F.edge p true then y ⟨p.val + 1, by omega⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun p _ => by simp [hneed p false, hneed p true]
  have h2 : (∑ v : Fin 42, if x ∈ orbitSet F v then y ⟨v.val + 8, by omega⟩ else 0) =
      y ⟨u.val + 8, by omega⟩ := by
    rw [Finset.sum_eq_single u]
    · simp [hx]
    · intro v _ hvu
      have hnot : x ∉ orbitSet F v :=
        Finset.disjoint_left.mp (orbitSet_pairwiseDisjoint F
          (Finset.mem_coe.mpr (Finset.mem_univ u))
          (Finset.mem_coe.mpr (Finset.mem_univ v)) hvu.symm) hx
      simp [hnot]
    · intro hu; exact (hu (Finset.mem_univ _)).elim
  simp [hnev0, h1, h2]

private lemma InvolutionFrame.liftVPlus_sum (y : Fin 50 → ℤ) :
    ∑ v : V, F.liftVPlus y v = p2LinearSum y := by
  rw [F.sum_univ_p2, p2LinearSum, p2_sum_fin50, F.liftVPlus_v0]
  have h0 : p2Weight 0 * y 0 = y 0 := by simp [p2Weight]
  have h1 : ∑ p : Fin 7, (F.liftVPlus y (F.edge p false) + F.liftVPlus y (F.edge p true)) =
      ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ :=
    Finset.sum_congr rfl fun p _ => by
      rw [F.liftVPlus_edge, F.liftVPlus_edge]; simp [p2Weight, two_mul]
  have h2 : ∑ u : Fin 42, (F.liftVPlus y (orbitRep F u) + F.liftVPlus y (t (orbitRep F u))) =
      ∑ u : Fin 42, p2Weight ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩ :=
    Finset.sum_congr rfl fun u _ => by
      rw [F.liftVPlus_orb y u (by simp [orbitSet]), F.liftVPlus_orb y u (by simp [orbitSet])]
      simp [p2Weight, two_mul]
  rw [h0, h1, h2]

private lemma InvolutionFrame.liftVPlus_sum_sq (y : Fin 50 → ℤ) :
    ∑ v : V, F.liftVPlus y v * F.liftVPlus y v = p2GramQuad y := by
  rw [F.sum_univ_p2, p2GramQuad, p2_sum_fin50, F.liftVPlus_v0]
  have h0 : p2Weight 0 * (y 0 * y 0) = y 0 * y 0 := by simp [p2Weight]
  have h1 : ∑ p : Fin 7, (F.liftVPlus y (F.edge p false) * F.liftVPlus y (F.edge p false) +
        F.liftVPlus y (F.edge p true) * F.liftVPlus y (F.edge p true)) =
      ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ * (y ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩) :=
    Finset.sum_congr rfl fun p _ => by
      rw [F.liftVPlus_edge, F.liftVPlus_edge]; simp [p2Weight, two_mul]
  have h2 : ∑ u : Fin 42, (F.liftVPlus y (orbitRep F u) * F.liftVPlus y (orbitRep F u) +
        F.liftVPlus y (t (orbitRep F u)) * F.liftVPlus y (t (orbitRep F u))) =
      ∑ u : Fin 42, p2Weight ⟨u.val + 8, by omega⟩ * (y ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩) :=
    Finset.sum_congr rfl fun u _ => by
      rw [F.liftVPlus_orb y u (by simp [orbitSet]), F.liftVPlus_orb y u (by simp [orbitSet])]
      simp [p2Weight, two_mul]
  rw [h0, h1, h2]

private lemma InvolutionFrame.edge_adj_orbitVert_iff (p : Fin 7) (s : Bool) (u : Fin 42) (b : Bool) :
    G.Adj (F.edge p s) (orbitVert F u b) ↔
      (p = orbitI u ∧ s = b) ∨ (p = orbitJ u ∧ s = xor b (orbitSide u)) := by
  rw [orbitVert_eq_zVert, zVert_adj_edge_iff F (orbitI_ne_orbitJ u)]

private lemma InvolutionFrame.vPlusAdjMul_0 (y : Fin 50 → ℤ) :
    F.vPlusAdjMul y 0 = 2 * ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ := by
  rw [InvolutionFrame.vPlusAdjMul, p2_sum_fin50, Finset.mul_sum]
  have h0 : F.vPlusAdj 0 0 * y 0 = 0 := by simp [InvolutionFrame.vPlusAdj, p2IdxEquiv]
  have h1 : ∀ p : Fin 7, F.vPlusAdj 0 ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ =
      2 * y ⟨p.val + 1, by omega⟩ := fun p => by
    have hsym : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
    have hsym0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
    simp [InvolutionFrame.vPlusAdj, hsym0, hsym]
  have h2 : ∑ u : Fin 42, F.vPlusAdj 0 ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun u _ => by
      have hsym : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
      have hsym0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
      simp [InvolutionFrame.vPlusAdj, hsym0, hsym]
  rw [h0, zero_add, h2, add_zero]
  exact Finset.sum_congr rfl fun p _ => h1 p

private lemma InvolutionFrame.vPlusAdjMul_edge (y : Fin 50 → ℤ) (p : Fin 7) :
    F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ =
      2 * (y 0 + y ⟨p.val + 1, by omega⟩ +
        ∑ u : Fin 42, if orbitTouch p u then y ⟨u.val + 8, by omega⟩ else 0) := by
  rw [InvolutionFrame.vPlusAdjMul, p2_sum_fin50]
  have hsym0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  have hsymp : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
  have h0 : F.vPlusAdj ⟨p.val + 1, by omega⟩ 0 * y 0 = 2 * y 0 := by
    simp [InvolutionFrame.vPlusAdj, hsymp, hsym0]
  have h1 : ∑ q : Fin 7, F.vPlusAdj ⟨p.val + 1, by omega⟩ ⟨q.val + 1, by omega⟩ * y ⟨q.val + 1, by omega⟩ =
      2 * y ⟨p.val + 1, by omega⟩ := by
    rw [Finset.sum_eq_single p]
    · simp [InvolutionFrame.vPlusAdj, hsymp]
    · intro q _ hqp
      have hsymq : p2IdxEquiv.symm ⟨q.val + 1, by omega⟩ = Sum.inr (Sum.inl q) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl q))
      simp [InvolutionFrame.vPlusAdj, hsymp, hsymq, hqp.symm]
    · intro hp; exact (hp (Finset.mem_univ _)).elim
  have h2 : ∑ u : Fin 42, F.vPlusAdj ⟨p.val + 1, by omega⟩ ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩ =
      2 * ∑ u : Fin 42, if orbitTouch p u then y ⟨u.val + 8, by omega⟩ else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsymu : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
    simp only [InvolutionFrame.vPlusAdj, hsymp, hsymu]
    split_ifs <;> ring
  rw [h0, h1, h2]; ring

private lemma InvolutionFrame.vPlusAdjMul_orb (y : Fin 50 → ℤ) (u : Fin 42) :
    F.vPlusAdjMul y ⟨u.val + 8, by omega⟩ =
      2 * (y ⟨(orbitI u).val + 1, by omega⟩ + y ⟨(orbitJ u).val + 1, by omega⟩ +
        ∑ v : Fin 42, orbitQ F u v * y ⟨v.val + 8, by omega⟩) := by
  rw [InvolutionFrame.vPlusAdjMul, p2_sum_fin50]
  have hsym0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  have hsymu : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
  have h0 : F.vPlusAdj ⟨u.val + 8, by omega⟩ 0 * y 0 = 0 := by
    simp [InvolutionFrame.vPlusAdj, hsymu, hsym0]
  have h1 : ∑ p : Fin 7, F.vPlusAdj ⟨u.val + 8, by omega⟩ ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ =
      2 * (y ⟨(orbitI u).val + 1, by omega⟩ + y ⟨(orbitJ u).val + 1, by omega⟩) := by
    have hpt : ∀ p : Fin 7,
        F.vPlusAdj ⟨u.val + 8, by omega⟩ ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ =
          (if p = orbitI u then 2 * y ⟨p.val + 1, by omega⟩ else 0) +
          (if p = orbitJ u then 2 * y ⟨p.val + 1, by omega⟩ else 0) := by
      intro p
      have hsymp : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
      simp only [InvolutionFrame.vPlusAdj, hsymu, hsymp]
      by_cases hi : p = orbitI u
      · have hj : p ≠ orbitJ u := hi ▸ orbitI_ne_orbitJ u
        have ht : orbitTouch p u = true := (orbitTouch_iff p u).mpr (Or.inl hi.symm)
        rw [ht, ite_eq_left hi, ite_eq_right hj]; norm_num
      · by_cases hj : p = orbitJ u
        · have ht : orbitTouch p u = true := (orbitTouch_iff p u).mpr (Or.inr hj.symm)
          rw [ht, ite_eq_right hi, ite_eq_left hj]; norm_num
        · have hnt : orbitTouch p u = false :=
            Bool.eq_false_iff.mpr fun h => ((orbitTouch_iff p u).mp h).elim (fun h' => hi h'.symm) (fun h' => hj h'.symm)
          rw [hnt, ite_eq_right hi, ite_eq_right hj]; norm_num
    simp_rw [hpt, Finset.sum_add_distrib]
    simp [mul_add]
  have h2 : ∑ v : Fin 42, F.vPlusAdj ⟨u.val + 8, by omega⟩ ⟨v.val + 8, by omega⟩ * y ⟨v.val + 8, by omega⟩ =
      2 * ∑ v : Fin 42, orbitQ F u v * y ⟨v.val + 8, by omega⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsymv : p2IdxEquiv.symm ⟨v.val + 8, by omega⟩ = Sum.inr (Sum.inr v) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr v))
    simp only [InvolutionFrame.vPlusAdj, hsymu, hsymv]; ring
  rw [h0, zero_add, h1, h2]; ring

private lemma InvolutionFrame.liftVPlus_nb_v0 (y : Fin 50 → ℤ) :
    ∑ w ∈ G.neighborFinset F.v₀, F.liftVPlus y w = F.vPlusAdjMul y 0 := by
  have hflt : ∑ w ∈ G.neighborFinset F.v₀, F.liftVPlus y w =
      ∑ w : V, if G.Adj F.v₀ w then F.liftVPlus y w else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hflt, F.sum_univ_p2, F.vPlusAdjMul_0, Finset.mul_sum]
  have h0 : (if G.Adj F.v₀ F.v₀ then F.liftVPlus y F.v₀ else 0) = 0 := by simp
  have h1 : ∀ p : Fin 7,
      (if G.Adj F.v₀ (F.edge p false) then F.liftVPlus y (F.edge p false) else 0) +
      (if G.Adj F.v₀ (F.edge p true) then F.liftVPlus y (F.edge p true) else 0) =
      2 * y ⟨p.val + 1, by omega⟩ := fun p => by
    simp [F.edge_adj p false, F.edge_adj p true, F.liftVPlus_edge, two_mul]
  have h2 : ∑ u : Fin 42,
      ((if G.Adj F.v₀ (orbitRep F u) then F.liftVPlus y (orbitRep F u) else 0) +
       (if G.Adj F.v₀ (t (orbitRep F u)) then F.liftVPlus y (t (orbitRep F u)) else 0)) = 0 :=
    Finset.sum_eq_zero fun u _ => by
      have hn1 : ¬ G.Adj F.v₀ (orbitRep F u) := by
        have hm := orbitRep_mem_gamma2 F u
        simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset, true_and] at hm
        exact fun h => hm (Or.inr h)
      have hn2 : ¬ G.Adj F.v₀ (t (orbitRep F u)) := by
        have hm := orbitVert_mem_gamma2 F u true
        simp only [orbitVert, ↓reduceIte, gamma2, Finset.mem_sdiff, Finset.mem_univ,
          Finset.mem_insert, SimpleGraph.mem_neighborFinset, true_and] at hm
        exact fun h => hm (Or.inr h)
      simp [hn1, hn2]
  rw [h0, zero_add, h2, add_zero]
  exact Finset.sum_congr rfl fun p _ => h1 p

private lemma InvolutionFrame.liftVPlus_nb_edge (y : Fin 50 → ℤ) (p : Fin 7) (s : Bool) :
    2 * ∑ w ∈ G.neighborFinset (F.edge p s), F.liftVPlus y w =
      F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ := by
  have hflt : ∑ w ∈ G.neighborFinset (F.edge p s), F.liftVPlus y w =
      ∑ w : V, if G.Adj (F.edge p s) w then F.liftVPlus y w else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hflt, F.sum_univ_p2, F.vPlusAdjMul_edge]
  congr 1
  have h0 : (if G.Adj (F.edge p s) F.v₀ then F.liftVPlus y F.v₀ else 0) = y 0 := by
    simp [(F.edge_adj p s).symm, F.liftVPlus_v0]
  have h1 : ∑ q : Fin 7,
      ((if G.Adj (F.edge p s) (F.edge q false) then F.liftVPlus y (F.edge q false) else 0) +
       (if G.Adj (F.edge p s) (F.edge q true) then F.liftVPlus y (F.edge q true) else 0)) =
      y ⟨p.val + 1, by omega⟩ := by
    rw [Finset.sum_eq_single p]
    · have hft : G.Adj (F.edge p false) (F.edge p true) := F.edge_adj_edge_same p false
      cases s
      · simp [hft, F.liftVPlus_edge]
      · simp [hft.symm, F.liftVPlus_edge]
    · intro q _ hqp
      simp [F.edge_not_adj_of_ne (Ne.symm hqp) s false, F.edge_not_adj_of_ne (Ne.symm hqp) s true]
    · intro hp; exact (hp (Finset.mem_univ _)).elim
  have h2 : ∑ u : Fin 42,
      ((if G.Adj (F.edge p s) (orbitRep F u) then F.liftVPlus y (orbitRep F u) else 0) +
       (if G.Adj (F.edge p s) (t (orbitRep F u)) then F.liftVPlus y (t (orbitRep F u)) else 0)) =
      ∑ u : Fin 42, if orbitTouch p u then y ⟨u.val + 8, by omega⟩ else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have haF : G.Adj (F.edge p s) (orbitRep F u) ↔
        (p = orbitI u ∧ s = false) ∨ (p = orbitJ u ∧ s = orbitSide u) := by
      simpa [orbitVert] using F.edge_adj_orbitVert_iff p s u false
    have haT : G.Adj (F.edge p s) (t (orbitRep F u)) ↔
        (p = orbitI u ∧ s = true) ∨ (p = orbitJ u ∧ s = !orbitSide u) := by
      simpa [orbitVert] using F.edge_adj_orbitVert_iff p s u true
    rw [F.liftVPlus_orb y u (by simp [orbitSet]), F.liftVPlus_orb y u (by simp [orbitSet])]
    by_cases hpi : p = orbitI u
    · have ht : orbitTouch p u = true := (orbitTouch_iff p u).mpr (Or.inl hpi.symm)
      rw [ht]; simp only [haF, haT]
      cases s <;> simp [hpi, orbitI_ne_orbitJ u]
    · by_cases hpj : p = orbitJ u
      · have ht : orbitTouch p u = true := (orbitTouch_iff p u).mpr (Or.inr hpj.symm)
        rw [ht]; simp only [haF, haT]
        cases s <;> cases orbitSide u <;> simp [hpj, (orbitI_ne_orbitJ u).symm]
      · have hnt : orbitTouch p u = false :=
          Bool.eq_false_iff.mpr fun h => ((orbitTouch_iff p u).mp h).elim (fun h' => hpi h'.symm) (fun h' => hpj h'.symm)
        rw [hnt]; simp only [haF, haT]
        simp [hpi, hpj]
  rw [h0, h1, h2]

private lemma InvolutionFrame.liftVPlus_nb_orb (y : Fin 50 → ℤ) (u : Fin 42) (b : Bool) :
    2 * ∑ w ∈ G.neighborFinset (orbitVert F u b), F.liftVPlus y w =
      F.vPlusAdjMul y ⟨u.val + 8, by omega⟩ := by
  have hflt : ∑ w ∈ G.neighborFinset (orbitVert F u b), F.liftVPlus y w =
      ∑ w : V, if G.Adj (orbitVert F u b) w then F.liftVPlus y w else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hflt, F.sum_univ_p2, F.vPlusAdjMul_orb]
  congr 1
  have h0 : (if G.Adj (orbitVert F u b) F.v₀ then F.liftVPlus y F.v₀ else 0) = 0 := by
    have hna : ¬ G.Adj (orbitVert F u b) F.v₀ := by
      have hm := orbitVert_mem_gamma2 F u b
      simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        SimpleGraph.mem_neighborFinset, true_and] at hm
      exact fun h => hm (Or.inr h.symm)
    simp [hna]
  have h1 : ∑ p : Fin 7,
      ((if G.Adj (orbitVert F u b) (F.edge p false) then F.liftVPlus y (F.edge p false) else 0) +
       (if G.Adj (orbitVert F u b) (F.edge p true) then F.liftVPlus y (F.edge p true) else 0)) =
      y ⟨(orbitI u).val + 1, by omega⟩ + y ⟨(orbitJ u).val + 1, by omega⟩ := by
    have hpt : ∀ p : Fin 7,
        ((if G.Adj (orbitVert F u b) (F.edge p false) then F.liftVPlus y (F.edge p false) else 0) +
         (if G.Adj (orbitVert F u b) (F.edge p true) then F.liftVPlus y (F.edge p true) else 0)) =
        (if p = orbitI u then y ⟨p.val + 1, by omega⟩ else 0) +
        (if p = orbitJ u then y ⟨p.val + 1, by omega⟩ else 0) := by
      intro p
      rw [F.liftVPlus_edge, F.liftVPlus_edge]
      have haF : G.Adj (orbitVert F u b) (F.edge p false) ↔
          (p = orbitI u ∧ false = b) ∨ (p = orbitJ u ∧ false = xor b (orbitSide u)) := by
        rw [G.adj_comm]; exact F.edge_adj_orbitVert_iff p false u b
      have haT : G.Adj (orbitVert F u b) (F.edge p true) ↔
          (p = orbitI u ∧ true = b) ∨ (p = orbitJ u ∧ true = xor b (orbitSide u)) := by
        rw [G.adj_comm]; exact F.edge_adj_orbitVert_iff p true u b
      by_cases hpi : p = orbitI u
      · simp only [haF, haT]
        cases b <;> simp [hpi, orbitI_ne_orbitJ u]
      · by_cases hpj : p = orbitJ u
        · simp only [haF, haT]
          cases b <;> cases orbitSide u <;> simp [hpj, (orbitI_ne_orbitJ u).symm]
        · simp only [haF, haT]
          simp [hpi, hpj]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp
  have h2 : ∑ v : Fin 42,
      ((if G.Adj (orbitVert F u b) (orbitRep F v) then F.liftVPlus y (orbitRep F v) else 0) +
       (if G.Adj (orbitVert F u b) (t (orbitRep F v)) then F.liftVPlus y (t (orbitRep F v)) else 0)) =
      ∑ v : Fin 42, orbitQ F u v * y ⟨v.val + 8, by omega⟩ := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [F.liftVPlus_orb y v (by simp [orbitSet]), F.liftVPlus_orb y v (by simp [orbitSet])]
    have hq_eq : ((if G.Adj (orbitVert F u b) (orbitRep F v) then (1 : ℤ) else 0) +
        (if G.Adj (orbitVert F u b) (t (orbitRep F v)) then 1 else 0)) = orbitQ F u v := by
      have hcard : (G.neighborFinset (orbitVert F u b) ∩ orbitSet F v).card = orbitQNat F u v := by
        cases b
        · rfl
        · exact orbitQNat_t_rep F u v
      rw [orbitQ, ← hcard]
      have hpair : (G.neighborFinset (orbitVert F u b) ∩ orbitSet F v).card =
          (if G.Adj (orbitVert F u b) (orbitRep F v) then 1 else 0) +
          (if G.Adj (orbitVert F u b) (t (orbitRep F v)) then 1 else 0) := by
        rw [Finset.card_eq_sum_ones]
        have hflt' : ∑ _w ∈ G.neighborFinset (orbitVert F u b) ∩ orbitSet F v, (1 : ℕ) =
            ∑ w ∈ orbitSet F v, if G.Adj (orbitVert F u b) w then 1 else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext w
          simp [SimpleGraph.mem_neighborFinset, and_comm]
        rw [hflt', show orbitSet F v = {orbitRep F v, t (orbitRep F v)} from rfl,
          Finset.sum_pair (orbitRep_ne_t F v)]
      rw [hpair]; push_cast; split_ifs <;> norm_num
    calc
      (if G.Adj (orbitVert F u b) (orbitRep F v) then y ⟨v.val + 8, by omega⟩ else 0) +
      (if G.Adj (orbitVert F u b) (t (orbitRep F v)) then y ⟨v.val + 8, by omega⟩ else 0)
          = ((if G.Adj (orbitVert F u b) (orbitRep F v) then (1 : ℤ) else 0) +
             (if G.Adj (orbitVert F u b) (t (orbitRep F v)) then 1 else 0)) *
              y ⟨v.val + 8, by omega⟩ := by split_ifs <;> ring
      _ = orbitQ F u v * y ⟨v.val + 8, by omega⟩ := by rw [hq_eq]
  rw [h0, zero_add, h1, h2]

private lemma InvolutionFrame.liftVPlus_quad (y : Fin 50 → ℤ) :
    ∑ v : V, ∑ w ∈ G.neighborFinset v, F.liftVPlus y v * F.liftVPlus y w = F.vPlusAdjQuad y := by
  have hfac : ∀ v : V, ∑ w ∈ G.neighborFinset v, F.liftVPlus y v * F.liftVPlus y w =
      F.liftVPlus y v * ∑ w ∈ G.neighborFinset v, F.liftVPlus y w :=
    fun v => (Finset.mul_sum ..).symm
  simp_rw [hfac]
  rw [F.sum_univ_p2, InvolutionFrame.vPlusAdjQuad, p2_sum_fin50]
  congr 1
  · congr 1
    · rw [F.liftVPlus_v0, F.liftVPlus_nb_v0]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [F.liftVPlus_edge, F.liftVPlus_edge]
      have hF := congrArg (y ⟨p.val + 1, by omega⟩ * ·) (F.liftVPlus_nb_edge y p false)
      have hT := congrArg (y ⟨p.val + 1, by omega⟩ * ·) (F.liftVPlus_nb_edge y p true)
      rw [mul_left_comm] at hF hT
      linarith
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [F.liftVPlus_orb y u (by simp [orbitSet]), F.liftVPlus_orb y u (by simp [orbitSet])]
    have hF : y ⟨u.val + 8, by omega⟩ * (2 * ∑ w ∈ G.neighborFinset (orbitRep F u), F.liftVPlus y w) =
        y ⟨u.val + 8, by omega⟩ * F.vPlusAdjMul y ⟨u.val + 8, by omega⟩ :=
      congrArg (y ⟨u.val + 8, by omega⟩ * ·) (F.liftVPlus_nb_orb y u false)
    have hT : y ⟨u.val + 8, by omega⟩ * (2 * ∑ w ∈ G.neighborFinset (t (orbitRep F u)), F.liftVPlus y w) =
        y ⟨u.val + 8, by omega⟩ * F.vPlusAdjMul y ⟨u.val + 8, by omega⟩ :=
      congrArg (y ⟨u.val + 8, by omega⟩ * ·) (F.liftVPlus_nb_orb y u true)
    rw [mul_left_comm] at hF hT
    linarith

/-- **Unified `50 × 50` Zero-`√2` `V_+` `M₋` PSD & Global Kernel-Lift (`spec_id = 0`):**
For **ANY** `InvolutionFrame G t` and **ANY** `y : Fin 50 → ℤ`:
1. `0 ≤ yᵀ (27 G - 9 A_+ + d dᵀ) y` (`vPlusMMinusQuad y`);
2. `0 ≤ yᵀ (297 G - 99 A_+ + 11 d dᵀ) y` (`vPlusMMinus99Quad y`, Wave 31 `0x0b` `spec_id = 0`);
3. Vanishing holds **iff** all `50` row equations `((27 G - 9 A_+ + d dᵀ) y)_x = 0` hold globally. -/
theorem p2_vplus_mminus_psd_and_kernel_lift (y : Fin 50 → ℤ) :
    0 ≤ F.vPlusMMinusQuad y ∧
    0 ≤ F.vPlusMMinus99Quad y ∧
    (F.vPlusMMinusQuad y = 0 ↔ ∀ x : Fin 50, F.vPlusMMinusRow y x = 0) := by
  obtain ⟨hpsd, hiff, _⟩ := conway99_mminus_psd_and_kernel_lift_int F.hG (F.liftVPlus y)
  rw [F.liftVPlus_sum, F.liftVPlus_sum_sq, F.liftVPlus_quad] at hpsd hiff
  have hq : 9 * (3 * p2GramQuad y - F.vPlusAdjQuad y) + p2LinearSum y * p2LinearSum y =
      F.vPlusMMinusQuad y := by dsimp only [InvolutionFrame.vPlusMMinusQuad]; ring
  have hq99 : F.vPlusMMinus99Quad y = 11 * F.vPlusMMinusQuad y := by
    dsimp only [InvolutionFrame.vPlusMMinus99Quad, InvolutionFrame.vPlusMMinusQuad]; ring
  rw [hq] at hpsd hiff
  refine ⟨hpsd, by rw [hq99]; linarith, ⟨fun h0 x => ?_, fun hall => ?_⟩⟩
  · have hv := hiff.mp h0
    have hcase : ∀ a : Unit ⊕ Fin 7 ⊕ Fin 42, F.vPlusMMinusRow y (p2IdxEquiv a) = 0 := by
      rintro (⟨⟩ | p | u)
      · have h := hv F.v₀
        rw [F.liftVPlus_v0, F.liftVPlus_nb_v0] at h
        dsimp only [p2IdxEquiv, Equiv.coe_fn_mk, InvolutionFrame.vPlusMMinusRow, p2Weight]
        norm_num; linarith
      · have h := hv (F.edge p false)
        rw [F.liftVPlus_edge] at h
        have hnb := F.liftVPlus_nb_edge y p false
        dsimp only [p2IdxEquiv, Equiv.coe_fn_mk, InvolutionFrame.vPlusMMinusRow, p2Weight]
        have hne : p.val + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        linarith
      · have h := hv (orbitRep F u)
        rw [F.liftVPlus_orb y u (by simp [orbitSet])] at h
        have hnb : 2 * ∑ w ∈ G.neighborFinset (orbitRep F u), F.liftVPlus y w =
            F.vPlusAdjMul y ⟨u.val + 8, by omega⟩ := F.liftVPlus_nb_orb y u false
        dsimp only [p2IdxEquiv, Equiv.coe_fn_mk, InvolutionFrame.vPlusMMinusRow, p2Weight]
        have hne : u.val + 8 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        linarith
    simpa using hcase (p2IdxEquiv.symm x)
  · apply hiff.mpr
    intro v
    have hmem : v = F.v₀ ∨ (∃ p s, v = F.edge p s) ∨ (∃ u b, v = orbitVert F u b) := by
      by_cases hv0 : v = F.v₀
      · exact Or.inl hv0
      · by_cases hvN : v ∈ G.neighborFinset F.v₀
        · rw [F.neighborFinset_v0_eq, Finset.mem_image] at hvN
          obtain ⟨⟨p, s⟩, _, rfl⟩ := hvN
          exact Or.inr (Or.inl ⟨p, s, rfl⟩)
        · have hvg2 : v ∈ gamma2 G F.v₀ := by
            simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and,
              not_or]
            exact ⟨hv0, hvN⟩
          rw [gamma2_eq_biUnion_orbitSet, Finset.mem_biUnion] at hvg2
          obtain ⟨u, _, hvu⟩ := hvg2
          obtain ⟨b, rfl⟩ := (mem_orbitSet_iff F u v).mp hvu
          exact Or.inr (Or.inr ⟨u, b, rfl⟩)
    rcases hmem with rfl | ⟨p, s, rfl⟩ | ⟨u, b, rfl⟩
    · have h0 := hall 0
      dsimp only [InvolutionFrame.vPlusMMinusRow, p2Weight] at h0
      rw [F.liftVPlus_v0, F.liftVPlus_nb_v0]; norm_num at h0; linarith
    · have hp := hall ⟨p.val + 1, by omega⟩
      dsimp only [InvolutionFrame.vPlusMMinusRow, p2Weight] at hp
      have hne : p.val + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at hp
      rw [F.liftVPlus_edge]
      have hnb := F.liftVPlus_nb_edge y p s
      linarith
    · have hu := hall ⟨u.val + 8, by omega⟩
      dsimp only [InvolutionFrame.vPlusMMinusRow, p2Weight] at hu
      have hne : u.val + 8 ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at hu
      rw [F.liftVPlus_orb y u ((mem_orbitSet_iff F u _).mpr ⟨b, rfl⟩)]
      have hnb := F.liftVPlus_nb_orb y u b
      linarith

/-- **Unified `50 × 50` Zero-`√2` `V_+` `M₊` PSD & Global Kernel-Lift (`spec_id = 1`):**
For **ANY** `InvolutionFrame G t` and **ANY** `y : Fin 50 → ℤ`:
1. `0 ≤ yᵀ (44 G + 11 A_+ - 2 d dᵀ) y` (`vPlusMPlusQuad y`);
2. `0 ≤ yᵀ (396 G + 99 A_+ - 18 d dᵀ) y` (`vPlusMPlus99Quad y`, Wave 31 `0x0b` `spec_id = 1`);
3. Vanishing holds **iff** all `50` row equations `((44 G + 11 A_+ - 2 d dᵀ) y)_x = 0` hold globally. -/
theorem p2_vplus_mplus_psd_and_kernel_lift (y : Fin 50 → ℤ) :
    0 ≤ F.vPlusMPlusQuad y ∧
    0 ≤ F.vPlusMPlus99Quad y ∧
    (F.vPlusMPlusQuad y = 0 ↔ ∀ x : Fin 50, F.vPlusMPlusRow y x = 0) := by
  obtain ⟨hpsd, hiff⟩ := conway99_mplus_psd_and_kernel_lift_int F.hG (F.liftVPlus y)
  rw [F.liftVPlus_sum, F.liftVPlus_sum_sq, F.liftVPlus_quad] at hpsd hiff
  have hq : 11 * (4 * p2GramQuad y + F.vPlusAdjQuad y) - 2 * (p2LinearSum y * p2LinearSum y) =
      F.vPlusMPlusQuad y := by dsimp only [InvolutionFrame.vPlusMPlusQuad]; ring
  have hq99 : F.vPlusMPlus99Quad y = 9 * F.vPlusMPlusQuad y := by
    dsimp only [InvolutionFrame.vPlusMPlus99Quad, InvolutionFrame.vPlusMPlusQuad]; ring
  rw [hq] at hpsd hiff
  refine ⟨hpsd, by rw [hq99]; linarith, ⟨fun h0 x => ?_, fun hall => ?_⟩⟩
  · have hv := hiff.mp h0
    have hcase : ∀ a : Unit ⊕ Fin 7 ⊕ Fin 42, F.vPlusMPlusRow y (p2IdxEquiv a) = 0 := by
      rintro (⟨⟩ | p | u)
      · have h := hv F.v₀
        rw [F.liftVPlus_v0, F.liftVPlus_nb_v0] at h
        dsimp only [p2IdxEquiv, Equiv.coe_fn_mk, InvolutionFrame.vPlusMPlusRow, p2Weight]
        norm_num; linarith
      · have h := hv (F.edge p false)
        rw [F.liftVPlus_edge] at h
        have hnb := F.liftVPlus_nb_edge y p false
        dsimp only [p2IdxEquiv, Equiv.coe_fn_mk, InvolutionFrame.vPlusMPlusRow, p2Weight]
        have hne : p.val + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        linarith
      · have h := hv (orbitRep F u)
        rw [F.liftVPlus_orb y u (by simp [orbitSet])] at h
        have hnb : 2 * ∑ w ∈ G.neighborFinset (orbitRep F u), F.liftVPlus y w =
            F.vPlusAdjMul y ⟨u.val + 8, by omega⟩ := F.liftVPlus_nb_orb y u false
        dsimp only [p2IdxEquiv, Equiv.coe_fn_mk, InvolutionFrame.vPlusMPlusRow, p2Weight]
        have hne : u.val + 8 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        linarith
    simpa using hcase (p2IdxEquiv.symm x)
  · apply hiff.mpr
    intro v
    have hmem : v = F.v₀ ∨ (∃ p s, v = F.edge p s) ∨ (∃ u b, v = orbitVert F u b) := by
      by_cases hv0 : v = F.v₀
      · exact Or.inl hv0
      · by_cases hvN : v ∈ G.neighborFinset F.v₀
        · rw [F.neighborFinset_v0_eq, Finset.mem_image] at hvN
          obtain ⟨⟨p, s⟩, _, rfl⟩ := hvN
          exact Or.inr (Or.inl ⟨p, s, rfl⟩)
        · have hvg2 : v ∈ gamma2 G F.v₀ := by
            simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and,
              not_or]
            exact ⟨hv0, hvN⟩
          rw [gamma2_eq_biUnion_orbitSet, Finset.mem_biUnion] at hvg2
          obtain ⟨u, _, hvu⟩ := hvg2
          obtain ⟨b, rfl⟩ := (mem_orbitSet_iff F u v).mp hvu
          exact Or.inr (Or.inr ⟨u, b, rfl⟩)
    rcases hmem with rfl | ⟨p, s, rfl⟩ | ⟨u, b, rfl⟩
    · have h0 := hall 0
      dsimp only [InvolutionFrame.vPlusMPlusRow, p2Weight] at h0
      rw [F.liftVPlus_v0, F.liftVPlus_nb_v0]; norm_num at h0; linarith
    · have hp := hall ⟨p.val + 1, by omega⟩
      dsimp only [InvolutionFrame.vPlusMPlusRow, p2Weight] at hp
      have hne : p.val + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at hp
      rw [F.liftVPlus_edge]
      have hnb := F.liftVPlus_nb_edge y p s
      linarith
    · have hu := hall ⟨u.val + 8, by omega⟩
      dsimp only [InvolutionFrame.vPlusMPlusRow, p2Weight] at hu
      have hne : u.val + 8 ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at hu
      rw [F.liftVPlus_orb y u ((mem_orbitSet_iff F u _).mpr ⟨b, rfl⟩)]
      have hnb := F.liftVPlus_nb_orb y u b
      linarith

/-! #### Antisymmetric `V_-` (`spec_id = 2, 3`) Evaluation & Global PSD / Kernel-Lift -/

private lemma InvolutionFrame.liftVMinus_v0 (y : Fin 50 → ℤ) :
    F.liftVMinus y F.v₀ = 0 := by
  dsimp only [InvolutionFrame.liftVMinus]
  have h1 : ∑ p : Fin 7,
      ((if F.v₀ = F.edge p false then y ⟨p.val + 1, by omega⟩ else 0) -
       (if F.v₀ = F.edge p true then y ⟨p.val + 1, by omega⟩ else 0)) = 0 :=
    Finset.sum_eq_zero fun p _ => by simp [(F.edge_ne_v0 p false).symm, (F.edge_ne_v0 p true).symm]
  have h2 : ∑ u : Fin 42,
      ((if F.v₀ = orbitRep F u then y ⟨u.val + 8, by omega⟩ else 0) -
       (if F.v₀ = t (orbitRep F u) then y ⟨u.val + 8, by omega⟩ else 0)) = 0 :=
    Finset.sum_eq_zero fun u _ => by
      have h1' : F.v₀ ≠ orbitRep F u := fun h => F.v0_notMem_orbitSet u (by simp [orbitSet, h])
      have h2' : F.v₀ ≠ t (orbitRep F u) := fun h => F.v0_notMem_orbitSet u (by simp [orbitSet, h])
      simp [h1', h2']
  rw [h1, h2, add_zero]

private lemma InvolutionFrame.liftVMinus_edge (y : Fin 50 → ℤ) (p : Fin 7) (s : Bool) :
    F.liftVMinus y (F.edge p s) = (if s then -1 else 1) * y ⟨p.val + 1, by omega⟩ := by
  dsimp only [InvolutionFrame.liftVMinus]
  have h1 : ∑ q : Fin 7,
      ((if F.edge p s = F.edge q false then y ⟨q.val + 1, by omega⟩ else 0) -
       (if F.edge p s = F.edge q true then y ⟨q.val + 1, by omega⟩ else 0)) =
      (if s then -1 else 1) * y ⟨p.val + 1, by omega⟩ := by
    rw [Finset.sum_eq_single p]
    · cases s
      · have hne : F.edge p false ≠ F.edge p true := F.edge_ne_of_ne (by simp)
        simp [hne]
      · have hne : F.edge p true ≠ F.edge p false := F.edge_ne_of_ne (by simp)
        simp [hne]
    · intro q _ hqp
      have hF : F.edge p s ≠ F.edge q false := F.edge_ne_of_ne (fun h => hqp (Prod.mk.inj h).1.symm)
      have hT : F.edge p s ≠ F.edge q true := F.edge_ne_of_ne (fun h => hqp (Prod.mk.inj h).1.symm)
      simp [hF, hT]
    · intro hp; exact (hp (Finset.mem_univ _)).elim
  have h2 : ∑ u : Fin 42,
      ((if F.edge p s = orbitRep F u then y ⟨u.val + 8, by omega⟩ else 0) -
       (if F.edge p s = t (orbitRep F u) then y ⟨u.val + 8, by omega⟩ else 0)) = 0 :=
    Finset.sum_eq_zero fun u _ => by
      have h1' : F.edge p s ≠ orbitRep F u := fun h => F.edge_notMem_orbitSet p s u (by simp [orbitSet, h])
      have h2' : F.edge p s ≠ t (orbitRep F u) := fun h => F.edge_notMem_orbitSet p s u (by simp [orbitSet, h])
      simp [h1', h2']
  rw [h1, h2, add_zero]

private lemma InvolutionFrame.liftVMinus_orbVert (y : Fin 50 → ℤ) (u : Fin 42) (b : Bool) :
    F.liftVMinus y (orbitVert F u b) = (if b then -1 else 1) * y ⟨u.val + 8, by omega⟩ := by
  have hx : orbitVert F u b ∈ orbitSet F u := (mem_orbitSet_iff F u _).mpr ⟨b, rfl⟩
  obtain ⟨_, hneed⟩ := F.orbitSet_ne_v0_and_edge u hx
  dsimp only [InvolutionFrame.liftVMinus]
  have h1 : ∑ p : Fin 7,
      ((if orbitVert F u b = F.edge p false then y ⟨p.val + 1, by omega⟩ else 0) -
       (if orbitVert F u b = F.edge p true then y ⟨p.val + 1, by omega⟩ else 0)) = 0 :=
    Finset.sum_eq_zero fun p _ => by simp [hneed p false, hneed p true]
  have h2 : ∑ v : Fin 42,
      ((if orbitVert F u b = orbitRep F v then y ⟨v.val + 8, by omega⟩ else 0) -
       (if orbitVert F u b = t (orbitRep F v) then y ⟨v.val + 8, by omega⟩ else 0)) =
      (if b then -1 else 1) * y ⟨u.val + 8, by omega⟩ := by
    rw [Finset.sum_eq_single u]
    · cases b
      · simp [orbitVert, orbitRep_ne_t F u]
      · simp [orbitVert, (orbitRep_ne_t F u).symm]
    · intro v _ hvu
      have hnot : orbitVert F u b ∉ orbitSet F v :=
        Finset.disjoint_left.mp (orbitSet_pairwiseDisjoint F
          (Finset.mem_coe.mpr (Finset.mem_univ u))
          (Finset.mem_coe.mpr (Finset.mem_univ v)) hvu.symm) hx
      have h1' : orbitVert F u b ≠ orbitRep F v := fun h => hnot (by simp [orbitSet, h])
      have h2' : orbitVert F u b ≠ t (orbitRep F v) := fun h => hnot (by simp [orbitSet, h])
      simp [h1', h2']
    · intro hu; exact (hu (Finset.mem_univ _)).elim
  rw [h1, zero_add, h2]

private lemma InvolutionFrame.liftVMinus_sum (y : Fin 50 → ℤ) :
    ∑ v : V, F.liftVMinus y v = 0 := by
  rw [F.sum_univ_p2, F.liftVMinus_v0]
  have h1 : ∑ p : Fin 7, (F.liftVMinus y (F.edge p false) + F.liftVMinus y (F.edge p true)) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [F.liftVMinus_edge, F.liftVMinus_edge]; norm_num
  have h2 : ∑ u : Fin 42, (F.liftVMinus y (orbitRep F u) + F.liftVMinus y (t (orbitRep F u))) = 0 :=
    Finset.sum_eq_zero fun u _ => by
      have hF := F.liftVMinus_orbVert y u false
      have hT := F.liftVMinus_orbVert y u true
      simp only [orbitVert, Bool.false_eq_true, ↓reduceIte] at hF hT
      linarith
  rw [h1, h2]; norm_num

private lemma InvolutionFrame.liftVMinus_sum_sq (y : Fin 50 → ℤ) :
    ∑ v : V, F.liftVMinus y v * F.liftVMinus y v = p2VMinusGramQuad y := by
  rw [F.sum_univ_p2, p2VMinusGramQuad, p2_sum_fin50, F.liftVMinus_v0]
  have h0 : p2VMinusWeight 0 * (y 0 * y 0) = 0 := by simp [p2VMinusWeight]
  have h1 : ∑ p : Fin 7, (F.liftVMinus y (F.edge p false) * F.liftVMinus y (F.edge p false) +
        F.liftVMinus y (F.edge p true) * F.liftVMinus y (F.edge p true)) =
      ∑ p : Fin 7, p2VMinusWeight ⟨p.val + 1, by omega⟩ * (y ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩) :=
    Finset.sum_congr rfl fun p _ => by
      rw [F.liftVMinus_edge, F.liftVMinus_edge]
      have hne : p.val + 1 ≠ 0 := by omega
      simp only [p2VMinusWeight, hne, ↓reduceIte, Bool.false_eq_true]; ring
  have h2 : ∑ u : Fin 42, (F.liftVMinus y (orbitRep F u) * F.liftVMinus y (orbitRep F u) +
        F.liftVMinus y (t (orbitRep F u)) * F.liftVMinus y (t (orbitRep F u))) =
      ∑ u : Fin 42, p2VMinusWeight ⟨u.val + 8, by omega⟩ * (y ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩) :=
    Finset.sum_congr rfl fun u _ => by
      have hF := F.liftVMinus_orbVert y u false
      have hT := F.liftVMinus_orbVert y u true
      simp only [orbitVert, Bool.false_eq_true, ↓reduceIte] at hF hT
      have hne : u.val + 8 ≠ 0 := by omega
      rw [hF, hT]; simp only [p2VMinusWeight, hne, ↓reduceIte]; ring
  rw [h0, zero_mul, h1, h2]

private lemma InvolutionFrame.vMinusAdjMul_0 (y : Fin 50 → ℤ) :
    F.vMinusAdjMul y 0 = 0 := by
  rw [InvolutionFrame.vMinusAdjMul, p2_sum_fin50]
  have hsym0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  have h0 : F.vMinusAdj 0 0 * y 0 = 0 := by simp [InvolutionFrame.vMinusAdj, hsym0]
  have h1 : ∑ p : Fin 7, F.vMinusAdj 0 ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun p _ => by
      have hsymp : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
      simp [InvolutionFrame.vMinusAdj, hsym0, hsymp]
  have h2 : ∑ u : Fin 42, F.vMinusAdj 0 ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun u _ => by
      have hsymu : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
      simp [InvolutionFrame.vMinusAdj, hsym0, hsymu]
  rw [h0, h1, h2]; norm_num

private lemma InvolutionFrame.vMinusAdjMul_edge (y : Fin 50 → ℤ) (p : Fin 7) :
    F.vMinusAdjMul y ⟨p.val + 1, by omega⟩ =
      2 * (-y ⟨p.val + 1, by omega⟩ +
        ∑ u : Fin 42, p2G1MinusSign p u * y ⟨u.val + 8, by omega⟩) := by
  rw [InvolutionFrame.vMinusAdjMul, p2_sum_fin50]
  have hsym0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  have hsymp : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
  have h0 : F.vMinusAdj ⟨p.val + 1, by omega⟩ 0 * y 0 = 0 := by
    simp [InvolutionFrame.vMinusAdj, hsymp, hsym0]
  have h1 : ∑ q : Fin 7, F.vMinusAdj ⟨p.val + 1, by omega⟩ ⟨q.val + 1, by omega⟩ * y ⟨q.val + 1, by omega⟩ =
      -2 * y ⟨p.val + 1, by omega⟩ := by
    rw [Finset.sum_eq_single p]
    · simp [InvolutionFrame.vMinusAdj, hsymp]
    · intro q _ hqp
      have hsymq : p2IdxEquiv.symm ⟨q.val + 1, by omega⟩ = Sum.inr (Sum.inl q) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl q))
      simp [InvolutionFrame.vMinusAdj, hsymp, hsymq, hqp.symm]
    · intro hp; exact (hp (Finset.mem_univ _)).elim
  have h2 : ∑ u : Fin 42, F.vMinusAdj ⟨p.val + 1, by omega⟩ ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩ =
      2 * ∑ u : Fin 42, p2G1MinusSign p u * y ⟨u.val + 8, by omega⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsymu : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
    simp only [InvolutionFrame.vMinusAdj, hsymp, hsymu]; ring
  rw [h0, zero_add, h1, h2]; ring

private lemma InvolutionFrame.vMinusAdjMul_orb (y : Fin 50 → ℤ) (u : Fin 42) :
    F.vMinusAdjMul y ⟨u.val + 8, by omega⟩ =
      2 * ((y ⟨(orbitI u).val + 1, by omega⟩ +
            (if orbitSide u then -1 else 1) * y ⟨(orbitJ u).val + 1, by omega⟩) +
        ∑ v : Fin 42, orbitDiff F u v * y ⟨v.val + 8, by omega⟩) := by
  rw [InvolutionFrame.vMinusAdjMul, p2_sum_fin50]
  have hsym0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  have hsymu : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
  have h0 : F.vMinusAdj ⟨u.val + 8, by omega⟩ 0 * y 0 = 0 := by
    simp [InvolutionFrame.vMinusAdj, hsymu, hsym0]
  have h1 : ∑ p : Fin 7, F.vMinusAdj ⟨u.val + 8, by omega⟩ ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ =
      2 * (y ⟨(orbitI u).val + 1, by omega⟩ +
        (if orbitSide u then -1 else 1) * y ⟨(orbitJ u).val + 1, by omega⟩) := by
    have hpt : ∀ p : Fin 7,
        F.vMinusAdj ⟨u.val + 8, by omega⟩ ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ =
          (if p = orbitI u then 2 * y ⟨p.val + 1, by omega⟩ else 0) +
          (if p = orbitJ u then 2 * (if orbitSide u then -1 else 1) * y ⟨p.val + 1, by omega⟩ else 0) := by
      intro p
      have hsymp : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
      simp only [InvolutionFrame.vMinusAdj, hsymu, hsymp, p2G1MinusSign]
      by_cases hi : p = orbitI u
      · have hj : p ≠ orbitJ u := hi ▸ orbitI_ne_orbitJ u
        rw [ite_eq_left hi.symm, ite_eq_left hi, ite_eq_right hj]; ring
      · by_cases hj : p = orbitJ u
        · have hi' : orbitI u ≠ p := fun h => hi h.symm
          rw [ite_eq_right hi', ite_eq_left hj.symm, ite_eq_right hi, ite_eq_left hj]; ring
        · have hi' : orbitI u ≠ p := fun h => hi h.symm
          have hj' : orbitJ u ≠ p := fun h => hj h.symm
          rw [ite_eq_right hi', ite_eq_right hj', ite_eq_right hi, ite_eq_right hj]; ring
    rw [Finset.sum_congr rfl (fun p _ => hpt p), Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]; ring
  have h2 : ∑ v : Fin 42, F.vMinusAdj ⟨u.val + 8, by omega⟩ ⟨v.val + 8, by omega⟩ * y ⟨v.val + 8, by omega⟩ =
      2 * ∑ v : Fin 42, orbitDiff F u v * y ⟨v.val + 8, by omega⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsymv : p2IdxEquiv.symm ⟨v.val + 8, by omega⟩ = Sum.inr (Sum.inr v) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr v))
    simp only [InvolutionFrame.vMinusAdj, hsymu, hsymv]; ring
  rw [h0, zero_add, h1, h2]; ring

private lemma InvolutionFrame.liftVMinus_nb_v0 (y : Fin 50 → ℤ) :
    ∑ w ∈ G.neighborFinset F.v₀, F.liftVMinus y w = 0 := by
  have hflt : ∑ w ∈ G.neighborFinset F.v₀, F.liftVMinus y w =
      ∑ w : V, if G.Adj F.v₀ w then F.liftVMinus y w else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hflt, F.sum_univ_p2]
  have h0 : (if G.Adj F.v₀ F.v₀ then F.liftVMinus y F.v₀ else 0) = 0 := by simp
  have h1 : ∑ p : Fin 7,
      ((if G.Adj F.v₀ (F.edge p false) then F.liftVMinus y (F.edge p false) else 0) +
       (if G.Adj F.v₀ (F.edge p true) then F.liftVMinus y (F.edge p true) else 0)) = 0 :=
    Finset.sum_eq_zero fun p _ => by
      simp [F.edge_adj p false, F.edge_adj p true, F.liftVMinus_edge]
  have h2 : ∑ u : Fin 42,
      ((if G.Adj F.v₀ (orbitRep F u) then F.liftVMinus y (orbitRep F u) else 0) +
       (if G.Adj F.v₀ (t (orbitRep F u)) then F.liftVMinus y (t (orbitRep F u)) else 0)) = 0 :=
    Finset.sum_eq_zero fun u _ => by
      have hn1 : ¬ G.Adj F.v₀ (orbitRep F u) := by
        have hm := orbitRep_mem_gamma2 F u
        simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset, true_and] at hm
        exact fun h => hm (Or.inr h)
      have hn2 : ¬ G.Adj F.v₀ (t (orbitRep F u)) := by
        have hm := orbitVert_mem_gamma2 F u true
        simp only [orbitVert, ↓reduceIte, gamma2, Finset.mem_sdiff, Finset.mem_univ,
          Finset.mem_insert, SimpleGraph.mem_neighborFinset, true_and] at hm
        exact fun h => hm (Or.inr h)
      simp [hn1, hn2]
  rw [h0, h1, h2]; norm_num

private lemma InvolutionFrame.liftVMinus_nb_edge (y : Fin 50 → ℤ) (p : Fin 7) (s : Bool) :
    2 * ∑ w ∈ G.neighborFinset (F.edge p s), F.liftVMinus y w =
      (if s then -1 else 1) * F.vMinusAdjMul y ⟨p.val + 1, by omega⟩ := by
  have hflt : ∑ w ∈ G.neighborFinset (F.edge p s), F.liftVMinus y w =
      ∑ w : V, if G.Adj (F.edge p s) w then F.liftVMinus y w else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hflt, F.sum_univ_p2, F.vMinusAdjMul_edge]
  have h0 : (if G.Adj (F.edge p s) F.v₀ then F.liftVMinus y F.v₀ else 0) = 0 := by
    simp [F.liftVMinus_v0]
  have h1 : ∑ q : Fin 7,
      ((if G.Adj (F.edge p s) (F.edge q false) then F.liftVMinus y (F.edge q false) else 0) +
       (if G.Adj (F.edge p s) (F.edge q true) then F.liftVMinus y (F.edge q true) else 0)) =
      (if s then -1 else 1) * (-y ⟨p.val + 1, by omega⟩) := by
    rw [Finset.sum_eq_single p]
    · have hft : G.Adj (F.edge p false) (F.edge p true) := F.edge_adj_edge_same p false
      cases s
      · simp [hft, F.liftVMinus_edge]
      · simp [hft.symm, F.liftVMinus_edge]
    · intro q _ hqp
      simp [F.edge_not_adj_of_ne (Ne.symm hqp) s false, F.edge_not_adj_of_ne (Ne.symm hqp) s true]
    · intro hp; exact (hp (Finset.mem_univ _)).elim
  have h2 : ∑ u : Fin 42,
      ((if G.Adj (F.edge p s) (orbitRep F u) then F.liftVMinus y (orbitRep F u) else 0) +
       (if G.Adj (F.edge p s) (t (orbitRep F u)) then F.liftVMinus y (t (orbitRep F u)) else 0)) =
      (if s then -1 else 1) * ∑ u : Fin 42, p2G1MinusSign p u * y ⟨u.val + 8, by omega⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hF := F.liftVMinus_orbVert y u false
    have hT := F.liftVMinus_orbVert y u true
    simp only [orbitVert, Bool.false_eq_true, ↓reduceIte] at hF hT
    rw [hF, hT]
    have haF : G.Adj (F.edge p s) (orbitRep F u) ↔
        (p = orbitI u ∧ s = false) ∨ (p = orbitJ u ∧ s = orbitSide u) := by
      simpa [orbitVert] using F.edge_adj_orbitVert_iff p s u false
    have haT : G.Adj (F.edge p s) (t (orbitRep F u)) ↔
        (p = orbitI u ∧ s = true) ∨ (p = orbitJ u ∧ s = !orbitSide u) := by
      simpa [orbitVert] using F.edge_adj_orbitVert_iff p s u true
    dsimp only [p2G1MinusSign]
    by_cases hpi : p = orbitI u
    · rw [ite_eq_left hpi.symm]; simp only [haF, haT]
      cases s <;> simp [hpi, orbitI_ne_orbitJ u]
    · by_cases hpj : p = orbitJ u
      · have hpi' : orbitI u ≠ p := fun h => hpi h.symm
        rw [ite_eq_right hpi', ite_eq_left hpj.symm]; simp only [haF, haT]
        cases s <;> cases orbitSide u <;> simp [hpj, (orbitI_ne_orbitJ u).symm]
      · have hpi' : orbitI u ≠ p := fun h => hpi h.symm
        have hpj' : orbitJ u ≠ p := fun h => hpj h.symm
        rw [ite_eq_right hpi', ite_eq_right hpj']; simp only [haF, haT]
        simp [hpi, hpj]
  rw [h0, zero_add, h1, h2]; ring

private lemma InvolutionFrame.liftVMinus_nb_orb (y : Fin 50 → ℤ) (u : Fin 42) (b : Bool) :
    2 * ∑ w ∈ G.neighborFinset (orbitVert F u b), F.liftVMinus y w =
      (if b then -1 else 1) * F.vMinusAdjMul y ⟨u.val + 8, by omega⟩ := by
  have hflt : ∑ w ∈ G.neighborFinset (orbitVert F u b), F.liftVMinus y w =
      ∑ w : V, if G.Adj (orbitVert F u b) w then F.liftVMinus y w else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hflt, F.sum_univ_p2, F.vMinusAdjMul_orb]
  have h0 : (if G.Adj (orbitVert F u b) F.v₀ then F.liftVMinus y F.v₀ else 0) = 0 := by
    simp [F.liftVMinus_v0]
  have h1 : ∑ p : Fin 7,
      ((if G.Adj (orbitVert F u b) (F.edge p false) then F.liftVMinus y (F.edge p false) else 0) +
       (if G.Adj (orbitVert F u b) (F.edge p true) then F.liftVMinus y (F.edge p true) else 0)) =
      (if b then -1 else 1) *
        (y ⟨(orbitI u).val + 1, by omega⟩ +
         (if orbitSide u then -1 else 1) * y ⟨(orbitJ u).val + 1, by omega⟩) := by
    have hpt : ∀ p : Fin 7,
        ((if G.Adj (orbitVert F u b) (F.edge p false) then F.liftVMinus y (F.edge p false) else 0) +
         (if G.Adj (orbitVert F u b) (F.edge p true) then F.liftVMinus y (F.edge p true) else 0)) =
        (if p = orbitI u then (if b then -1 else 1) * y ⟨p.val + 1, by omega⟩ else 0) +
        (if p = orbitJ u then (if b then -1 else 1) * (if orbitSide u then -1 else 1) *
            y ⟨p.val + 1, by omega⟩ else 0) := by
      intro p
      rw [F.liftVMinus_edge, F.liftVMinus_edge]
      have haF : G.Adj (orbitVert F u b) (F.edge p false) ↔
          (p = orbitI u ∧ false = b) ∨ (p = orbitJ u ∧ false = xor b (orbitSide u)) := by
        rw [G.adj_comm]; exact F.edge_adj_orbitVert_iff p false u b
      have haT : G.Adj (orbitVert F u b) (F.edge p true) ↔
          (p = orbitI u ∧ true = b) ∨ (p = orbitJ u ∧ true = xor b (orbitSide u)) := by
        rw [G.adj_comm]; exact F.edge_adj_orbitVert_iff p true u b
      by_cases hpi : p = orbitI u
      · simp only [haF, haT]
        cases b <;> simp [hpi, orbitI_ne_orbitJ u]
      · by_cases hpj : p = orbitJ u
        · simp only [haF, haT]
          cases b <;> cases orbitSide u <;> simp [hpj, (orbitI_ne_orbitJ u).symm]
        · simp only [haF, haT]
          simp [hpi, hpj]
    rw [Finset.sum_congr rfl (fun p _ => hpt p), Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]; ring
  have h2 : ∑ v : Fin 42,
      ((if G.Adj (orbitVert F u b) (orbitRep F v) then F.liftVMinus y (orbitRep F v) else 0) +
       (if G.Adj (orbitVert F u b) (t (orbitRep F v)) then F.liftVMinus y (t (orbitRep F v)) else 0)) =
      (if b then -1 else 1) * ∑ v : Fin 42, orbitDiff F u v * y ⟨v.val + 8, by omega⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hF := F.liftVMinus_orbVert y v false
    have hT := F.liftVMinus_orbVert y v true
    simp only [orbitVert, Bool.false_eq_true, ↓reduceIte] at hF hT
    rw [hF, hT]
    dsimp only [orbitDiff, orbitSame, orbitOpp]
    cases b
    · simp only [orbitVert, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring
    · simp only [orbitVert, ↓reduceIte]
      have ha1 : G.Adj (t (orbitRep F u)) (orbitRep F v) ↔ G.Adj (orbitRep F u) (t (orbitRep F v)) := by
        rw [← t.map_rel_iff, F.ht2]
      have ha2 : G.Adj (t (orbitRep F u)) (t (orbitRep F v)) ↔ G.Adj (orbitRep F u) (orbitRep F v) :=
        t.map_rel_iff
      by_cases h1' : G.Adj (orbitRep F u) (orbitRep F v) <;>
        by_cases h2' : G.Adj (orbitRep F u) (t (orbitRep F v)) <;>
        simp [ha1, ha2, h1', h2']
  rw [h0, zero_add, h1, h2]; ring

private lemma InvolutionFrame.liftVMinus_quad (y : Fin 50 → ℤ) :
    ∑ v : V, ∑ w ∈ G.neighborFinset v, F.liftVMinus y v * F.liftVMinus y w = F.vMinusAdjQuad y := by
  have hfac : ∀ v : V, ∑ w ∈ G.neighborFinset v, F.liftVMinus y v * F.liftVMinus y w =
      F.liftVMinus y v * ∑ w ∈ G.neighborFinset v, F.liftVMinus y w :=
    fun v => (Finset.mul_sum ..).symm
  simp_rw [hfac]
  rw [F.sum_univ_p2, InvolutionFrame.vMinusAdjQuad, p2_sum_fin50]
  congr 1
  · congr 1
    · rw [F.liftVMinus_v0, F.vMinusAdjMul_0, zero_mul, mul_zero]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [F.liftVMinus_edge, F.liftVMinus_edge]
      have hF := congrArg (y ⟨p.val + 1, by omega⟩ * ·) (F.liftVMinus_nb_edge y p false)
      have hT := congrArg (y ⟨p.val + 1, by omega⟩ * ·) (F.liftVMinus_nb_edge y p true)
      simp only [Bool.false_eq_true, ↓reduceIte] at hF hT ⊢
      rw [mul_left_comm] at hF hT
      linarith
  · refine Finset.sum_congr rfl fun u _ => ?_
    have hF0 : F.liftVMinus y (orbitRep F u) = y ⟨u.val + 8, by omega⟩ := by
      simpa [orbitVert] using F.liftVMinus_orbVert y u false
    have hT0 : F.liftVMinus y (t (orbitRep F u)) = -y ⟨u.val + 8, by omega⟩ := by
      simpa [orbitVert] using F.liftVMinus_orbVert y u true
    have hF_raw : 2 * ∑ w ∈ G.neighborFinset (orbitRep F u), F.liftVMinus y w =
        F.vMinusAdjMul y ⟨u.val + 8, by omega⟩ := by
      have h : 2 * ∑ w ∈ G.neighborFinset (orbitRep F u), F.liftVMinus y w =
          (if false = true then -1 else 1) * F.vMinusAdjMul y ⟨u.val + 8, by omega⟩ :=
        F.liftVMinus_nb_orb y u false
      simpa using h
    have hT_raw : 2 * ∑ w ∈ G.neighborFinset (t (orbitRep F u)), F.liftVMinus y w =
        -F.vMinusAdjMul y ⟨u.val + 8, by omega⟩ := by
      have h : 2 * ∑ w ∈ G.neighborFinset (t (orbitRep F u)), F.liftVMinus y w =
          (if true = true then -1 else 1) * F.vMinusAdjMul y ⟨u.val + 8, by omega⟩ :=
        F.liftVMinus_nb_orb y u true
      simpa using h
    have hF := congrArg (y ⟨u.val + 8, by omega⟩ * ·) hF_raw
    have hT := congrArg (y ⟨u.val + 8, by omega⟩ * ·) hT_raw
    rw [mul_left_comm] at hF hT
    rw [mul_neg] at hT
    rw [hF0, hT0, neg_mul]
    linarith

/-- **Unified `50 × 50` Zero-`√2` `V_-` PSD & Global Kernel-Lifts (`spec_id = 2, 3`):**
For **ANY** `InvolutionFrame G t` and **ANY** `y : Fin 50 → ℤ`:
1. Exact `3 G₀ - A_- ⪰ 0` (`vMinusMMinusExactQuad y ≥ 0`) and Wave 31 `0x0b` `spec_id = 2`
   `3 G - A_- ⪰ 0` (`vMinusMMinusQuad y = vMinusMMinusExactQuad y + 3 (y 0)² ≥ 0`);
2. Exact `4 G₀ + A_- ⪰ 0` (`vMinusMPlusExactQuad y ≥ 0`) and Wave 31 `0x0b` `spec_id = 3`
   `4 G + A_- ⪰ 0` (`vMinusMPlusQuad y = vMinusMPlusExactQuad y + 4 (y 0)² ≥ 0`);
3. Exact global kernel-lifts for both `3 G₀ - A_-` and `4 G₀ + A_-` on all `50` coordinates. -/
theorem p2_vminus_psd_and_kernel_lift (y : Fin 50 → ℤ) :
    0 ≤ F.vMinusMMinusExactQuad y ∧
    0 ≤ F.vMinusMMinusQuad y ∧
    0 ≤ F.vMinusMPlusExactQuad y ∧
    0 ≤ F.vMinusMPlusQuad y ∧
    (F.vMinusMMinusExactQuad y = 0 ↔ ∀ x : Fin 50, F.vMinusMMinusRow y x = 0) ∧
    (F.vMinusMPlusExactQuad y = 0 ↔ ∀ x : Fin 50, F.vMinusMPlusRow y x = 0) := by
  have hgram_diff : p2GramQuad y = p2VMinusGramQuad y + y 0 * y 0 := by
    rw [p2GramQuad, p2VMinusGramQuad, p2_sum_fin50, p2_sum_fin50]
    have h0a : p2Weight 0 * (y 0 * y 0) = y 0 * y 0 := by simp [p2Weight]
    have h0b : p2VMinusWeight 0 * (y 0 * y 0) = 0 := by simp [p2VMinusWeight]
    have h1 : ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ * (y ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩) =
        ∑ p : Fin 7, p2VMinusWeight ⟨p.val + 1, by omega⟩ * (y ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩) :=
      Finset.sum_congr rfl fun p _ => by
        simp [p2Weight, p2VMinusWeight]
    have h2 : ∑ u : Fin 42, p2Weight ⟨u.val + 8, by omega⟩ * (y ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩) =
        ∑ u : Fin 42, p2VMinusWeight ⟨u.val + 8, by omega⟩ * (y ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩) :=
      Finset.sum_congr rfl fun u _ => by
        simp [p2Weight, p2VMinusWeight]
    rw [h0a, h0b, h1, h2]; ring
  obtain ⟨hpsdM, hiffM, _⟩ := conway99_mminus_psd_and_kernel_lift_int F.hG (F.liftVMinus y)
  obtain ⟨hpsdP, hiffP⟩ := conway99_mplus_psd_and_kernel_lift_int F.hG (F.liftVMinus y)
  rw [F.liftVMinus_sum, F.liftVMinus_sum_sq, F.liftVMinus_quad] at hpsdM hiffM hpsdP hiffP
  have hM_nn : 0 ≤ F.vMinusMMinusExactQuad y := by
    dsimp only [InvolutionFrame.vMinusMMinusExactQuad]; linarith
  have hP_nn : 0 ≤ F.vMinusMPlusExactQuad y := by
    dsimp only [InvolutionFrame.vMinusMPlusExactQuad]; linarith
  have hsq : 0 ≤ y 0 * y 0 := mul_self_nonneg (y 0)
  have hM_pad : 0 ≤ F.vMinusMMinusQuad y := by
    dsimp only [InvolutionFrame.vMinusMMinusQuad]; rw [hgram_diff]
    dsimp only [InvolutionFrame.vMinusMMinusExactQuad] at hM_nn; linarith
  have hP_pad : 0 ≤ F.vMinusMPlusQuad y := by
    dsimp only [InvolutionFrame.vMinusMPlusQuad]; rw [hgram_diff]
    dsimp only [InvolutionFrame.vMinusMPlusExactQuad] at hP_nn; linarith
  have hmem_v : ∀ v : V, v = F.v₀ ∨ (∃ p s, v = F.edge p s) ∨ (∃ u b, v = orbitVert F u b) := by
    intro v
    by_cases hv0 : v = F.v₀
    · exact Or.inl hv0
    · by_cases hvN : v ∈ G.neighborFinset F.v₀
      · rw [F.neighborFinset_v0_eq, Finset.mem_image] at hvN
        obtain ⟨⟨p, s⟩, _, rfl⟩ := hvN; exact Or.inr (Or.inl ⟨p, s, rfl⟩)
      · have hvg2 : v ∈ gamma2 G F.v₀ := by
          simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or]
          exact ⟨hv0, hvN⟩
        rw [gamma2_eq_biUnion_orbitSet, Finset.mem_biUnion] at hvg2
        obtain ⟨u, _, hvu⟩ := hvg2
        obtain ⟨b, rfl⟩ := (mem_orbitSet_iff F u v).mp hvu
        exact Or.inr (Or.inr ⟨u, b, rfl⟩)
  refine ⟨hM_nn, hM_pad, hP_nn, hP_pad, ⟨fun h0 x => ?_, fun hall => ?_⟩, ⟨fun h0 x => ?_, fun hall => ?_⟩⟩
  · have hv := hiffM.mp (by dsimp only [InvolutionFrame.vMinusMMinusExactQuad] at h0; linarith)
    have hcase : ∀ a : Unit ⊕ Fin 7 ⊕ Fin 42, F.vMinusMMinusRow y (p2IdxEquiv a) = 0 := by
      rintro (⟨⟩ | p | u)
      · simp [p2IdxEquiv, InvolutionFrame.vMinusMMinusRow, p2VMinusWeight, F.vMinusAdjMul_0]
      · have h := hv (F.edge p false)
        rw [F.liftVMinus_edge] at h
        have hnb := F.liftVMinus_nb_edge y p false
        dsimp only [p2IdxEquiv, Equiv.coe_fn_mk, InvolutionFrame.vMinusMMinusRow, p2VMinusWeight]
        have hne : p.val + 1 ≠ 0 := by omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h hnb ⊢; linarith
      · have h := hv (orbitVert F u false)
        rw [F.liftVMinus_orbVert] at h
        have hnb := F.liftVMinus_nb_orb y u false
        dsimp only [p2IdxEquiv, Equiv.coe_fn_mk, InvolutionFrame.vMinusMMinusRow, p2VMinusWeight]
        have hne : u.val + 8 ≠ 0 := by omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h hnb ⊢; linarith
    simpa using hcase (p2IdxEquiv.symm x)
  · have h9 : 9 * (3 * p2VMinusGramQuad y - F.vMinusAdjQuad y) + 0 * 0 = 0 := by
      apply hiffM.mpr
      intro v
      rcases hmem_v v with rfl | ⟨p, s, rfl⟩ | ⟨u, b, rfl⟩
      · rw [F.liftVMinus_v0, F.liftVMinus_nb_v0]; norm_num
      · have hp := hall ⟨p.val + 1, by omega⟩
        dsimp only [InvolutionFrame.vMinusMMinusRow, p2VMinusWeight] at hp
        have hne : p.val + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte] at hp
        rw [F.liftVMinus_edge]
        have hnb := F.liftVMinus_nb_edge y p s
        cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnb ⊢ <;> linarith
      · have hu := hall ⟨u.val + 8, by omega⟩
        dsimp only [InvolutionFrame.vMinusMMinusRow, p2VMinusWeight] at hu
        have hne : u.val + 8 ≠ 0 := by omega
        simp only [hne, ↓reduceIte] at hu
        rw [F.liftVMinus_orbVert]
        have hnb := F.liftVMinus_nb_orb y u b
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnb ⊢ <;> linarith
    dsimp only [InvolutionFrame.vMinusMMinusExactQuad]; linarith
  · have hv := hiffP.mp (by dsimp only [InvolutionFrame.vMinusMPlusExactQuad] at h0; linarith)
    have hcase : ∀ a : Unit ⊕ Fin 7 ⊕ Fin 42, F.vMinusMPlusRow y (p2IdxEquiv a) = 0 := by
      rintro (⟨⟩ | p | u)
      · simp [p2IdxEquiv, InvolutionFrame.vMinusMPlusRow, p2VMinusWeight, F.vMinusAdjMul_0]
      · have h := hv (F.edge p false)
        rw [F.liftVMinus_edge] at h
        have hnb := F.liftVMinus_nb_edge y p false
        dsimp only [p2IdxEquiv, Equiv.coe_fn_mk, InvolutionFrame.vMinusMPlusRow, p2VMinusWeight]
        have hne : p.val + 1 ≠ 0 := by omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h hnb ⊢; linarith
      · have h := hv (orbitVert F u false)
        rw [F.liftVMinus_orbVert] at h
        have hnb := F.liftVMinus_nb_orb y u false
        dsimp only [p2IdxEquiv, Equiv.coe_fn_mk, InvolutionFrame.vMinusMPlusRow, p2VMinusWeight]
        have hne : u.val + 8 ≠ 0 := by omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h hnb ⊢; linarith
    simpa using hcase (p2IdxEquiv.symm x)
  · have h11 : 11 * (4 * p2VMinusGramQuad y + F.vMinusAdjQuad y) - 2 * (0 * 0) = 0 := by
      apply hiffP.mpr
      intro v
      rcases hmem_v v with rfl | ⟨p, s, rfl⟩ | ⟨u, b, rfl⟩
      · rw [F.liftVMinus_v0, F.liftVMinus_nb_v0]; norm_num
      · have hp := hall ⟨p.val + 1, by omega⟩
        dsimp only [InvolutionFrame.vMinusMPlusRow, p2VMinusWeight] at hp
        have hne : p.val + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte] at hp
        rw [F.liftVMinus_edge]
        have hnb := F.liftVMinus_nb_edge y p s
        cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnb ⊢ <;> linarith
      · have hu := hall ⟨u.val + 8, by omega⟩
        dsimp only [InvolutionFrame.vMinusMPlusRow, p2VMinusWeight] at hu
        have hne : u.val + 8 ≠ 0 := by omega
        simp only [hne, ↓reduceIte] at hu
        rw [F.liftVMinus_orbVert]
        have hnb := F.liftVMinus_nb_orb y u b
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnb ⊢ <;> linarith
    dsimp only [InvolutionFrame.vMinusMPlusExactQuad]; linarith

end FrameQuotient50

/-! ### Section 2: `z_{v₀}, w_{v₀}` Global `50`-Coord Kernels, Exact `8 × 8` Nullity `= 1`, & `7 × 7` Positivity Gap -/

section V0KernelAndBlock8

/-- Universal `M₋` closed-neighborhood kernel vector `z_{v₀} = (4, 1⁷, 0⁴²)` on `Fin 50`. -/
def p2Z0 (x : Fin 50) : ℤ :=
  if x.val = 0 then 4 else if x.val ≤ 7 then 1 else 0

/-- Universal `M₊` closed-neighborhood kernel vector `w_{v₀} = (-3, 1⁷, 0⁴²)` on `Fin 50`. -/
def p2W0 (x : Fin 50) : ℤ :=
  if x.val = 0 then -3 else if x.val ≤ 7 then 1 else 0

/-- Universal `8 × 8` principal `M₋` block `27 G - 9 A_+ + d dᵀ` on `{v₀} ∪ G₁` over `ℚ`. -/
def p2MMinus8Mat : Matrix (Fin 8) (Fin 8) ℚ :=
  fun r c =>
    if r.val = 0 then
      if c.val = 0 then 28 else -16
    else if c.val = 0 then -16
    else if r = c then 40 else 4

/-- Universal `8 × 8` principal `M₊` block `44 G + 11 A_+ - 2 d dᵀ` on `{v₀} ∪ G₁` over `ℚ`. -/
def p2MPlus8Mat : Matrix (Fin 8) (Fin 8) ℚ :=
  fun r c =>
    if r.val = 0 then
      if c.val = 0 then 42 else 18
    else if c.val = 0 then 18
    else if r = c then 102 else -8

/-- `7 × 7` `G₁`-only principal `M₋` quadratic form (omitting `v₀`: `40 ∑ y_i² + 4 ∑_{i ≠ j} y_i y_j`). -/
def p2MMinusSub7Quad (y : Fin 7 → ℤ) : ℤ :=
  36 * (∑ i : Fin 7, y i * y i) + 4 * (∑ i : Fin 7, y i) * (∑ i : Fin 7, y i)

/-- Wave-31 scaled `7 × 7` `G₁`-only `99 M₋` quadratic form (`11 * p2MMinusSub7Quad y`). -/
def p2MMinus99Sub7Quad (y : Fin 7 → ℤ) : ℤ :=
  11 * p2MMinusSub7Quad y

/-- `7 × 7` `G₁`-only principal `M₊` quadratic form (omitting `v₀`: `102 ∑ y_i² - 8 ∑_{i ≠ j} y_i y_j`). -/
def p2MPlusSub7Quad (y : Fin 7 → ℤ) : ℤ :=
  110 * (∑ i : Fin 7, y i * y i) - 8 * (∑ i : Fin 7, y i) * (∑ i : Fin 7, y i)

/-- **Global `50`-Coord `z_{v₀}, w_{v₀}` Kernels for Every `InvolutionFrame`:**
`p2Z0 = (4, 1⁷, 0⁴²)` and `p2W0 = (-3, 1⁷, 0⁴²)` satisfy `M₋ z_{v₀} = 0` and `M₊ w_{v₀} = 0`
globally on all `50` quotient coordinates (and have support strictly on `{0..7}`). -/
theorem p2_vplus_v0_kernels_global {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : G ≃g G} (F : InvolutionFrame G t) :
    p2LinearSum p2Z0 = 18 ∧
    F.vPlusMMinusQuad p2Z0 = 0 ∧
    (∀ x : Fin 50, F.vPlusMMinusRow p2Z0 x = 0) ∧
    p2LinearSum p2W0 = 11 ∧
    F.vPlusMPlusQuad p2W0 = 0 ∧
    (∀ x : Fin 50, F.vPlusMPlusRow p2W0 x = 0) := by
  have hz_sum : p2LinearSum p2Z0 = 18 := by decide
  have hw_sum : p2LinearSum p2W0 = 11 := by decide
  have hliftZ : F.liftVPlus p2Z0 = fun v => if v = F.v₀ then 4 else if G.Adj F.v₀ v then 1 else 0 := by
    funext v
    by_cases hv0 : v = F.v₀
    · subst hv0; rw [F.liftVPlus_v0]; simp [p2Z0]
    · by_cases hvN : G.Adj F.v₀ v
      · have hmem : v ∈ G.neighborFinset F.v₀ := (SimpleGraph.mem_neighborFinset G _ _).mpr hvN
        rw [F.neighborFinset_v0_eq, Finset.mem_image] at hmem
        obtain ⟨⟨p, s⟩, _, rfl⟩ := hmem
        dsimp only [Function.uncurry] at hv0 hvN ⊢
        rw [F.liftVPlus_edge]; simp [p2Z0, hv0, hvN, show p.val + 1 ≤ 7 by omega]
      · have hvg2 : v ∈ gamma2 G F.v₀ := by
          simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            SimpleGraph.mem_neighborFinset, true_and, not_or]
          exact ⟨hv0, hvN⟩
        rw [gamma2_eq_biUnion_orbitSet, Finset.mem_biUnion] at hvg2
        obtain ⟨u, _, hvu⟩ := hvg2
        rw [F.liftVPlus_orb p2Z0 u hvu]
        simp [p2Z0, hv0, hvN, show ¬ u.val + 8 ≤ 7 by omega]
  have hliftW : F.liftVPlus p2W0 = fun v => if v = F.v₀ then -3 else if G.Adj F.v₀ v then 1 else 0 := by
    funext v
    by_cases hv0 : v = F.v₀
    · subst hv0; rw [F.liftVPlus_v0]; simp [p2W0]
    · by_cases hvN : G.Adj F.v₀ v
      · have hmem : v ∈ G.neighborFinset F.v₀ := (SimpleGraph.mem_neighborFinset G _ _).mpr hvN
        rw [F.neighborFinset_v0_eq, Finset.mem_image] at hmem
        obtain ⟨⟨p, s⟩, _, rfl⟩ := hmem
        dsimp only [Function.uncurry] at hv0 hvN ⊢
        rw [F.liftVPlus_edge]; simp [p2W0, hv0, hvN, show p.val + 1 ≤ 7 by omega]
      · have hvg2 : v ∈ gamma2 G F.v₀ := by
          simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            SimpleGraph.mem_neighborFinset, true_and, not_or]
          exact ⟨hv0, hvN⟩
        rw [gamma2_eq_biUnion_orbitSet, Finset.mem_biUnion] at hvg2
        obtain ⟨u, _, hvu⟩ := hvg2
        rw [F.liftVPlus_orb p2W0 u hvu]
        simp [p2W0, hv0, hvN, show ¬ u.val + 8 ≤ 7 by omega]
  obtain ⟨_, hZ_ker, _, hW_ker⟩ := conway99_closedNbhd_mminus_mplus_kernels F.hG F.v₀
  have hZ_q0 : F.vPlusMMinusQuad p2Z0 = 0 := by
    have hiff := (conway99_mminus_psd_and_kernel_lift_int F.hG (F.liftVPlus p2Z0)).2.1
    rw [F.liftVPlus_sum, F.liftVPlus_sum_sq, F.liftVPlus_quad] at hiff
    have h0 := hiff.mpr (by intro v; rw [hz_sum, hliftZ]; exact hZ_ker v)
    dsimp only [InvolutionFrame.vPlusMMinusQuad]; linarith
  have hW_q0 : F.vPlusMPlusQuad p2W0 = 0 := by
    have hiff := (conway99_mplus_psd_and_kernel_lift_int F.hG (F.liftVPlus p2W0)).2
    rw [F.liftVPlus_sum, F.liftVPlus_sum_sq, F.liftVPlus_quad] at hiff
    have h0 := hiff.mpr (by intro v; rw [hw_sum, hliftW]; exact hW_ker v)
    dsimp only [InvolutionFrame.vPlusMPlusQuad]; linarith
  exact ⟨hz_sum, hZ_q0, (p2_vplus_mminus_psd_and_kernel_lift F p2Z0).2.2.mp hZ_q0,
         hw_sum, hW_q0, (p2_vplus_mplus_psd_and_kernel_lift F p2W0).2.2.mp hW_q0⟩

/-- **Exact `8 × 8` `{v₀} ∪ G₁` Kernel Classification & Nullity `= 1`:**
Restoring `v₀` produces exact `1`-dimensional kernels `ker(M₋|_{8}) = span{z_{v₀}}` and
`ker(M₊|_{8}) = span{w_{v₀}}`. -/
theorem p2_vplus_ker8_exact_and_finrank :
    (∀ y : Fin 8 → ℚ, p2MMinus8Mat *ᵥ y = 0 ↔ y = fun i => y 1 * (if i.val = 0 then 4 else 1)) ∧
    (∀ y : Fin 8 → ℚ, p2MPlus8Mat *ᵥ y = 0 ↔ y = fun i => y 1 * (if i.val = 0 then -3 else 1)) ∧
    Module.finrank ℚ (LinearMap.ker p2MMinus8Mat.mulVecLin) = 1 ∧
    Module.finrank ℚ (LinearMap.ker p2MPlus8Mat.mulVecLin) = 1 := by
  have hrowM : ∀ (y : Fin 8 → ℚ) (r : Fin 8),
      (p2MMinus8Mat *ᵥ y) r =
        if r.val = 0 then 28 * y 0 - 16 * (y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7)
        else -16 * y 0 + 36 * y r + 4 * (y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7) := by
    intro y r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, p2MMinus8Mat]
    fin_cases r <;> norm_num <;> ring
  have hrowP : ∀ (y : Fin 8 → ℚ) (r : Fin 8),
      (p2MPlus8Mat *ᵥ y) r =
        if r.val = 0 then 42 * y 0 + 18 * (y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7)
        else 18 * y 0 + 110 * y r - 8 * (y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + y 7) := by
    intro y r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, p2MPlus8Mat]
    fin_cases r <;> norm_num <;> ring
  have hkerM : ∀ y : Fin 8 → ℚ,
      p2MMinus8Mat *ᵥ y = 0 ↔ y = fun i => y 1 * (if i.val = 0 then 4 else 1) := by
    intro y
    constructor
    · intro h
      have hr : ∀ r : Fin 8, (p2MMinus8Mat *ᵥ y) r = 0 := fun r => congrFun h r
      have h0 := hr 0; rw [hrowM] at h0; norm_num at h0
      have h1 := hr 1; rw [hrowM] at h1; norm_num at h1
      have heq_i : ∀ i : Fin 8, i.val ≠ 0 → y i = y 1 := by
        intro i hi
        have hri := hr i; rw [hrowM, ite_eq_right hi] at hri
        linarith
      have h2 := heq_i 2 (by decide)
      have h3 := heq_i 3 (by decide)
      have h4 := heq_i 4 (by decide)
      have h5 := heq_i 5 (by decide)
      have h6 := heq_i 6 (by decide)
      have h7 := heq_i 7 (by decide)
      have hy0 : y 0 = 4 * y 1 := by linarith
      funext i
      fin_cases i
      · simp [hy0]; ring
      all_goals simp [h2, h3, h4, h5, h6, h7]
    · intro hy
      funext r
      rw [hrowM, hy]
      fin_cases r <;> norm_num <;> ring
  have hkerP : ∀ y : Fin 8 → ℚ,
      p2MPlus8Mat *ᵥ y = 0 ↔ y = fun i => y 1 * (if i.val = 0 then -3 else 1) := by
    intro y
    constructor
    · intro h
      have hr : ∀ r : Fin 8, (p2MPlus8Mat *ᵥ y) r = 0 := fun r => congrFun h r
      have h0 := hr 0; rw [hrowP] at h0; norm_num at h0
      have h1 := hr 1; rw [hrowP] at h1; norm_num at h1
      have heq_i : ∀ i : Fin 8, i.val ≠ 0 → y i = y 1 := by
        intro i hi
        have hri := hr i; rw [hrowP, ite_eq_right hi] at hri
        linarith
      have h2 := heq_i 2 (by decide)
      have h3 := heq_i 3 (by decide)
      have h4 := heq_i 4 (by decide)
      have h5 := heq_i 5 (by decide)
      have h6 := heq_i 6 (by decide)
      have h7 := heq_i 7 (by decide)
      have hy0 : y 0 = -3 * y 1 := by linarith
      funext i
      fin_cases i
      · simp [hy0]; ring
      all_goals simp [h2, h3, h4, h5, h6, h7]
    · intro hy
      funext r
      rw [hrowP, hy]
      fin_cases r <;> norm_num <;> ring
  let eM : (Fin 1 → ℚ) ≃ₗ[ℚ] LinearMap.ker p2MMinus8Mat.mulVecLin :=
    { toFun := fun c =>
        ⟨fun i => c 0 * (if i.val = 0 then 4 else 1), by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hkerM]
          funext i; simp⟩
      map_add' := fun a b => by ext i; dsimp; ring
      map_smul' := fun s a => by ext i; dsimp; ring
      invFun := fun y => ![y.1 1]
      left_inv := fun c => by funext i; fin_cases i; simp
      right_inv := fun y => Subtype.ext ((hkerM y.1).mp y.2).symm }
  let eP : (Fin 1 → ℚ) ≃ₗ[ℚ] LinearMap.ker p2MPlus8Mat.mulVecLin :=
    { toFun := fun c =>
        ⟨fun i => c 0 * (if i.val = 0 then -3 else 1), by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hkerP]
          funext i; simp⟩
      map_add' := fun a b => by ext i; dsimp; ring
      map_smul' := fun s a => by ext i; dsimp; ring
      invFun := fun y => ![y.1 1]
      left_inv := fun c => by funext i; fin_cases i; simp
      right_inv := fun y => Subtype.ext ((hkerP y.1).mp y.2).symm }
  exact ⟨hkerM, hkerP, by simp [← eM.finrank_eq], by simp [← eP.finrank_eq]⟩

/-- **Exact `7 × 7` `G₁`-Only Positivity Gap (`min_ev(99 M₋|_{7}) = 198`, `min_ev(11 M₊|_{7}) = 27`):**
Omitting `v₀` leaves the `7 × 7` `G₁` block strictly positive definite with exact Rayleigh lower
bounds `198 · (2 ∑ y_i²) ≤ p2MMinus99Sub7Quad y` and `27 · (2 ∑ y_i²) ≤ p2MPlusSub7Quad y`,
explaining why restoring `v₀` drops both minimum eigenvalues to `0`. -/
theorem p2_vplus_g1_7_pos_def (y : Fin 7 → ℤ) :
    36 * (∑ i : Fin 7, y i * y i) ≤ p2MMinusSub7Quad y ∧
    198 * (2 * ∑ i : Fin 7, y i * y i) ≤ p2MMinus99Sub7Quad y ∧
    54 * (∑ i : Fin 7, y i * y i) ≤ p2MPlusSub7Quad y ∧
    27 * (2 * ∑ i : Fin 7, y i * y i) ≤ p2MPlusSub7Quad y ∧
    (y ≠ 0 → 0 < p2MMinusSub7Quad y ∧ 0 < p2MPlusSub7Quad y) := by
  have hsq : 0 ≤ (∑ i : Fin 7, y i) * (∑ i : Fin 7, y i) := mul_self_nonneg _
  -- Pure-`ℤ` Cauchy–Schwarz on `Fin 7`: `(∑ y_i)² ≤ 7 ∑ y_i²`
  have hcs : (∑ i : Fin 7, y i) * (∑ i : Fin 7, y i) ≤ 7 * ∑ i : Fin 7, y i * y i := by
    have hnn : 0 ≤ ∑ i : Fin 7, ∑ j : Fin 7, (y i - y j) * (y i - y j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hexp : ∑ i : Fin 7, ∑ j : Fin 7, (y i - y j) * (y i - y j) =
        14 * (∑ i : Fin 7, y i * y i) - 2 * ((∑ i : Fin 7, y i) * (∑ i : Fin 7, y i)) := by
      have hpt : ∀ i j : Fin 7, (y i - y j) * (y i - y j) = y i * y i - 2 * (y i * y j) + y j * y j :=
        fun i j => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hA : ∑ i : Fin 7, ∑ _j : Fin 7, y i * y i = 7 * ∑ i : Fin 7, y i * y i := by
        simp [Finset.sum_const, Finset.mul_sum]
      have hB : ∑ _i : Fin 7, ∑ j : Fin 7, y j * y j = 7 * ∑ j : Fin 7, y j * y j := by
        simp [Finset.sum_const]
      have hC : ∑ i : Fin 7, ∑ j : Fin 7, 2 * (y i * y j) =
          2 * ((∑ i : Fin 7, y i) * (∑ j : Fin 7, y j)) := by
        simp_rw [← Finset.mul_sum]
        rw [Finset.sum_mul]
      rw [hA, hB, hC]; ring
    linarith
  have h1 : 36 * (∑ i : Fin 7, y i * y i) ≤ p2MMinusSub7Quad y := by
    dsimp only [p2MMinusSub7Quad]; linarith
  have h2 : 198 * (2 * ∑ i : Fin 7, y i * y i) ≤ p2MMinus99Sub7Quad y := by
    dsimp only [p2MMinus99Sub7Quad]; linarith
  have h3 : 54 * (∑ i : Fin 7, y i * y i) ≤ p2MPlusSub7Quad y := by
    dsimp only [p2MPlusSub7Quad]; linarith
  have h4 : 27 * (2 * ∑ i : Fin 7, y i * y i) ≤ p2MPlusSub7Quad y := by linarith
  refine ⟨h1, h2, h3, h4, fun hne => ?_⟩
  have hpos_sq : 0 < ∑ i : Fin 7, y i * y i := by
    have hex : ∃ i : Fin 7, y i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hi₀_pos : 0 < y i₀ * y i₀ := mul_self_pos.mpr hi₀
    have hle : y i₀ * y i₀ ≤ ∑ i : Fin 7, y i * y i :=
      Finset.single_le_sum (fun i _ => mul_self_nonneg (y i)) (Finset.mem_univ i₀)
    linarith
  exact ⟨by linarith, by linarith⟩

end V0KernelAndBlock8

end P2Unified50

/-! ### Section 3: Wave-34 Universal `U_w`-`N(26)` Twin-Pair Double-Counting Inequality -/

section TwinPairDoubleCount

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Universal Twin-Pair Double-Counting Inequality & Exact Zero-Slack Characterization:**
For **ANY** finite simple graph `G`, **ANY** two vertices `w₁, w₂ : V`, and **ANY** finite sets
`X, U : Finset V` such that `w₁` and `w₂` share **zero common neighbors inside `U`**
(`Disjoint (G.neighborFinset w₁ ∩ U) (G.neighborFinset w₂ ∩ U)`, so `u_v = A[v, w₁] + A[v, w₂] ∈ {0, 1}`
for every `v ∈ U`):
1. Summing the exact `{0, 1}` bound `2 u_v (d_X(v) - 1) ≤ d_X(v) (d_X(v) - 1)` over `v ∈ U` proves:
   ```
   2 * (∑_{x ∈ X} cn_U(w₁, x) + ∑_{x ∈ X} cn_U(w₂, x) - (deg_U(w₁) + deg_U(w₂)))
     ≤ ∑_{a ∈ X} ∑_{b ∈ X.erase a} cn_U(a, b)
   ```
   (`= 2 * ∑_{a < b ∈ X} cn_U(a, b)`);
2. **Exact zero-slack equality characterization:** equality holds **if and only if** every `v ∈ U`
   satisfies `(¬ v ~ w₁ ∧ ¬ v ~ w₂ ∧ d_X(v) ≤ 1) ∨ ((v ~ w₁ ∨ v ~ w₂) ∧ d_X(v) ∈ {1, 2})`. -/
theorem twin_pair_double_count_and_zero_slack (w₁ w₂ : V) (X U : Finset V)
    (hdisj : Disjoint (G.neighborFinset w₁ ∩ U) (G.neighborFinset w₂ ∩ U)) :
    let lhs : ℤ :=
      (∑ x ∈ X, ((G.neighborFinset w₁ ∩ G.neighborFinset x ∩ U).card : ℤ)) +
      (∑ x ∈ X, ((G.neighborFinset w₂ ∩ G.neighborFinset x ∩ U).card : ℤ)) -
      (((G.neighborFinset w₁ ∩ U).card : ℤ) + ((G.neighborFinset w₂ ∩ U).card : ℤ))
    let rhs2 : ℤ :=
      ∑ a ∈ X, ∑ b ∈ X.erase a, ((G.neighborFinset a ∩ G.neighborFinset b ∩ U).card : ℤ)
    2 * lhs ≤ rhs2 ∧
    (2 * lhs = rhs2 ↔
      ∀ v ∈ U,
        ((¬ G.Adj v w₁ ∧ ¬ G.Adj v w₂) ∧ (G.neighborFinset v ∩ X).card ≤ 1) ∨
        ((G.Adj v w₁ ∨ G.Adj v w₂) ∧
          ((G.neighborFinset v ∩ X).card = 1 ∨ (G.neighborFinset v ∩ X).card = 2))) := by
  intro lhs rhs2
  let uVal : V → ℤ := fun v => (if G.Adj v w₁ then 1 else 0) + (if G.Adj v w₂ then 1 else 0)
  let dVal : V → ℤ := fun v => ((G.neighborFinset v ∩ X).card : ℤ)
  -- `uVal v ∈ {0, 1}` on `U` by disjointness
  have hu01 : ∀ v ∈ U, ¬ (G.Adj v w₁ ∧ G.Adj v w₂) := by
    intro v hv ⟨h1, h2⟩
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h1.symm, hv⟩)
      (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h2.symm, hv⟩)
  -- Double-count identity for `lhs = ∑_{v ∈ U} uVal v * (dVal v - 1)`
  have hsum_cn : ∀ w : V,
      ∑ x ∈ X, ((G.neighborFinset w ∩ G.neighborFinset x ∩ U).card : ℤ) =
        ∑ v ∈ U, (if G.Adj v w then (1 : ℤ) else 0) * dVal v := by
    intro w
    have hL : ∀ x : V, ((G.neighborFinset w ∩ G.neighborFinset x ∩ U).card : ℤ) =
        ∑ v ∈ U, if G.Adj v w ∧ G.Adj v x then (1 : ℤ) else 0 := by
      intro x
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext v
      simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨⟨hwv, hxv⟩, hvU⟩ => ⟨hvU, hwv.symm, hxv.symm⟩,
        fun ⟨hvU, hvw, hvx⟩ => ⟨⟨hvw.symm, hvx.symm⟩, hvU⟩⟩
    simp_rw [hL]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [dVal]
    by_cases hvw : G.Adj v w
    · simp only [hvw, true_and, ↓reduceIte, one_mul]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext x
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    · simp [hvw]
  have hsum_deg : ∀ w : V,
      ((G.neighborFinset w ∩ U).card : ℤ) = ∑ v ∈ U, if G.Adj v w then (1 : ℤ) else 0 := by
    intro w
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; congr 1; ext v
    simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨hwv, hvU⟩ => ⟨hvU, hwv.symm⟩, fun ⟨hvU, hvw⟩ => ⟨hvw.symm, hvU⟩⟩
  have hlhs_eq : lhs = ∑ v ∈ U, uVal v * (dVal v - 1) := by
    dsimp only [lhs, uVal]
    rw [hsum_cn w₁, hsum_cn w₂, hsum_deg w₁, hsum_deg w₂,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  -- Double-count identity for `rhs2 = ∑_{v ∈ U} dVal v * (dVal v - 1)`
  have hrhs2_eq : rhs2 = ∑ v ∈ U, dVal v * (dVal v - 1) := by
    have hpair : ∀ a ∈ X, ∀ b ∈ X.erase a,
        ((G.neighborFinset a ∩ G.neighborFinset b ∩ U).card : ℤ) =
          ∑ v ∈ U, if G.Adj v a ∧ G.Adj v b then (1 : ℤ) else 0 := by
      intro a _ b _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext v
      simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨⟨hav, hbv⟩, hvU⟩ => ⟨hvU, hav.symm, hbv.symm⟩,
        fun ⟨hvU, hva, hvb⟩ => ⟨⟨hva.symm, hvb.symm⟩, hvU⟩⟩
    dsimp only [rhs2]
    calc
      ∑ a ∈ X, ∑ b ∈ X.erase a, ((G.neighborFinset a ∩ G.neighborFinset b ∩ U).card : ℤ)
          = ∑ a ∈ X, ∑ b ∈ X.erase a, ∑ v ∈ U, if G.Adj v a ∧ G.Adj v b then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hpair a ha b hb
      _ = ∑ a ∈ X, ∑ v ∈ U, ∑ b ∈ X.erase a, if G.Adj v a ∧ G.Adj v b then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ v ∈ U, ∑ a ∈ X, ∑ b ∈ X.erase a, if G.Adj v a ∧ G.Adj v b then (1 : ℤ) else 0 :=
            Finset.sum_comm
      _ = ∑ v ∈ U, dVal v * (dVal v - 1) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            have hinner : ∀ a ∈ X,
                (∑ b ∈ X.erase a, if G.Adj v a ∧ G.Adj v b then (1 : ℤ) else 0) =
                  if a ∈ G.neighborFinset v ∩ X then dVal v - 1 else 0 := by
              intro a ha
              by_cases hva : G.Adj v a
              · have ham : a ∈ G.neighborFinset v ∩ X :=
                  Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hva, ha⟩
                simp only [hva, true_and, ham, ↓reduceIte]
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                have hflt : (X.erase a).filter (fun b => G.Adj v b) = (G.neighborFinset v ∩ X).erase a := by
                  ext b; simp [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]; tauto
                rw [hflt, Finset.card_erase_of_mem ham]
                have hpos : 1 ≤ (G.neighborFinset v ∩ X).card :=
                  Finset.card_pos.mpr ⟨a, ham⟩
                dsimp only [dVal]
                omega
              · have ham : a ∉ G.neighborFinset v ∩ X := fun h =>
                  hva ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp h).1)
                simp [hva, ham]
            rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
            have hflt : X.filter (fun a => a ∈ G.neighborFinset v ∩ X) = G.neighborFinset v ∩ X := by
              ext a; simp only [Finset.mem_filter, Finset.mem_inter]; exact ⟨fun h => h.2, fun h => ⟨h.2, h⟩⟩
            rw [hflt, Finset.sum_const, nsmul_eq_mul]
  -- Pointwise non-negativity of the gap `g(v) = dVal v * (dVal v - 1) - 2 * uVal v * (dVal v - 1)`
  let gap : V → ℤ := fun v => dVal v * (dVal v - 1) - 2 * uVal v * (dVal v - 1)
  have hgap_nn : ∀ v ∈ U, 0 ≤ gap v := by
    intro v hv
    dsimp only [gap, uVal, dVal]
    set d : ℕ := (G.neighborFinset v ∩ X).card
    have hnotboth := hu01 v hv
    by_cases h1 : G.Adj v w₁
    · have h2 : ¬ G.Adj v w₂ := fun h2' => hnotboth ⟨h1, h2'⟩
      simp only [h1, h2, ↓reduceIte, add_zero]
      have hfac : (d : ℤ) * ((d : ℤ) - 1) - 2 * 1 * ((d : ℤ) - 1) = ((d : ℤ) - 1) * ((d : ℤ) - 2) := by ring
      rw [hfac]
      rcases d with _ | _ | d'
      · norm_num
      · norm_num
      · exact mul_nonneg (by omega) (by omega)
    · by_cases h2 : G.Adj v w₂
      · simp only [h1, h2, ↓reduceIte, zero_add]
        have hfac : (d : ℤ) * ((d : ℤ) - 1) - 2 * 1 * ((d : ℤ) - 1) = ((d : ℤ) - 1) * ((d : ℤ) - 2) := by ring
        rw [hfac]
        rcases d with _ | _ | d'
        · norm_num
        · norm_num
        · exact mul_nonneg (by omega) (by omega)
      · simp only [h1, h2, ↓reduceIte, add_zero, mul_zero, zero_mul, sub_zero]
        rcases d with _ | d'
        · norm_num
        · exact mul_nonneg (by omega) (by omega)
  have hgap_zero : ∀ v ∈ U, gap v = 0 ↔
      ((¬ G.Adj v w₁ ∧ ¬ G.Adj v w₂) ∧ (G.neighborFinset v ∩ X).card ≤ 1) ∨
      ((G.Adj v w₁ ∨ G.Adj v w₂) ∧
        ((G.neighborFinset v ∩ X).card = 1 ∨ (G.neighborFinset v ∩ X).card = 2)) := by
    intro v hv
    dsimp only [gap, uVal, dVal]
    set d : ℕ := (G.neighborFinset v ∩ X).card
    have hnotboth := hu01 v hv
    by_cases h1 : G.Adj v w₁
    · have h2 : ¬ G.Adj v w₂ := fun h2' => hnotboth ⟨h1, h2'⟩
      simp only [h1, h2, ↓reduceIte, add_zero, not_true_eq_false, false_and, true_or, true_and, false_or]
      have hfac : (d : ℤ) * ((d : ℤ) - 1) - 2 * 1 * ((d : ℤ) - 1) = ((d : ℤ) - 1) * ((d : ℤ) - 2) := by ring
      rw [hfac, mul_eq_zero]
      constructor
      · rintro (h | h) <;> [left; right] <;> omega
      · rintro (hd | hd) <;> [left; right] <;> rw [hd] <;> norm_num
    · by_cases h2 : G.Adj v w₂
      · simp only [h1, h2, ↓reduceIte, zero_add, not_true_eq_false, and_false, false_and, or_true, true_and, false_or]
        have hfac : (d : ℤ) * ((d : ℤ) - 1) - 2 * 1 * ((d : ℤ) - 1) = ((d : ℤ) - 1) * ((d : ℤ) - 2) := by ring
        rw [hfac, mul_eq_zero]
        constructor
        · rintro (h | h) <;> [left; right] <;> omega
        · rintro (hd | hd) <;> [left; right] <;> rw [hd] <;> norm_num
      · simp only [h1, h2, ↓reduceIte, add_zero, mul_zero, zero_mul, sub_zero, not_false_eq_true,
          and_self, true_and, or_self, false_and, or_false]
        rw [mul_eq_zero]
        constructor
        · rintro (h | h) <;> omega
        · intro hle
          rcases (by omega : d = 0 ∨ d = 1) with hd | hd <;> [left; right] <;> rw [hd] <;> norm_num
  have hdiff_eq : rhs2 - 2 * lhs = ∑ v ∈ U, gap v := by
    rw [hrhs2_eq, hlhs_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => by dsimp only [gap]; ring
  have hsum_nn : 0 ≤ ∑ v ∈ U, gap v := Finset.sum_nonneg hgap_nn
  refine ⟨by linarith, ?_⟩
  have heq_iff : 2 * lhs = rhs2 ↔ ∑ v ∈ U, gap v = 0 := by
    constructor <;> intro h <;> linarith
  rw [heq_iff, Finset.sum_eq_zero_iff_of_nonneg hgap_nn]
  exact ⟨fun h v hv => (hgap_zero v hv).mp (h v hv), fun h v hv => (hgap_zero v hv).mpr (h v hv)⟩

/-- **Conway-99 Induced-Subgraph Twin-Pair Obstruction (`G[S]`-Only, Zero `Sᶜ ↔ Sᶜ` Edges):**
For **ANY** Conway-99 graph `G`, **ANY** subset `S : Finset V`, **ANY** distinct non-adjacent
twin pair `w₁, w₂ ∈ S` whose `2` common neighbors already lie in `S`
(`(G.neighborFinset w₁ ∩ G.neighborFinset w₂ ∩ S).card = 2`), and **ANY** `X ⊆ S` with
`w₁ ∉ X` and `w₂ ∉ X`:
1. `Disjoint (G.neighborFinset w₁ ∩ Sᶜ) (G.neighborFinset w₂ ∩ Sᶜ)`;
2. The Wave-34 twin-pair double-counting inequality holds purely in terms of `G[S]` degrees and
   common neighbors (so `LHS(G[S]) > RHS(G[S])` is an unconditional pure-`ℤ` obstruction to
   extending `G[S]` to any Conway-99 graph!). -/
theorem conway99_twin_pair_s_obstruction (hG : IsConway99 G) (S X : Finset V)
    {w₁ w₂ : V} (hne : w₁ ≠ w₂) (hna : ¬ G.Adj w₁ w₂)
    (hcn2 : (G.neighborFinset w₁ ∩ G.neighborFinset w₂ ∩ S).card = 2)
    (hw₁X : w₁ ∉ X) (hw₂X : w₂ ∉ X) :
    Disjoint (G.neighborFinset w₁ ∩ Sᶜ) (G.neighborFinset w₂ ∩ Sᶜ) ∧
    2 * ((∑ x ∈ X, (((if G.Adj w₁ x then 1 else 2) : ℤ) -
            ((G.neighborFinset w₁ ∩ G.neighborFinset x ∩ S).card : ℤ))) +
         (∑ x ∈ X, (((if G.Adj w₂ x then 1 else 2) : ℤ) -
            ((G.neighborFinset w₂ ∩ G.neighborFinset x ∩ S).card : ℤ))) -
         ((14 - ((G.neighborFinset w₁ ∩ S).card : ℤ)) +
          (14 - ((G.neighborFinset w₂ ∩ S).card : ℤ)))) ≤
      ∑ a ∈ X, ∑ b ∈ X.erase a,
        (((if G.Adj a b then 1 else 2) : ℤ) -
          ((G.neighborFinset a ∩ G.neighborFinset b ∩ S).card : ℤ)) := by
  have hdeg_compl : ∀ u : V,
      ((G.neighborFinset u ∩ Sᶜ).card : ℤ) = 14 - ((G.neighborFinset u ∩ S).card : ℤ) := by
    intro u
    have hsplit : (G.neighborFinset u ∩ S).card + (G.neighborFinset u ∩ Sᶜ).card = 14 := by
      rw [← Finset.card_union_of_disjoint
        (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right),
        ← Finset.inter_union_distrib_left, Finset.union_compl, Finset.inter_univ, hG.srg.deg u]
    omega
  have hcn_compl : ∀ {a b : V}, a ≠ b →
      ((G.neighborFinset a ∩ G.neighborFinset b ∩ Sᶜ).card : ℤ) =
        ((if G.Adj a b then 1 else 2) : ℤ) -
          ((G.neighborFinset a ∩ G.neighborFinset b ∩ S).card : ℤ) := by
    intro a b hab
    have htot : (G.neighborFinset a ∩ G.neighborFinset b).card = if G.Adj a b then 1 else 2 := by
      by_cases h : G.Adj a b
      · rw [ite_eq_left h, hG.srg.adj_common h]
      · rw [ite_eq_right h, hG.srg.nonadj_common hab h]
    have hsplit : (G.neighborFinset a ∩ G.neighborFinset b ∩ S).card +
        (G.neighborFinset a ∩ G.neighborFinset b ∩ Sᶜ).card = if G.Adj a b then 1 else 2 := by
      rw [← Finset.card_union_of_disjoint
        (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right disjoint_compl_right),
        ← Finset.inter_union_distrib_left, Finset.union_compl, Finset.inter_univ, htot]
    split_ifs at hsplit ⊢ <;> omega
  have hdisj : Disjoint (G.neighborFinset w₁ ∩ Sᶜ) (G.neighborFinset w₂ ∩ Sᶜ) := by
    have h0 := hcn_compl hne
    rw [ite_eq_right hna, hcn2] at h0
    have hcard0 : (G.neighborFinset w₁ ∩ G.neighborFinset w₂ ∩ Sᶜ).card = 0 := by omega
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hmem : v ∈ G.neighborFinset w₁ ∩ G.neighborFinset w₂ ∩ Sᶜ :=
      Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hv1).1, (Finset.mem_inter.mp hv2).1⟩, (Finset.mem_inter.mp hv1).2⟩
    exact Finset.notMem_empty v (Finset.card_eq_zero.mp hcard0 ▸ hmem)
  have hmain := (twin_pair_double_count_and_zero_slack w₁ w₂ X Sᶜ hdisj).1
  rw [hdeg_compl w₁, hdeg_compl w₂] at hmain
  have hX1 : ∑ x ∈ X, ((G.neighborFinset w₁ ∩ G.neighborFinset x ∩ Sᶜ).card : ℤ) =
      ∑ x ∈ X, (((if G.Adj w₁ x then 1 else 2) : ℤ) -
        ((G.neighborFinset w₁ ∩ G.neighborFinset x ∩ S).card : ℤ)) :=
    Finset.sum_congr rfl fun x hx => hcn_compl (fun h => hw₁X (h ▸ hx))
  have hX2 : ∑ x ∈ X, ((G.neighborFinset w₂ ∩ G.neighborFinset x ∩ Sᶜ).card : ℤ) =
      ∑ x ∈ X, (((if G.Adj w₂ x then 1 else 2) : ℤ) -
        ((G.neighborFinset w₂ ∩ G.neighborFinset x ∩ S).card : ℤ)) :=
    Finset.sum_congr rfl fun x hx => hcn_compl (fun h => hw₂X (h ▸ hx))
  have hXR : ∑ a ∈ X, ∑ b ∈ X.erase a, ((G.neighborFinset a ∩ G.neighborFinset b ∩ Sᶜ).card : ℤ) =
      ∑ a ∈ X, ∑ b ∈ X.erase a,
        (((if G.Adj a b then 1 else 2) : ℤ) -
          ((G.neighborFinset a ∩ G.neighborFinset b ∩ S).card : ℤ)) :=
    Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b hb => hcn_compl (Finset.mem_erase.mp hb).1.symm
  rw [hX1, hX2, hXR] at hmain
  exact ⟨hdisj, hmain⟩

end TwinPairDoubleCount

end Graphs.Conway99
