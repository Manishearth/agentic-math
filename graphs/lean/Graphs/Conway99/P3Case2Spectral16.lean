import Graphs.Conway99.Case2Coclique
import Graphs.Conway99.K13MPlusKernel
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 `p = 3` Case 2: Zero-`√3` `35 × 35` `V₀` Quotient PSD, `15`-Coord Kernels, Disconnected `v₄`, and Pure-`ℤ` `16 × 16` Rayleigh Refutations

Formalizes the universal `V₀` quotient spectral theory and pure-`ℤ` `16 × 16` Rayleigh refutations
for Conway-99 `p = 3` Case 2 (`Fix(g) ≅ K₃`, `a₁(g) = 6`) — **zero floating point, zero `√3`,
zero `ℝ`, zero `native_decide`, zero extra axioms**, built directly on `Case2Frame`
(`Graphs/Conway99/Case2Coclique.lean`) and the pure-`ℤ` global Sum-of-Squares kernel-lift
theorems (`conway99_mminus_psd_and_kernel_lift_int`, `conway99_mplus_psd_and_kernel_lift_int`,
`conway99_closedNbhd_mminus_mplus_kernels`):

1. **Universal Zero-`√3` `35 × 35` `V₀` Quotient PSD & Global Kernel-Lift**
   (`case2_v0_mminus_psd_and_kernel_lift`, `case2_v0_mplus_psd_and_kernel_lift`):
   In the unnormalized `g`-invariant basis `{e_{f₀}, e_{f₁}, e_{f₂}, 1_{O₀}, …, 1_{O₃₁}}`
   indexed by `Fin 3 ⊕ Fin 32` with diagonal Gram matrix `G = diag(1, 1, 1, 3, …, 3)`, linear
   weight vector `d = (1, 1, 1, 3, …, 3)`, and symmetric adjacency matrix `A` (`A_{f_r, f_s} = 1`
   for `r ≠ s`, `A_{f_r, O_i} = 3` for `i ∈ U_r`, `A_{O_i, O_j} = 3 Q[i, j]`):
   - **`27 G - 9 A + d dᵀ ⪰ 0`** and **`297 G - 99 A + 11 d dᵀ ⪰ 0`** (`M₋`), with vanishing
     quadratic form **iff** all `35` row equations `((27 G - 9 A + d dᵀ) w)_x = 0` hold globally;
   - **`44 G + 11 A - 2 d dᵀ ⪰ 0`** (`M₊`), with vanishing quadratic form **iff** all `35` row
     equations `((44 G + 11 A - 2 d dᵀ) w)_x = 0` hold globally.
2. **Exact `15`-Coordinate `Fix ∪ U` Kernels (`dim ker(M_±|_{15}) ≥ 3`)**
   (`case2_fixNbhd_kernels_global`, `case2_finrank_ker15_ge_three`):
   Because `N(f_r) = (Fix \ {f_r}) ∪ U_r ⊆ Fix ∪ U` for every `r ∈ Fin 3`, the closed-neighborhood
   vectors `z_{f_r} = 4 e_{f_r} + 1_{N(f_r)}` and `w_{f_r} = -3 e_{f_r} + 1_{N(f_r)}` are supported
   strictly on the `15` coordinates `Fix(3) ∪ U(12)`, annihilate `M₋` and `M₊` globally on all
   `35` coordinates, and are linearly independent over `ℚ`, forcing
   `3 ≤ Module.finrank ℚ (LinearMap.ker F.v0MMinus15Mat.mulVecLin)` and
   `3 ≤ Module.finrank ℚ (LinearMap.ker F.v0MPlus15Mat.mulVecLin)` for **every** `Case2Frame`.
3. **4th Global Kernel `v₄ = 1_{C₊} - 1_{C₋}` on Disconnected `U`-Graphs (`orb#0, orb#1, orb#4`)**
   (`case2_disconnected_u_v4_global_kernel`, `case2_disconn_orbs014_v4_kernel`):
   Whenever `U = {0..11}` admits a `6`-orbit union of connected components `C ⊂ U` (`Q[i, j] = 0`
   between `C` and `U \ C`), the signed indicator `v₄ = 1_C - 1_{U \ C}` satisfies `M₋ v₄ = 0`
   globally on all `35` coordinates, forcing:
   - balanced block splitting `|U_r ∩ C| = 2` for every `r ∈ Fin 3`,
   - **`∑_{u ∈ C} Q[u, w] = 3`** and **`∑_{u ∈ U \ C} Q[u, w] = 3`** for **every** outer orbit
     `w ∈ T ∪ I` (`12 ≤ w`), and
   - `4 ≤ Module.finrank ℚ (LinearMap.ker F.v0MMinus15Mat.mulVecLin)`.
   Instantiated verbatim to all three disconnected `S₃`-orbits `orb#0`, `orb#1`, `orb#4`
   (`C₊ = {0, 1, 4, 5, 8, 9}`).
4. **Universal Pure-`ℤ` `16 × 16` Rayleigh Engine & Refutation of `6:0-6`, `7:0-7`, `3:4-9`**
   (`case2_g5q0_mminus16_mplus16_psd`, `case2_6_0_6_spectral16_refutations`,
   `case2_7_0_7_and_3_4_9_spectral16_refutations`):
   On `Fix(3) ∪ U(12) ∪ {14}` under any `U`-config `(p01, p02, p12)` and normalized `Q = 2`
   collision bucket `(ua, ub)` (`Q[0, 14] = Q[4, 14] = 2`, `Q[8 + ua, 14] = Q[8 + ub, 14] = 1`,
   `ua ≠ ub`), proves `0 ≤ evalMMinus16` and `0 ≤ evalMPlus16` for every `w : Fin 16 → ℤ`
   (covering BOTH `abc = 0` and `abc = 1` simultaneously), and gives compact pure-`ℤ` Rayleigh
   refutations of:
   - **`6:0-6`** (`{8, 9}` via `M₋ = -54` / `-594`, `{9, 10}` via `M₊ = -24`, `{9, 11}` via
     `M₊ = -30`; `6 / 12` `abc`-buckets killed at `0` conflicts, including `{9, 11}:1`),
   - **`7:0-7`** (`{8, 9}` via `M₋ = -54`, `{9, 10}` via `M₊ = -24`, `{9, 11}` via `M₊ = -24`;
     `6 / 12` `abc`-buckets), and
   - **`3:4-9`** (`{8, 9}, {8, 10}, {8, 11}, {9, 10}, {9, 11}` all via `M₋ = -18`; `10 / 12`
     `abc`-buckets).
-/

open scoped BigOperators Matrix
open Matrix SimpleGraph

namespace Graphs.Conway99

section P3Case2Spectral16

/-! ### Section 1: Unnormalized Zero-`√3` `35 × 35` `V₀` Quotient Algebra & Global PSD / Kernel-Lift -/

/-- Diagonal weight `G_{xx} = d_x` on `V₀ = Fix(3) ⊕ Orbs(32)`: `1` on fixed vertices, `3` on
size-`3` orbits. -/
def case2V0Weight : Fin 3 ⊕ Fin 32 → ℤ
  | Sum.inl _ => 1
  | Sum.inr _ => 3

/-- Linear sum `dᵀ w = ∑_{r} w(f_r) + 3 ∑_{i} w(O_i)` of a `V₀` vector `w`. -/
def case2V0LinearSum (w : Fin 3 ⊕ Fin 32 → ℤ) : ℤ :=
  ∑ x : Fin 3 ⊕ Fin 32, case2V0Weight x * w x

/-- Diagonal Gram quadratic form `wᵀ G w = ∑_{r} w(f_r)² + 3 ∑_{i} w(O_i)²`. -/
def case2V0GramQuad (w : Fin 3 ⊕ Fin 32 → ℤ) : ℤ :=
  ∑ x : Fin 3 ⊕ Fin 32, case2V0Weight x * (w x * w x)

section FrameV0

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {g : G ≃g G} (F : Case2Frame G g)

/-- Equivalence between `Fin 3 ⊕ (Fin 32 × Fin 3)` and `V` induced by `F.vert_bij`. -/
noncomputable def Case2Frame.vertEquiv : (Fin 3 ⊕ (Fin 32 × Fin 3)) ≃ V :=
  Equiv.ofBijective _ F.vert_bij

/-- Lift a `35`-coordinate `V₀` vector `w : Fin 3 ⊕ Fin 32 → ℤ` to a `g`-invariant function on `V`. -/
noncomputable def Case2Frame.liftV0 (w : Fin 3 ⊕ Fin 32 → ℤ) (v : V) : ℤ :=
  match F.vertEquiv.symm v with
  | Sum.inl r => w (Sum.inl r)
  | Sum.inr (i, _) => w (Sum.inr i)

/-- Symmetric integer `35 × 35` unnormalized `V₀` adjacency matrix `A`:
`A_{f_r, f_s} = 1` (`r ≠ s`), `A_{f_r, O_i} = A_{O_i, f_r} = 3` (`i ∈ U_r`),
`A_{O_i, O_j} = 3 Q[i, j]`. -/
def Case2Frame.v0Adj : (Fin 3 ⊕ Fin 32) → (Fin 3 ⊕ Fin 32) → ℤ
  | Sum.inl r, Sum.inl s => if r ≠ s then 1 else 0
  | Sum.inl r, Sum.inr i => if i.val / 4 = r.val then 3 else 0
  | Sum.inr i, Sum.inl r => if i.val / 4 = r.val then 3 else 0
  | Sum.inr i, Sum.inr j => 3 * (F.Q i j : ℤ)

/-- Matrix-vector product `(A w)_x` on `V₀`. -/
def Case2Frame.v0AdjMul (w : Fin 3 ⊕ Fin 32 → ℤ) (x : Fin 3 ⊕ Fin 32) : ℤ :=
  ∑ y : Fin 3 ⊕ Fin 32, F.v0Adj x y * w y

/-- Adjacency quadratic form `wᵀ A w` on `V₀`. -/
def Case2Frame.v0AdjQuad (w : Fin 3 ⊕ Fin 32 → ℤ) : ℤ :=
  ∑ x : Fin 3 ⊕ Fin 32, w x * F.v0AdjMul w x

/-- Reduced `M₋` row entry `((27 G - 9 A + d dᵀ) w)_x` on `V₀`. -/
def Case2Frame.v0MMinusRow (w : Fin 3 ⊕ Fin 32 → ℤ) (x : Fin 3 ⊕ Fin 32) : ℤ :=
  27 * case2V0Weight x * w x - 9 * F.v0AdjMul w x + case2V0Weight x * case2V0LinearSum w

/-- Reduced `M₋` quadratic form `wᵀ (27 G - 9 A + d dᵀ) w` on `V₀`. -/
def Case2Frame.v0MMinusQuad (w : Fin 3 ⊕ Fin 32 → ℤ) : ℤ :=
  27 * case2V0GramQuad w - 9 * F.v0AdjQuad w + case2V0LinearSum w * case2V0LinearSum w

/-- Scaled `M₋` quadratic form `wᵀ (297 G - 99 A + 11 d dᵀ) w = 11 * v0MMinusQuad w` on `V₀`. -/
def Case2Frame.v0MMinus99Quad (w : Fin 3 ⊕ Fin 32 → ℤ) : ℤ :=
  297 * case2V0GramQuad w - 99 * F.v0AdjQuad w + 11 * (case2V0LinearSum w * case2V0LinearSum w)

/-- `M₊` row entry `((44 G + 11 A - 2 d dᵀ) w)_x` on `V₀`. -/
def Case2Frame.v0MPlusRow (w : Fin 3 ⊕ Fin 32 → ℤ) (x : Fin 3 ⊕ Fin 32) : ℤ :=
  44 * case2V0Weight x * w x + 11 * F.v0AdjMul w x - 2 * case2V0Weight x * case2V0LinearSum w

/-- `M₊` quadratic form `wᵀ (44 G + 11 A - 2 d dᵀ) w` on `V₀`. -/
def Case2Frame.v0MPlusQuad (w : Fin 3 ⊕ Fin 32 → ℤ) : ℤ :=
  44 * case2V0GramQuad w + 11 * F.v0AdjQuad w - 2 * (case2V0LinearSum w * case2V0LinearSum w)

private lemma Case2Frame.vertEquiv_inl (r : Fin 3) :
    F.vertEquiv (Sum.inl r) = F.fix r := rfl

private lemma Case2Frame.vertEquiv_inr (i : Fin 32) (s : Fin 3) :
    F.vertEquiv (Sum.inr (i, s)) = F.orbVert i s := rfl

private lemma Case2Frame.liftV0_fix (w : Fin 3 ⊕ Fin 32 → ℤ) (r : Fin 3) :
    F.liftV0 w (F.fix r) = w (Sum.inl r) := by
  dsimp only [Case2Frame.liftV0]
  rw [← F.vertEquiv_inl r, Equiv.symm_apply_apply]

private lemma Case2Frame.liftV0_orbVert (w : Fin 3 ⊕ Fin 32 → ℤ) (i : Fin 32) (s : Fin 3) :
    F.liftV0 w (F.orbVert i s) = w (Sum.inr i) := by
  dsimp only [Case2Frame.liftV0]
  rw [← F.vertEquiv_inr i s, Equiv.symm_apply_apply]

private lemma Case2Frame.sum_univ_split (h : V → ℤ) :
    ∑ v : V, h v =
      (∑ r : Fin 3, h (F.fix r)) + ∑ i : Fin 32, ∑ s : Fin 3, h (F.orbVert i s) := by
  rw [← Fintype.sum_equiv F.vertEquiv (fun x => h (F.vertEquiv x)) h (fun _ => rfl),
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

private lemma Case2Frame.liftV0_sum (w : Fin 3 ⊕ Fin 32 → ℤ) :
    ∑ v : V, F.liftV0 w v = case2V0LinearSum w := by
  rw [F.sum_univ_split, case2V0LinearSum, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [F.liftV0_fix]; simp [case2V0Weight]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [F.liftV0_orbVert, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, case2V0Weight]
    norm_num

private lemma Case2Frame.liftV0_sum_sq (w : Fin 3 ⊕ Fin 32 → ℤ) :
    ∑ v : V, F.liftV0 w v * F.liftV0 w v = case2V0GramQuad w := by
  rw [F.sum_univ_split, case2V0GramQuad, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [F.liftV0_fix]; simp [case2V0Weight]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [F.liftV0_orbVert, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, case2V0Weight]
    norm_num

private lemma Case2Frame.liftV0_nb_sum_fix (w : Fin 3 ⊕ Fin 32 → ℤ) (r : Fin 3) :
    ∑ u ∈ G.neighborFinset (F.fix r), F.liftV0 w u = F.v0AdjMul w (Sum.inl r) := by
  have hflt : ∑ u ∈ G.neighborFinset (F.fix r), F.liftV0 w u =
      ∑ u : V, if G.Adj (F.fix r) u then F.liftV0 w u else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  rw [hflt, F.sum_univ_split, Case2Frame.v0AdjMul, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [F.liftV0_fix]
    by_cases hrs : r ≠ s
    · simp [Case2Frame.v0Adj, hrs, F.fix_adj r s hrs]
    · push Not at hrs; subst hrs
      simp [Case2Frame.v0Adj]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [F.liftV0_orbVert, F.fix_adj_orbVert]
    by_cases hi : i.val / 4 = r.val
    · simp [Case2Frame.v0Adj, hi]
    · simp [Case2Frame.v0Adj, hi]

private lemma Case2Frame.liftV0_nb_sum_orbVert (w : Fin 3 ⊕ Fin 32 → ℤ) (i : Fin 32) (t : Fin 3) :
    3 * (∑ u ∈ G.neighborFinset (F.orbVert i t), F.liftV0 w u) = F.v0AdjMul w (Sum.inr i) := by
  have hflt : ∑ u ∈ G.neighborFinset (F.orbVert i t), F.liftV0 w u =
      ∑ u : V, if G.Adj (F.orbVert i t) u then F.liftV0 w u else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  rw [hflt, F.sum_univ_split, mul_add, Case2Frame.v0AdjMul, Fintype.sum_sum_type]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [F.liftV0_fix]
    by_cases hi : i.val / 4 = r.val
    · have hadj : G.Adj (F.orbVert i t) (F.fix r) :=
        ((F.fix_adj_orbVert r i t).mpr hi).symm
      simp [Case2Frame.v0Adj, hi, hadj]
    · have hna : ¬ G.Adj (F.orbVert i t) (F.fix r) := fun h =>
        hi ((F.fix_adj_orbVert r i t).mp h.symm)
      simp [Case2Frame.v0Adj, hi, hna]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [F.liftV0_orbVert]
    have hcard : (∑ s : Fin 3, if G.Adj (F.orbVert i t) (F.orbVert j s) then w (Sum.inr j) else 0) =
        (F.Q i j : ℤ) * w (Sum.inr j) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hbij : (Finset.univ.filter fun s : Fin 3 => G.Adj (F.orbVert i t) (F.orbVert j s)).card =
          (G.neighborFinset (F.orbVert i t) ∩ F.orb j).card := by
        refine Finset.card_bij (fun s _ => F.orbVert j s) ?_
          (fun _ _ _ _ h => (F.orbVert_inj h).2) ?_
        · intro s hs
          exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hs).2,
             Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        · intro u hu
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).2
          exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hu).1⟩, rfl⟩
      rw [hbij, F.Q_shift_inv i j t]
    rw [hcard, Case2Frame.v0Adj, mul_assoc]

private lemma Case2Frame.liftV0_adj_quad (w : Fin 3 ⊕ Fin 32 → ℤ) :
    ∑ v : V, ∑ u ∈ G.neighborFinset v, F.liftV0 w v * F.liftV0 w u = F.v0AdjQuad w := by
  have hfac : ∀ v : V, ∑ u ∈ G.neighborFinset v, F.liftV0 w v * F.liftV0 w u =
      F.liftV0 w v * ∑ u ∈ G.neighborFinset v, F.liftV0 w u := fun v => (Finset.mul_sum ..).symm
  simp_rw [hfac]
  rw [F.sum_univ_split, Case2Frame.v0AdjQuad, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [F.liftV0_fix, F.liftV0_nb_sum_fix]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hconst : ∀ t : Fin 3,
        ∑ u ∈ G.neighborFinset (F.orbVert i t), F.liftV0 w u =
          ∑ u ∈ G.neighborFinset (F.orbVert i 0), F.liftV0 w u := by
      intro t
      have h1 := F.liftV0_nb_sum_orbVert w i t
      have h0 := F.liftV0_nb_sum_orbVert w i 0
      omega
    simp_rw [F.liftV0_orbVert, hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h0 := F.liftV0_nb_sum_orbVert w i 0
    push_cast
    rw [← h0]
    ring

/-- **Universal Case-2 Zero-`√3` `35 × 35` `V₀` `M₋` PSD & Global Kernel-Lift Theorem:**
For **ANY** Conway-99 graph with a `Case2Frame` (`Fix(g) ≅ K₃`) and **ANY** integer vector
`w : Fin 3 ⊕ Fin 32 → ℤ`:
1. `0 ≤ wᵀ (27 G - 9 A + d dᵀ) w` and `0 ≤ wᵀ (297 G - 99 A + 11 d dᵀ) w`, and
2. `wᵀ (27 G - 9 A + d dᵀ) w = 0` (equivalently `wᵀ (297 G - 99 A + 11 d dᵀ) w = 0`)
   **if and only if** `((27 G - 9 A + d dᵀ) w)_x = 0` for all `35` coordinates `x : Fin 3 ⊕ Fin 32`. -/
theorem case2_v0_mminus_psd_and_kernel_lift (w : Fin 3 ⊕ Fin 32 → ℤ) :
    0 ≤ F.v0MMinusQuad w ∧
    0 ≤ F.v0MMinus99Quad w ∧
    (F.v0MMinusQuad w = 0 ↔ ∀ x : Fin 3 ⊕ Fin 32, F.v0MMinusRow w x = 0) ∧
    (F.v0MMinus99Quad w = 0 ↔ ∀ x : Fin 3 ⊕ Fin 32, 11 * F.v0MMinusRow w x = 0) := by
  obtain ⟨hpsd, hiff, _⟩ := conway99_mminus_psd_and_kernel_lift_int F.hG (F.liftV0 w)
  rw [F.liftV0_sum, F.liftV0_sum_sq, F.liftV0_adj_quad] at hpsd hiff
  have hq : 9 * (3 * case2V0GramQuad w - F.v0AdjQuad w) + case2V0LinearSum w * case2V0LinearSum w =
      F.v0MMinusQuad w := by
    dsimp only [Case2Frame.v0MMinusQuad]; ring
  have hq99 : F.v0MMinus99Quad w = 11 * F.v0MMinusQuad w := by
    dsimp only [Case2Frame.v0MMinus99Quad, Case2Frame.v0MMinusQuad]; ring
  rw [hq] at hpsd hiff
  have hrow_iff :
      (∀ v : V, 9 * (3 * F.liftV0 w v - ∑ u ∈ G.neighborFinset v, F.liftV0 w u) +
          case2V0LinearSum w = 0) ↔
      ∀ x : Fin 3 ⊕ Fin 32, F.v0MMinusRow w x = 0 := by
    constructor
    · intro hall x
      rcases x with r | i
      · have hr := hall (F.fix r)
        rw [F.liftV0_fix, F.liftV0_nb_sum_fix] at hr
        dsimp only [Case2Frame.v0MMinusRow, case2V0Weight]
        linarith
      · have hi := hall (F.orbVert i 0)
        rw [F.liftV0_orbVert] at hi
        have h3 := F.liftV0_nb_sum_orbVert w i 0
        dsimp only [Case2Frame.v0MMinusRow, case2V0Weight]
        linarith
    · intro hall v
      obtain ⟨y, rfl⟩ := F.vertEquiv.surjective v
      rcases y with r | ⟨i, t⟩
      · have hr := hall (Sum.inl r)
        rw [F.vertEquiv_inl, F.liftV0_fix, F.liftV0_nb_sum_fix]
        dsimp only [Case2Frame.v0MMinusRow, case2V0Weight] at hr
        linarith
      · have hi := hall (Sum.inr i)
        rw [F.vertEquiv_inr, F.liftV0_orbVert]
        have h3 := F.liftV0_nb_sum_orbVert w i t
        dsimp only [Case2Frame.v0MMinusRow, case2V0Weight] at hi
        linarith
  have hmain : F.v0MMinusQuad w = 0 ↔ ∀ x : Fin 3 ⊕ Fin 32, F.v0MMinusRow w x = 0 :=
    hiff.trans hrow_iff
  refine ⟨hpsd, by linarith, hmain, ?_⟩
  rw [hq99]
  constructor
  · intro h0 x; have := hmain.mp (by omega) x; omega
  · intro hall; have := hmain.mpr (fun x => by have := hall x; omega); omega

/-- **Universal Case-2 Zero-`√3` `35 × 35` `V₀` `M₊` PSD & Global Kernel-Lift Theorem:**
For **ANY** Conway-99 graph with a `Case2Frame` (`Fix(g) ≅ K₃`) and **ANY** integer vector
`w : Fin 3 ⊕ Fin 32 → ℤ`:
1. `0 ≤ wᵀ (44 G + 11 A - 2 d dᵀ) w`, and
2. `wᵀ (44 G + 11 A - 2 d dᵀ) w = 0` **if and only if**
   `((44 G + 11 A - 2 d dᵀ) w)_x = 0` for all `35` coordinates `x : Fin 3 ⊕ Fin 32`. -/
theorem case2_v0_mplus_psd_and_kernel_lift (w : Fin 3 ⊕ Fin 32 → ℤ) :
    0 ≤ F.v0MPlusQuad w ∧
    (F.v0MPlusQuad w = 0 ↔ ∀ x : Fin 3 ⊕ Fin 32, F.v0MPlusRow w x = 0) := by
  obtain ⟨hpsd, hiff⟩ := conway99_mplus_psd_and_kernel_lift_int F.hG (F.liftV0 w)
  rw [F.liftV0_sum, F.liftV0_sum_sq, F.liftV0_adj_quad] at hpsd hiff
  have hq : 11 * (4 * case2V0GramQuad w + F.v0AdjQuad w) -
      2 * (case2V0LinearSum w * case2V0LinearSum w) = F.v0MPlusQuad w := by
    dsimp only [Case2Frame.v0MPlusQuad]; ring
  rw [hq] at hpsd hiff
  have hrow_iff :
      (∀ v : V, 11 * (4 * F.liftV0 w v + ∑ u ∈ G.neighborFinset v, F.liftV0 w u) =
          2 * case2V0LinearSum w) ↔
      ∀ x : Fin 3 ⊕ Fin 32, F.v0MPlusRow w x = 0 := by
    constructor
    · intro hall x
      rcases x with r | i
      · have hr := hall (F.fix r)
        rw [F.liftV0_fix, F.liftV0_nb_sum_fix] at hr
        dsimp only [Case2Frame.v0MPlusRow, case2V0Weight]
        linarith
      · have hi := hall (F.orbVert i 0)
        rw [F.liftV0_orbVert] at hi
        have h3 := F.liftV0_nb_sum_orbVert w i 0
        dsimp only [Case2Frame.v0MPlusRow, case2V0Weight]
        linarith
    · intro hall v
      obtain ⟨y, rfl⟩ := F.vertEquiv.surjective v
      rcases y with r | ⟨i, t⟩
      · have hr := hall (Sum.inl r)
        rw [F.vertEquiv_inl, F.liftV0_fix, F.liftV0_nb_sum_fix]
        dsimp only [Case2Frame.v0MPlusRow, case2V0Weight] at hr
        linarith
      · have hi := hall (Sum.inr i)
        rw [F.vertEquiv_inr, F.liftV0_orbVert]
        have h3 := F.liftV0_nb_sum_orbVert w i t
        dsimp only [Case2Frame.v0MPlusRow, case2V0Weight] at hi
        linarith
  exact ⟨hpsd, hiff.trans hrow_iff⟩

/-! ### Section 2: Exact `15`-Coordinate `Fix ∪ U` Kernels (`dim ker(M_±|_{15}) ≥ 3`) -/

/-- Closed-neighborhood `M₋` kernel vector `z_{f_r} = 4 e_{f_r} + 1_{N(f_r)}` in `V₀` coordinates
(supported strictly on `Fix(3) ∪ U(12)`). -/
def case2ZFix (r : Fin 3) : Fin 3 ⊕ Fin 32 → ℤ
  | Sum.inl s => if s = r then 4 else 1
  | Sum.inr i => if i.val / 4 = r.val then 1 else 0

/-- Closed-neighborhood `M₊` kernel vector `w_{f_r} = -3 e_{f_r} + 1_{N(f_r)}` in `V₀` coordinates
(supported strictly on `Fix(3) ∪ U(12)`). -/
def case2WFix (r : Fin 3) : Fin 3 ⊕ Fin 32 → ℤ
  | Sum.inl s => if s = r then -3 else 1
  | Sum.inr i => if i.val / 4 = r.val then 1 else 0

/-- Embedding `Fin 15 → Fin 3 ⊕ Fin 32` indexing `Fix(3)` (`0..2`) and `U(12)` (`3..14`). -/
def case2Idx15 (k : Fin 15) : Fin 3 ⊕ Fin 32 :=
  if hk : k.val < 3 then Sum.inl ⟨k.val, hk⟩ else Sum.inr ⟨k.val - 3, by omega⟩

/-- Zero-pad a `15`-coordinate vector on `Fix(3) ∪ U(12)` to all `35` `V₀` coordinates. -/
def case2Lift15 (y : Fin 15 → ℤ) : Fin 3 ⊕ Fin 32 → ℤ
  | Sum.inl r => y ⟨r.val, by omega⟩
  | Sum.inr i => if hi : i.val < 12 then y ⟨3 + i.val, by omega⟩ else 0

/-- Exact `15 × 15` `ℚ`-matrix `M₋|_{15} = 297 G₁₅ - 99 A₁₅ + 11 d₁₅ d₁₅ᵀ` on `Fix(3) ∪ U(12)`. -/
def Case2Frame.v0MMinus15Mat : Matrix (Fin 15) (Fin 15) ℚ :=
  fun k l =>
    (if k = l then 297 * (case2V0Weight (case2Idx15 k) : ℚ) else 0) -
    99 * (F.v0Adj (case2Idx15 k) (case2Idx15 l) : ℚ) +
    11 * (case2V0Weight (case2Idx15 k) : ℚ) * (case2V0Weight (case2Idx15 l) : ℚ)

/-- Exact `15 × 15` `ℚ`-matrix `M₊|_{15} = 44 G₁₅ + 11 A₁₅ - 2 d₁₅ d₁₅ᵀ` on `Fix(3) ∪ U(12)`. -/
def Case2Frame.v0MPlus15Mat : Matrix (Fin 15) (Fin 15) ℚ :=
  fun k l =>
    (if k = l then 44 * (case2V0Weight (case2Idx15 k) : ℚ) else 0) +
    11 * (F.v0Adj (case2Idx15 k) (case2Idx15 l) : ℚ) -
    2 * (case2V0Weight (case2Idx15 k) : ℚ) * (case2V0Weight (case2Idx15 l) : ℚ)

private lemma case2Idx15_inj : Function.Injective case2Idx15 := by
  intro k₁ k₂ h
  dsimp only [case2Idx15] at h
  by_cases h1 : k₁.val < 3 <;> by_cases h2 : k₂.val < 3
  · rw [dite_eq_left h1, dite_eq_left h2] at h
    exact Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) (Sum.inl.inj h))
  · rw [dite_eq_left h1, dite_eq_right h2] at h; cases h
  · rw [dite_eq_right h1, dite_eq_left h2] at h; cases h
  · rw [dite_eq_right h1, dite_eq_right h2] at h
    have hv := congrArg (Fin.val : Fin 32 → ℕ) (Sum.inr.inj h)
    dsimp at hv
    exact Fin.ext (by omega)

private lemma sum_fin15_eq_sum_v0_of_zero {α : Type*} [AddCommMonoid α]
    (g35 : Fin 3 ⊕ Fin 32 → α) (hzero : ∀ i : Fin 32, 12 ≤ i.val → g35 (Sum.inr i) = 0) :
    ∑ l : Fin 15, g35 (case2Idx15 l) = ∑ y : Fin 3 ⊕ Fin 32, g35 y := by
  rw [← Finset.sum_image (f := g35) (g := case2Idx15) (fun _ _ _ _ h => case2Idx15_inj h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hnot => ?_
  rcases y with r | i
  · exfalso; apply hnot
    refine Finset.mem_image.mpr ⟨⟨r.val, by omega⟩, Finset.mem_univ _, ?_⟩
    simp [case2Idx15, r.isLt]
  · by_cases hi : i.val < 12
    · exfalso; apply hnot
      refine Finset.mem_image.mpr ⟨⟨3 + i.val, by omega⟩, Finset.mem_univ _, ?_⟩
      simp [case2Idx15, show ¬ (3 + i.val < 3) by omega]
    · exact hzero i (by omega)

private lemma case2Lift15_idx (y : Fin 15 → ℤ) (l : Fin 15) :
    case2Lift15 y (case2Idx15 l) = y l := by
  dsimp only [case2Idx15]
  split_ifs with hl
  · rfl
  · dsimp only [case2Lift15]
    have hlt : l.val - 3 < 12 := by omega
    rw [dite_eq_left hlt]
    congr 1; apply Fin.ext; dsimp; omega

private lemma Case2Frame.v0MMinus15Mat_mulVec_int (y : Fin 15 → ℤ) (k : Fin 15) :
    (F.v0MMinus15Mat *ᵥ (fun l => (y l : ℚ))) k =
      ((11 * F.v0MMinusRow (case2Lift15 y) (case2Idx15 k) : ℤ) : ℚ) := by
  simp only [Matrix.mulVec, dotProduct, Case2Frame.v0MMinus15Mat]
  have h1 : ∀ l : Fin 15,
      ((if k = l then 297 * (case2V0Weight (case2Idx15 k) : ℚ) else 0) -
        99 * (F.v0Adj (case2Idx15 k) (case2Idx15 l) : ℚ) +
        11 * (case2V0Weight (case2Idx15 k) : ℚ) * (case2V0Weight (case2Idx15 l) : ℚ)) * (y l : ℚ) =
      (if k = l then 297 * (case2V0Weight (case2Idx15 k) : ℚ) * (y l : ℚ) else 0) -
        99 * ((F.v0Adj (case2Idx15 k) (case2Idx15 l) : ℚ) * (y l : ℚ)) +
        11 * (case2V0Weight (case2Idx15 k) : ℚ) *
          ((case2V0Weight (case2Idx15 l) : ℚ) * (y l : ℚ)) := fun l => by
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hAdj : (∑ l : Fin 15, (F.v0Adj (case2Idx15 k) (case2Idx15 l) : ℚ) * (y l : ℚ)) =
      (F.v0AdjMul (case2Lift15 y) (case2Idx15 k) : ℚ) := by
    have hpt : ∀ l : Fin 15, (F.v0Adj (case2Idx15 k) (case2Idx15 l) : ℚ) * (y l : ℚ) =
        ((F.v0Adj (case2Idx15 k) (case2Idx15 l) * case2Lift15 y (case2Idx15 l) : ℤ) : ℚ) := by
      intro l; rw [case2Lift15_idx]; push_cast; rfl
    simp_rw [hpt, ← Int.cast_sum]
    congr 1
    exact sum_fin15_eq_sum_v0_of_zero
      (fun z => F.v0Adj (case2Idx15 k) z * case2Lift15 y z)
      (fun i hi => by simp [case2Lift15, show ¬ i.val < 12 by omega])
  have hLin : (∑ l : Fin 15, (case2V0Weight (case2Idx15 l) : ℚ) * (y l : ℚ)) =
      (case2V0LinearSum (case2Lift15 y) : ℚ) := by
    have hpt : ∀ l : Fin 15, (case2V0Weight (case2Idx15 l) : ℚ) * (y l : ℚ) =
        ((case2V0Weight (case2Idx15 l) * case2Lift15 y (case2Idx15 l) : ℤ) : ℚ) := by
      intro l; rw [case2Lift15_idx]; push_cast; rfl
    simp_rw [hpt, ← Int.cast_sum]
    exact congrArg (Int.cast : ℤ → ℚ) (sum_fin15_eq_sum_v0_of_zero
      (fun z => case2V0Weight z * case2Lift15 y z)
      (fun i hi => by simp [case2Lift15, show ¬ i.val < 12 by omega]))
  rw [hAdj, hLin, ← case2Lift15_idx y k]
  dsimp only [Case2Frame.v0MMinusRow]
  push_cast; ring

private lemma Case2Frame.v0MPlus15Mat_mulVec_int (y : Fin 15 → ℤ) (k : Fin 15) :
    (F.v0MPlus15Mat *ᵥ (fun l => (y l : ℚ))) k =
      ((F.v0MPlusRow (case2Lift15 y) (case2Idx15 k) : ℤ) : ℚ) := by
  simp only [Matrix.mulVec, dotProduct, Case2Frame.v0MPlus15Mat]
  have h1 : ∀ l : Fin 15,
      ((if k = l then 44 * (case2V0Weight (case2Idx15 k) : ℚ) else 0) +
        11 * (F.v0Adj (case2Idx15 k) (case2Idx15 l) : ℚ) -
        2 * (case2V0Weight (case2Idx15 k) : ℚ) * (case2V0Weight (case2Idx15 l) : ℚ)) * (y l : ℚ) =
      (if k = l then 44 * (case2V0Weight (case2Idx15 k) : ℚ) * (y l : ℚ) else 0) +
        11 * ((F.v0Adj (case2Idx15 k) (case2Idx15 l) : ℚ) * (y l : ℚ)) -
        2 * (case2V0Weight (case2Idx15 k) : ℚ) *
          ((case2V0Weight (case2Idx15 l) : ℚ) * (y l : ℚ)) := fun l => by
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hAdj : (∑ l : Fin 15, (F.v0Adj (case2Idx15 k) (case2Idx15 l) : ℚ) * (y l : ℚ)) =
      (F.v0AdjMul (case2Lift15 y) (case2Idx15 k) : ℚ) := by
    have hpt : ∀ l : Fin 15, (F.v0Adj (case2Idx15 k) (case2Idx15 l) : ℚ) * (y l : ℚ) =
        ((F.v0Adj (case2Idx15 k) (case2Idx15 l) * case2Lift15 y (case2Idx15 l) : ℤ) : ℚ) := by
      intro l; rw [case2Lift15_idx]; push_cast; rfl
    simp_rw [hpt, ← Int.cast_sum]
    congr 1
    exact sum_fin15_eq_sum_v0_of_zero
      (fun z => F.v0Adj (case2Idx15 k) z * case2Lift15 y z)
      (fun i hi => by simp [case2Lift15, show ¬ i.val < 12 by omega])
  have hLin : (∑ l : Fin 15, (case2V0Weight (case2Idx15 l) : ℚ) * (y l : ℚ)) =
      (case2V0LinearSum (case2Lift15 y) : ℚ) := by
    have hpt : ∀ l : Fin 15, (case2V0Weight (case2Idx15 l) : ℚ) * (y l : ℚ) =
        ((case2V0Weight (case2Idx15 l) * case2Lift15 y (case2Idx15 l) : ℤ) : ℚ) := by
      intro l; rw [case2Lift15_idx]; push_cast; rfl
    simp_rw [hpt, ← Int.cast_sum]
    exact congrArg (Int.cast : ℤ → ℚ) (sum_fin15_eq_sum_v0_of_zero
      (fun z => case2V0Weight z * case2Lift15 y z)
      (fun i hi => by simp [case2Lift15, show ¬ i.val < 12 by omega]))
  rw [hAdj, hLin, ← case2Lift15_idx y k]
  dsimp only [Case2Frame.v0MPlusRow]
  push_cast; ring

/-- **Universal Closed-Neighborhood `15`-Coord Kernels (`z_{f_r} ∈ ker M₋`, `w_{f_r} ∈ ker M₊`):**
For **ANY** `Case2Frame` and every `r ∈ Fin 3`, `case2ZFix r` and `case2WFix r` are supported
strictly on `Fix(3) ∪ U(12)` and annihilate `M₋` and `M₊` globally on all `35` coordinates. -/
theorem case2_fixNbhd_kernels_global (r : Fin 3) :
    (∀ i : Fin 32, 12 ≤ i.val → case2ZFix r (Sum.inr i) = 0) ∧
    (∀ i : Fin 32, 12 ≤ i.val → case2WFix r (Sum.inr i) = 0) ∧
    case2V0LinearSum (case2ZFix r) = 18 ∧
    F.v0MMinusQuad (case2ZFix r) = 0 ∧
    (∀ x : Fin 3 ⊕ Fin 32, F.v0MMinusRow (case2ZFix r) x = 0) ∧
    case2V0LinearSum (case2WFix r) = 11 ∧
    F.v0MPlusQuad (case2WFix r) = 0 ∧
    (∀ x : Fin 3 ⊕ Fin 32, F.v0MPlusRow (case2WFix r) x = 0) := by
  have hz_supp : ∀ i : Fin 32, 12 ≤ i.val → case2ZFix r (Sum.inr i) = 0 := fun i hi => by
    dsimp only [case2ZFix]; rw [ite_eq_right (by omega)]
  have hw_supp : ∀ i : Fin 32, 12 ≤ i.val → case2WFix r (Sum.inr i) = 0 := fun i hi => by
    dsimp only [case2WFix]; rw [ite_eq_right (by omega)]
  have hliftZ : F.liftV0 (case2ZFix r) =
      fun v => if v = F.fix r then 4 else if G.Adj (F.fix r) v then 1 else 0 := by
    funext v
    obtain ⟨y, rfl⟩ := F.vertEquiv.surjective v
    rcases y with s | ⟨i, t⟩
    · rw [F.vertEquiv_inl, F.liftV0_fix]
      dsimp only [case2ZFix]
      by_cases hsr : s = r
      · subst hsr; simp
      · have hne : F.fix s ≠ F.fix r := fun h => hsr (F.fix_inj h)
        simp [hsr, hne, F.fix_adj r s (Ne.symm hsr)]
    · rw [F.vertEquiv_inr, F.liftV0_orbVert]
      dsimp only [case2ZFix]
      have hne : F.orbVert i t ≠ F.fix r := (F.fix_ne_orbVert r i t).symm
      rw [ite_eq_right hne]
      by_cases hi : i.val / 4 = r.val
      · simp [hi, (F.fix_adj_orbVert r i t).mpr hi]
      · have hna : ¬ G.Adj (F.fix r) (F.orbVert i t) := fun h =>
          hi ((F.fix_adj_orbVert r i t).mp h)
        simp [hi, hna]
  have hliftW : F.liftV0 (case2WFix r) =
      fun v => if v = F.fix r then -3 else if G.Adj (F.fix r) v then 1 else 0 := by
    funext v
    obtain ⟨y, rfl⟩ := F.vertEquiv.surjective v
    rcases y with s | ⟨i, t⟩
    · rw [F.vertEquiv_inl, F.liftV0_fix]
      dsimp only [case2WFix]
      by_cases hsr : s = r
      · subst hsr; simp
      · have hne : F.fix s ≠ F.fix r := fun h => hsr (F.fix_inj h)
        simp [hsr, hne, F.fix_adj r s (Ne.symm hsr)]
    · rw [F.vertEquiv_inr, F.liftV0_orbVert]
      dsimp only [case2WFix]
      have hne : F.orbVert i t ≠ F.fix r := (F.fix_ne_orbVert r i t).symm
      rw [ite_eq_right hne]
      by_cases hi : i.val / 4 = r.val
      · simp [hi, (F.fix_adj_orbVert r i t).mpr hi]
      · have hna : ¬ G.Adj (F.fix r) (F.orbVert i t) := fun h =>
          hi ((F.fix_adj_orbVert r i t).mp h)
        simp [hi, hna]
  obtain ⟨hS_hi, hKer_hi, hS_lo, hKer_lo⟩ := conway99_closedNbhd_mminus_mplus_kernels F.hG (F.fix r)
  have hZ_sum : case2V0LinearSum (case2ZFix r) = 18 := by
    rw [← F.liftV0_sum, hliftZ]; exact hS_hi
  have hW_sum : case2V0LinearSum (case2WFix r) = 11 := by
    rw [← F.liftV0_sum, hliftW]; exact hS_lo
  have hZ_row : ∀ x : Fin 3 ⊕ Fin 32, F.v0MMinusRow (case2ZFix r) x = 0 := by
    intro x
    rcases x with s | i
    · have h := hKer_hi (F.fix s)
      rw [← hliftZ, F.liftV0_fix, F.liftV0_nb_sum_fix] at h
      dsimp only [Case2Frame.v0MMinusRow, case2V0Weight]; rw [hZ_sum]; linarith
    · have h := hKer_hi (F.orbVert i 0)
      rw [← hliftZ, F.liftV0_orbVert] at h
      have h3 := F.liftV0_nb_sum_orbVert (case2ZFix r) i 0
      dsimp only [Case2Frame.v0MMinusRow, case2V0Weight]; rw [hZ_sum]; linarith
  have hW_row : ∀ x : Fin 3 ⊕ Fin 32, F.v0MPlusRow (case2WFix r) x = 0 := by
    intro x
    rcases x with s | i
    · have h := hKer_lo (F.fix s)
      rw [← hliftW, F.liftV0_fix, F.liftV0_nb_sum_fix] at h
      dsimp only [Case2Frame.v0MPlusRow, case2V0Weight]; rw [hW_sum]; linarith
    · have h := hKer_lo (F.orbVert i 0)
      rw [← hliftW, F.liftV0_orbVert] at h
      have h3 := F.liftV0_nb_sum_orbVert (case2WFix r) i 0
      dsimp only [Case2Frame.v0MPlusRow, case2V0Weight]; rw [hW_sum]; linarith
  have hZ_quad : F.v0MMinusQuad (case2ZFix r) = 0 :=
    (case2_v0_mminus_psd_and_kernel_lift F (case2ZFix r)).2.2.1.mpr hZ_row
  have hW_quad : F.v0MPlusQuad (case2WFix r) = 0 :=
    (case2_v0_mplus_psd_and_kernel_lift F (case2WFix r)).2.mpr hW_row
  exact ⟨hz_supp, hw_supp, hZ_sum, hZ_quad, hZ_row, hW_sum, hW_quad, hW_row⟩

private def case2ZFix15 (r : Fin 3) (k : Fin 15) : ℤ := case2ZFix r (case2Idx15 k)

private def case2WFix15 (r : Fin 3) (k : Fin 15) : ℤ := case2WFix r (case2Idx15 k)

private lemma case2Lift15_zFix15 (r : Fin 3) :
    case2Lift15 (case2ZFix15 r) = case2ZFix r := by
  funext x
  rcases x with s | i
  · dsimp only [case2Lift15, case2ZFix15, case2Idx15]
    rw [dite_eq_left s.isLt]
  · dsimp only [case2Lift15, case2ZFix15, case2Idx15]
    by_cases hi : i.val < 12
    · rw [dite_eq_left hi, dite_eq_right (by omega)]
      simp [case2ZFix, show 3 + i.val - 3 = i.val by omega]
    · rw [dite_eq_right hi]; dsimp only [case2ZFix]; rw [ite_eq_right (by omega)]

private lemma case2Lift15_wFix15 (r : Fin 3) :
    case2Lift15 (case2WFix15 r) = case2WFix r := by
  funext x
  rcases x with s | i
  · dsimp only [case2Lift15, case2WFix15, case2Idx15]
    rw [dite_eq_left s.isLt]
  · dsimp only [case2Lift15, case2WFix15, case2Idx15]
    by_cases hi : i.val < 12
    · rw [dite_eq_left hi, dite_eq_right (by omega)]
      simp [case2WFix, show 3 + i.val - 3 = i.val by omega]
    · rw [dite_eq_right hi]; dsimp only [case2WFix]; rw [ite_eq_right (by omega)]

private lemma Case2Frame.v0MMinus15_zFix_zero (r : Fin 3) :
    F.v0MMinus15Mat *ᵥ (fun k => (case2ZFix15 r k : ℚ)) = 0 := by
  funext k
  rw [F.v0MMinus15Mat_mulVec_int, case2Lift15_zFix15]
  have h0 := (case2_fixNbhd_kernels_global F r).2.2.2.2.1 (case2Idx15 k)
  simp [h0]

private lemma Case2Frame.v0MPlus15_wFix_zero (r : Fin 3) :
    F.v0MPlus15Mat *ᵥ (fun k => (case2WFix15 r k : ℚ)) = 0 := by
  funext k
  rw [F.v0MPlus15Mat_mulVec_int, case2Lift15_wFix15]
  have h0 := (case2_fixNbhd_kernels_global F r).2.2.2.2.2.2.2 (case2Idx15 k)
  simp [h0]

/-- **Universal `15`-Coordinate Kernel Dimension Lower Bounds (`dim ker(M_±|_{15}) ≥ 3`):**
For **ANY** `Case2Frame`, both `M₋|_{15} = 297 G₁₅ - 99 A₁₅ + 11 d₁₅ d₁₅ᵀ` and
`M₊|_{15} = 44 G₁₅ + 11 A₁₅ - 2 d₁₅ d₁₅ᵀ` have `ℚ`-kernel dimension at least `3`. -/
theorem case2_finrank_ker15_ge_three :
    3 ≤ Module.finrank ℚ (LinearMap.ker F.v0MMinus15Mat.mulVecLin) ∧
    3 ≤ Module.finrank ℚ (LinearMap.ker F.v0MPlus15Mat.mulVecLin) := by
  let φM : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 15 → ℚ) :=
    { toFun := fun c k => ∑ r : Fin 3, c r * (case2ZFix15 r k : ℚ)
      map_add' := fun a b => by funext k; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun s a => by
        funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  let φP : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 15 → ℚ) :=
    { toFun := fun c k => ∑ r : Fin 3, c r * (case2WFix15 r k : ℚ)
      map_add' := fun a b => by funext k; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun s a => by
        funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hφM_inj : Function.Injective φM := by
    intro a b hab
    funext s
    have hk := congrFun hab ⟨3 + 4 * s.val, by omega⟩
    dsimp only [φM] at hk
    fin_cases s <;>
      simpa [Fin.sum_univ_three, case2ZFix15, case2ZFix, case2Idx15] using hk
  have hφP_inj : Function.Injective φP := by
    intro a b hab
    funext s
    have hk := congrFun hab ⟨3 + 4 * s.val, by omega⟩
    dsimp only [φP] at hk
    fin_cases s <;>
      simpa [Fin.sum_univ_three, case2WFix15, case2WFix, case2Idx15] using hk
  have hφM_sub : LinearMap.range φM ≤ LinearMap.ker F.v0MMinus15Mat.mulVecLin := by
    rintro y ⟨c, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hlin : φM c = ∑ r : Fin 3, c r • (fun k => (case2ZFix15 r k : ℚ)) := by
      funext k; simp [φM, Finset.sum_apply, smul_eq_mul]
    rw [hlin, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Matrix.mulVec_smul, F.v0MMinus15_zFix_zero r, smul_zero]
  have hφP_sub : LinearMap.range φP ≤ LinearMap.ker F.v0MPlus15Mat.mulVecLin := by
    rintro y ⟨c, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hlin : φP c = ∑ r : Fin 3, c r • (fun k => (case2WFix15 r k : ℚ)) := by
      funext k; simp [φP, Finset.sum_apply, smul_eq_mul]
    rw [hlin, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Matrix.mulVec_smul, F.v0MPlus15_wFix_zero r, smul_zero]
  have hM : 3 ≤ Module.finrank ℚ (LinearMap.ker F.v0MMinus15Mat.mulVecLin) := by
    calc (3 : ℕ) = Module.finrank ℚ (Fin 3 → ℚ) := (Module.finrank_fin_fun ℚ).symm
      _ = Module.finrank ℚ (LinearMap.range φM) := (LinearEquiv.ofInjective φM hφM_inj).finrank_eq
      _ ≤ Module.finrank ℚ (LinearMap.ker F.v0MMinus15Mat.mulVecLin) := Submodule.finrank_mono hφM_sub
  have hP : 3 ≤ Module.finrank ℚ (LinearMap.ker F.v0MPlus15Mat.mulVecLin) := by
    calc (3 : ℕ) = Module.finrank ℚ (Fin 3 → ℚ) := (Module.finrank_fin_fun ℚ).symm
      _ = Module.finrank ℚ (LinearMap.range φP) := (LinearEquiv.ofInjective φP hφP_inj).finrank_eq
      _ ≤ Module.finrank ℚ (LinearMap.ker F.v0MPlus15Mat.mulVecLin) := Submodule.finrank_mono hφP_sub
  exact ⟨hM, hP⟩

/-! ### Section 3: 4th Global Kernel `v₄ = 1_{C₊} - 1_{C₋}` on Disconnected `U`-Graphs -/

/-- All `12` neighborhood orbits `U = U₀ ∪ U₁ ∪ U₂ = {0..11}`. -/
def uAll : Finset (Fin 32) :=
  Finset.univ.filter fun i : Fin 32 => i.val < 12

/-- Signed component indicator `v₄ = 1_C - 1_{U \ C}` supported strictly on `U = {0..11}`. -/
def case2V4 (C : Finset (Fin 32)) : Fin 3 ⊕ Fin 32 → ℤ
  | Sum.inl _ => 0
  | Sum.inr i => if i.val < 12 then if i ∈ C then 1 else -1 else 0

private lemma uAll_eq_biUnion :
    uAll = uBlock 0 ∪ uBlock 1 ∪ uBlock 2 := by
  ext i
  simp only [uAll, uBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  change i.val < 12 ↔ (i.val / 4 = 0 ∨ i.val / 4 = 1) ∨ i.val / 4 = 2
  omega

private lemma uAll_card : uAll.card = 12 := by
  have : uAll = Finset.univ.filter (fun i : Fin 32 => i.val < 12) := rfl
  rw [this]; decide

private lemma uBlock_disj_01 : Disjoint (uBlock 0) (uBlock 1) := by
  rw [Finset.disjoint_left]; intro i h1 h2
  simp only [uBlock, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega

private lemma uBlock_disj_01_2 : Disjoint (uBlock 0 ∪ uBlock 1) (uBlock 2) := by
  rw [Finset.disjoint_left]; intro i h1 h2
  simp only [uBlock, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega

private lemma sum_uAll_split {α : Type*} [AddCommMonoid α] (f : Fin 32 → α) :
    ∑ j ∈ uAll, f j = (∑ j ∈ uBlock 0, f j) + (∑ j ∈ uBlock 1, f j) + ∑ j ∈ uBlock 2, f j := by
  rw [uAll_eq_biUnion, Finset.sum_union uBlock_disj_01_2, Finset.sum_union uBlock_disj_01]

private lemma sum_uBlock0 {α : Type*} [AddCommMonoid α] (f : Fin 32 → α) :
    ∑ j ∈ uBlock 0, f j = f 0 + (f 1 + (f 2 + f 3)) := by
  have h : uBlock 0 = {0, 1, 2, 3} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma sum_uBlock1 {α : Type*} [AddCommMonoid α] (f : Fin 32 → α) :
    ∑ j ∈ uBlock 1, f j = f 4 + (f 5 + (f 6 + f 7)) := by
  have h : uBlock 1 = {4, 5, 6, 7} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma sum_uBlock2 {α : Type*} [AddCommMonoid α] (f : Fin 32 → α) :
    ∑ j ∈ uBlock 2, f j = f 8 + (f 9 + (f 10 + f 11)) := by
  have h : uBlock 2 = {8, 9, 10, 11} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma sum_uAll_12 {α : Type*} [AddCommMonoid α] (f : Fin 32 → α) :
    ∑ j ∈ uAll, f j =
      (f 0 + (f 1 + (f 2 + f 3))) + (f 4 + (f 5 + (f 6 + f 7))) +
      (f 8 + (f 9 + (f 10 + f 11))) := by
  rw [sum_uAll_split, sum_uBlock0, sum_uBlock1, sum_uBlock2]

private lemma Case2Frame.sum_uAll_Q (i : Fin 32) :
    ∑ j ∈ uAll, F.Q i j = if i.val < 12 then 3 else 6 := by
  rw [sum_uAll_split, F.cardFix 0 i, F.cardFix 1 i, F.cardFix 2 i]
  split_ifs <;> omega

/-- **4th Global Kernel Theorem (`v₄ = 1_{C₊} - 1_{C₋}`) on ANY Disconnected `U`-Graph:**
For **ANY** `Case2Frame` and **ANY** `6`-orbit disconnected component `C ⊆ U` (`Q[i, j] = 0` for
all `i ∈ C, j ∈ U \ C`):
1. `v₄ = 1_C - 1_{U \ C}` satisfies `dᵀ v₄ = 0` and `M₋ v₄ = 0` globally on all `35` coordinates;
2. `|U_r ∩ C| = 2` for every `r ∈ Fin 3` (balanced block split);
3. **`∑_{u ∈ C} Q[u, w] = 3`** and **`∑_{u ∈ U \ C} Q[u, w] = 3`** for **every** outer orbit
   `w ∈ T ∪ I` (`12 ≤ w`);
4. `4 ≤ Module.finrank ℚ (LinearMap.ker F.v0MMinus15Mat.mulVecLin)`. -/
theorem case2_disconnected_u_v4_global_kernel {C : Finset (Fin 32)}
    (hC_sub : C ⊆ uAll) (hC_card : C.card = 6)
    (hC_disc : ∀ i ∈ C, ∀ j ∈ uAll \ C, F.Q i j = 0) :
    case2V0LinearSum (case2V4 C) = 0 ∧
    F.v0MMinusQuad (case2V4 C) = 0 ∧
    (∀ x : Fin 3 ⊕ Fin 32, F.v0MMinusRow (case2V4 C) x = 0) ∧
    (∀ r : Fin 3, (uBlock r ∩ C).card = 2) ∧
    (∀ w : Fin 32, 12 ≤ w.val → (∑ u ∈ C, F.Q u w) = 3 ∧ (∑ u ∈ uAll \ C, F.Q u w) = 3) ∧
    4 ≤ Module.finrank ℚ (LinearMap.ker F.v0MMinus15Mat.mulVecLin) := by
  have hC_lt : ∀ i ∈ C, i.val < 12 := fun i hi => (Finset.mem_filter.mp (hC_sub hi)).2
  have hCm_card : (uAll \ C).card = 6 := by
    have h := Finset.card_sdiff_add_card_eq_card hC_sub
    rw [hC_card, uAll_card] at h; omega
  have hsplitU : ∀ f : Fin 32 → ℤ,
      ∑ i ∈ uAll, f i = (∑ i ∈ C, f i) + ∑ i ∈ uAll \ C, f i := fun f => by
    rw [add_comm, Finset.sum_sdiff hC_sub]
  -- `dᵀ v₄ = 0` and `v₄ᵀ G v₄ = 36`
  have hLin : case2V0LinearSum (case2V4 C) = 0 := by
    rw [case2V0LinearSum, Fintype.sum_sum_type]
    have hfix0 : ∑ r : Fin 3, case2V0Weight (Sum.inl r) * case2V4 C (Sum.inl r) = 0 := by
      simp [case2V4]
    rw [hfix0, zero_add]
    have hsub : ∑ i : Fin 32, case2V0Weight (Sum.inr i) * case2V4 C (Sum.inr i) =
        ∑ i ∈ uAll, case2V0Weight (Sum.inr i) * case2V4 C (Sum.inr i) := by
      rw [← Finset.sum_subset (Finset.subset_univ uAll)]
      intro i _ hi
      have hge : ¬ i.val < 12 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [case2V4, hge]
    rw [hsub, hsplitU]
    have h1 : ∑ i ∈ C, case2V0Weight (Sum.inr i) * case2V4 C (Sum.inr i) = 18 := by
      have hpt : ∀ i ∈ C, case2V0Weight (Sum.inr i) * case2V4 C (Sum.inr i) = (3 : ℤ) :=
        fun i hi => by simp [case2V0Weight, case2V4, hC_lt i hi, hi]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, hC_card]; norm_num
    have h2 : ∑ i ∈ uAll \ C, case2V0Weight (Sum.inr i) * case2V4 C (Sum.inr i) = -18 := by
      have hpt : ∀ i ∈ uAll \ C, case2V0Weight (Sum.inr i) * case2V4 C (Sum.inr i) = (-3 : ℤ) :=
        fun i hi => by
          rcases Finset.mem_sdiff.mp hi with ⟨hiU, hiC⟩
          have hlt : i.val < 12 := (Finset.mem_filter.mp hiU).2
          simp [case2V0Weight, case2V4, hlt, hiC]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, hCm_card]; norm_num
    omega
  have hGram : case2V0GramQuad (case2V4 C) = 36 := by
    rw [case2V0GramQuad, Fintype.sum_sum_type]
    have hfix0 : ∑ r : Fin 3, case2V0Weight (Sum.inl r) *
        (case2V4 C (Sum.inl r) * case2V4 C (Sum.inl r)) = 0 := by
      simp [case2V4]
    rw [hfix0, zero_add]
    have hsub : ∑ i : Fin 32, case2V0Weight (Sum.inr i) *
          (case2V4 C (Sum.inr i) * case2V4 C (Sum.inr i)) =
        ∑ i ∈ uAll, (3 : ℤ) := by
      rw [← Finset.sum_subset (Finset.subset_univ uAll)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : i.val < 12 := (Finset.mem_filter.mp hi).2
        by_cases hiC : i ∈ C <;> simp [case2V0Weight, case2V4, hlt, hiC]
      · intro i _ hi
        have hge : ¬ i.val < 12 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [case2V4, hge]
    rw [hsub, Finset.sum_const, nsmul_eq_mul, uAll_card]; norm_num
  -- Row product `(A v₄)_{O_i}` on any `i : Fin 32`
  have hAdj_inr : ∀ i : Fin 32,
      F.v0AdjMul (case2V4 C) (Sum.inr i) =
        3 * ((∑ j ∈ C, (F.Q i j : ℤ)) - ∑ j ∈ uAll \ C, (F.Q i j : ℤ)) := by
    intro i
    rw [Case2Frame.v0AdjMul, Fintype.sum_sum_type]
    have hfix0 : ∑ r : Fin 3, F.v0Adj (Sum.inr i) (Sum.inl r) * case2V4 C (Sum.inl r) = 0 := by
      simp [case2V4]
    rw [hfix0, zero_add]
    have hsub : ∑ j : Fin 32, F.v0Adj (Sum.inr i) (Sum.inr j) * case2V4 C (Sum.inr j) =
        ∑ j ∈ uAll, F.v0Adj (Sum.inr i) (Sum.inr j) * case2V4 C (Sum.inr j) := by
      rw [← Finset.sum_subset (Finset.subset_univ uAll)]
      intro j _ hj
      have hge : ¬ j.val < 12 := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [case2V4, hge]
    rw [hsub, hsplitU]
    have h1 : ∑ j ∈ C, F.v0Adj (Sum.inr i) (Sum.inr j) * case2V4 C (Sum.inr j) =
        3 * ∑ j ∈ C, (F.Q i j : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [Case2Frame.v0Adj, case2V4, hC_lt j hj, hj]
    have h2 : ∑ j ∈ uAll \ C, F.v0Adj (Sum.inr i) (Sum.inr j) * case2V4 C (Sum.inr j) =
        -(3 * ∑ j ∈ uAll \ C, (F.Q i j : ℤ)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rcases Finset.mem_sdiff.mp hj with ⟨hjU, hjC⟩
      have hlt : j.val < 12 := (Finset.mem_filter.mp hjU).2
      simp [Case2Frame.v0Adj, case2V4, hlt, hjC]
    rw [h1, h2]; ring
  -- Evaluate `v₄ᵀ A v₄ = 108 = 3 * 36`
  have hAdjQuad : F.v0AdjQuad (case2V4 C) = 108 := by
    rw [Case2Frame.v0AdjQuad, Fintype.sum_sum_type]
    have hfix0 : ∑ r : Fin 3, case2V4 C (Sum.inl r) * F.v0AdjMul (case2V4 C) (Sum.inl r) = 0 := by
      simp [case2V4]
    rw [hfix0, zero_add]
    have hsub : ∑ i : Fin 32, case2V4 C (Sum.inr i) * F.v0AdjMul (case2V4 C) (Sum.inr i) =
        ∑ i ∈ uAll, case2V4 C (Sum.inr i) * F.v0AdjMul (case2V4 C) (Sum.inr i) := by
      rw [← Finset.sum_subset (Finset.subset_univ uAll)]
      intro i _ hi
      have hge : ¬ i.val < 12 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [case2V4, hge]
    rw [hsub, hsplitU]
    have h1 : ∑ i ∈ C, case2V4 C (Sum.inr i) * F.v0AdjMul (case2V4 C) (Sum.inr i) = 54 := by
      have hpt : ∀ i ∈ C, case2V4 C (Sum.inr i) * F.v0AdjMul (case2V4 C) (Sum.inr i) = (9 : ℤ) := by
        intro i hi
        rw [hAdj_inr i]
        have hlt := hC_lt i hi
        have hzero : ∑ j ∈ uAll \ C, (F.Q i j : ℤ) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hC_disc i hi j hj]; rfl
        have htot : (∑ j ∈ C, (F.Q i j : ℤ)) + ∑ j ∈ uAll \ C, (F.Q i j : ℤ) = 3 := by
          rw [← hsplitU (fun j => (F.Q i j : ℤ)), ← Nat.cast_sum, F.sum_uAll_Q i, ite_eq_left hlt]
          norm_num
        simp only [case2V4, hlt, hi, ↓reduceIte, one_mul]
        omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, hC_card]; norm_num
    have h2 : ∑ i ∈ uAll \ C, case2V4 C (Sum.inr i) * F.v0AdjMul (case2V4 C) (Sum.inr i) = 54 := by
      have hpt : ∀ i ∈ uAll \ C,
          case2V4 C (Sum.inr i) * F.v0AdjMul (case2V4 C) (Sum.inr i) = (9 : ℤ) := by
        intro i hi
        rcases Finset.mem_sdiff.mp hi with ⟨hiU, hiC⟩
        have hlt : i.val < 12 := (Finset.mem_filter.mp hiU).2
        rw [hAdj_inr i]
        have hzero : ∑ j ∈ C, (F.Q i j : ℤ) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [F.Q_symm i j, hC_disc j hj i hi]; rfl
        have htot : (∑ j ∈ C, (F.Q i j : ℤ)) + ∑ j ∈ uAll \ C, (F.Q i j : ℤ) = 3 := by
          rw [← hsplitU (fun j => (F.Q i j : ℤ)), ← Nat.cast_sum, F.sum_uAll_Q i, ite_eq_left hlt]
          norm_num
        simp only [case2V4, hlt, hiC, ↓reduceIte]
        omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, hCm_card]; norm_num
    omega
  -- Global kernel lift via `case2_v0_mminus_psd_and_kernel_lift`
  have hQuad0 : F.v0MMinusQuad (case2V4 C) = 0 := by
    dsimp only [Case2Frame.v0MMinusQuad]; rw [hGram, hAdjQuad, hLin]; norm_num
  have hRow0 : ∀ x : Fin 3 ⊕ Fin 32, F.v0MMinusRow (case2V4 C) x = 0 :=
    (case2_v0_mminus_psd_and_kernel_lift F (case2V4 C)).2.2.1.mp hQuad0
  -- Consequence 1: `|U_r ∩ C| = 2` from row `x = Sum.inl r`
  have hBal : ∀ r : Fin 3, (uBlock r ∩ C).card = 2 := by
    intro r
    have hr0 := hRow0 (Sum.inl r)
    dsimp only [Case2Frame.v0MMinusRow, case2V0Weight, case2V4] at hr0
    rw [hLin] at hr0
    have hAdj_fix : F.v0AdjMul (case2V4 C) (Sum.inl r) =
        3 * (((uBlock r ∩ C).card : ℤ) - ((uBlock r \ C).card : ℤ)) := by
      rw [Case2Frame.v0AdjMul, Fintype.sum_sum_type]
      have hff : ∑ s : Fin 3, F.v0Adj (Sum.inl r) (Sum.inl s) * case2V4 C (Sum.inl s) = 0 := by
        simp [case2V4]
      rw [hff, zero_add]
      have hsub : ∑ i : Fin 32, F.v0Adj (Sum.inl r) (Sum.inr i) * case2V4 C (Sum.inr i) =
          ∑ i ∈ uBlock r, (3 : ℤ) * (if i ∈ C then 1 else -1) := by
        rw [← Finset.sum_subset (Finset.subset_univ (uBlock r))]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hdiv : i.val / 4 = r.val := (Finset.mem_filter.mp hi).2
          have hlt : i.val < 12 := by omega
          simp [Case2Frame.v0Adj, case2V4, hdiv, hlt]
        · intro i _ hi
          have hndiv : i.val / 4 ≠ r.val := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [Case2Frame.v0Adj, hndiv]
      rw [hsub, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (s := uBlock r) (p := fun i => i ∈ C)]
      have hf1 : (uBlock r).filter (fun i => i ∈ C) = uBlock r ∩ C := by ext i; simp
      have hf2 : (uBlock r).filter (fun i => i ∉ C) = uBlock r \ C := by ext i; simp
      rw [hf1, hf2]
      have hp1 : ∀ i ∈ uBlock r ∩ C, (if i ∈ C then (1 : ℤ) else -1) = 1 :=
        fun i hi => by simp [(Finset.mem_inter.mp hi).2]
      have hp2 : ∀ i ∈ uBlock r \ C, (if i ∈ C then (1 : ℤ) else -1) = -1 :=
        fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
      rw [Finset.sum_congr rfl hp1, Finset.sum_congr rfl hp2, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      ring
    have huCard : (uBlock r).card = 4 := by fin_cases r <;> decide
    have hpart : (uBlock r ∩ C).card + (uBlock r \ C).card = 4 := by
      have := Finset.card_inter_add_card_sdiff (uBlock r) C
      omega
    rw [hAdj_fix] at hr0
    omega
  -- Consequence 2: `∑_{u ∈ C} Q[u, w] = 3` and `∑_{u ∈ U \ C} Q[u, w] = 3` for all `12 ≤ w`
  have hOuter : ∀ w : Fin 32, 12 ≤ w.val →
      (∑ u ∈ C, F.Q u w) = 3 ∧ (∑ u ∈ uAll \ C, F.Q u w) = 3 := by
    intro w hw
    have hw0 := hRow0 (Sum.inr w)
    dsimp only [Case2Frame.v0MMinusRow, case2V0Weight] at hw0
    have hv0 : case2V4 C (Sum.inr w) = 0 := by simp [case2V4, show ¬ w.val < 12 by omega]
    rw [hv0, hLin, hAdj_inr w] at hw0
    have htot : (∑ u ∈ C, F.Q w u) + ∑ u ∈ uAll \ C, F.Q w u = 6 := by
      have h6 := F.sum_uAll_Q w
      rw [ite_eq_right (by omega)] at h6
      rw [← h6, add_comm, Finset.sum_sdiff hC_sub]
    have hsym1 : ∑ u ∈ C, F.Q u w = ∑ u ∈ C, F.Q w u :=
      Finset.sum_congr rfl fun u _ => F.Q_symm u w
    have hsym2 : ∑ u ∈ uAll \ C, F.Q u w = ∑ u ∈ uAll \ C, F.Q w u :=
      Finset.sum_congr rfl fun u _ => F.Q_symm u w
    rw [hsym1, hsym2]
    have hdiff : (∑ j ∈ C, (F.Q w j : ℤ)) = ∑ j ∈ uAll \ C, (F.Q w j : ℤ) := by linarith
    have hdiffCast : ((∑ j ∈ C, F.Q w j : ℕ) : ℤ) = ((∑ j ∈ uAll \ C, F.Q w j : ℕ) : ℤ) := by
      simpa [Nat.cast_sum] using hdiff
    have hdiffN : (∑ j ∈ C, F.Q w j) = ∑ j ∈ uAll \ C, F.Q w j := Int.ofNat.inj hdiffCast
    omega
  -- Consequence 3: `4 ≤ finrank ker(M₋|_{15})` via `{z_{f_0}, z_{f_1}, z_{f_2}, v₄}`
  have hRank4 : 4 ≤ Module.finrank ℚ (LinearMap.ker F.v0MMinus15Mat.mulVecLin) := by
    let v4_15 : Fin 15 → ℤ := fun k => case2V4 C (case2Idx15 k)
    have hv4_lift : case2Lift15 v4_15 = case2V4 C := by
      funext x
      rcases x with s | i
      · dsimp only [case2Lift15, v4_15, case2Idx15]; rw [dite_eq_left s.isLt]
      · dsimp only [case2Lift15, v4_15, case2Idx15]
        by_cases hi : i.val < 12
        · rw [dite_eq_left hi, dite_eq_right (by omega)]
          have hEq : (⟨3 + i.val - 3, by omega⟩ : Fin 32) = i := Fin.ext (by dsimp; omega)
          rw [hEq]
        · rw [dite_eq_right hi]; dsimp only [case2V4]; rw [ite_eq_right hi]
    have hv4_ker : F.v0MMinus15Mat *ᵥ (fun k => (v4_15 k : ℚ)) = 0 := by
      funext k
      rw [F.v0MMinus15Mat_mulVec_int, hv4_lift]
      simp [hRow0 (case2Idx15 k)]
    let basis4 : Fin 4 → Fin 15 → ℚ := fun j k =>
      match j with
      | 0 => (case2ZFix15 0 k : ℚ)
      | 1 => (case2ZFix15 1 k : ℚ)
      | 2 => (case2ZFix15 2 k : ℚ)
      | 3 => (v4_15 k : ℚ)
    let φ4 : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 15 → ℚ) :=
      { toFun := fun c k => ∑ j : Fin 4, c j * basis4 j k
        map_add' := fun a b => by funext k; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun s a => by
          funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
    have hφ4_inj : Function.Injective φ4 := by
      intro a b hab
      have heval : ∀ k : Fin 15, ∑ j : Fin 4, (a j - b j) * basis4 j k = 0 := fun k => by
        have hk : (∑ j : Fin 4, a j * basis4 j k) = ∑ j : Fin 4, b j * basis4 j k := congrFun hab k
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        rw [hk, sub_self]
      have h0 : (a 0 - b 0) * 4 + (a 1 - b 1) * 1 + (a 2 - b 2) * 1 + (a 3 - b 3) * 0 = 0 := by
        simpa [Fin.sum_univ_four, basis4, case2ZFix15, case2ZFix, v4_15, case2V4, case2Idx15]
          using heval 0
      have h1 : (a 0 - b 0) * 1 + (a 1 - b 1) * 4 + (a 2 - b 2) * 1 + (a 3 - b 3) * 0 = 0 := by
        simpa [Fin.sum_univ_four, basis4, case2ZFix15, case2ZFix, v4_15, case2V4, case2Idx15]
          using heval 1
      have h2 : (a 0 - b 0) * 1 + (a 1 - b 1) * 1 + (a 2 - b 2) * 4 + (a 3 - b 3) * 0 = 0 := by
        simpa [Fin.sum_univ_four, basis4, case2ZFix15, case2ZFix, v4_15, case2V4, case2Idx15]
          using heval 2
      have ha0 : a 0 = b 0 := by linarith
      have ha1 : a 1 = b 1 := by linarith
      have ha2 : a 2 = b 2 := by linarith
      obtain ⟨u, huC⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      have hu_lt := hC_lt u huC
      have hu := heval ⟨3 + u.val, by omega⟩
      simp only [Fin.sum_univ_four, ha0, ha1, ha2, sub_self, zero_mul, zero_add] at hu
      have hbu : basis4 3 ⟨3 + u.val, by omega⟩ = 1 := by
        dsimp only [basis4, v4_15, case2Idx15]
        rw [dite_eq_right (by omega)]
        have hEq : (⟨3 + u.val - 3, by omega⟩ : Fin 32) = u := Fin.ext (by dsimp; omega)
        rw [hEq]
        simp [case2V4, hu_lt, huC]
      rw [hbu, mul_one] at hu
      have ha3 : a 3 = b 3 := by linarith
      funext j; fin_cases j <;> assumption
    have hφ4_sub : LinearMap.range φ4 ≤ LinearMap.ker F.v0MMinus15Mat.mulVecLin := by
      rintro y ⟨c, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have hlin : φ4 c = ∑ j : Fin 4, c j • basis4 j := by
        funext k; simp [φ4, Finset.sum_apply, smul_eq_mul]
      rw [hlin, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.mulVec_smul]
      fin_cases j
      · rw [show basis4 0 = fun k => (case2ZFix15 0 k : ℚ) from rfl, F.v0MMinus15_zFix_zero 0, smul_zero]
      · rw [show basis4 1 = fun k => (case2ZFix15 1 k : ℚ) from rfl, F.v0MMinus15_zFix_zero 1, smul_zero]
      · rw [show basis4 2 = fun k => (case2ZFix15 2 k : ℚ) from rfl, F.v0MMinus15_zFix_zero 2, smul_zero]
      · rw [show basis4 3 = fun k => (v4_15 k : ℚ) from rfl, hv4_ker, smul_zero]
    calc (4 : ℕ) = Module.finrank ℚ (Fin 4 → ℚ) := (Module.finrank_fin_fun ℚ).symm
      _ = Module.finrank ℚ (LinearMap.range φ4) := (LinearEquiv.ofInjective φ4 hφ4_inj).finrank_eq
      _ ≤ Module.finrank ℚ (LinearMap.ker F.v0MMinus15Mat.mulVecLin) := Submodule.finrank_mono hφ4_sub
  exact ⟨hLin, hQuad0, hRow0, hBal, hOuter, hRank4⟩

/-! ### Section 4: `U`-Config Predicate & Instantiation to Disconnected `S₃`-Orbits `orb#0, orb#1, orb#4` -/

/-- Cross-block `U`-configuration predicate matching `build_q_uu(p01, p02, p12)` from
`conway99/p3_case2/prover/src/p3/case2_deep.rs` verbatim (intra-block `K₂ ⊔ K₂` edges and zero
diagonal are already forced by `Case2Frame.Q_u_internal` and `Case2Frame.Q_diag`). -/
def Case2Frame.HasCase2UConfig (p01 p02 p12 : Fin 4 → Fin 4) : Prop :=
  (∀ a b : Fin 4, F.Q ⟨a.val, by omega⟩ ⟨4 + b.val, by omega⟩ = if p01 a = b then 1 else 0) ∧
  (∀ a b : Fin 4, F.Q ⟨a.val, by omega⟩ ⟨8 + b.val, by omega⟩ = if p02 a = b then 1 else 0) ∧
  (∀ a b : Fin 4, F.Q ⟨4 + a.val, by omega⟩ ⟨8 + b.val, by omega⟩ = if p12 a = b then 1 else 0)

/-- The canonical `6`-orbit component `C₊ = {0, 1, 4, 5, 8, 9}` shared by all three disconnected
`S₃`-orbits `orb#0`, `orb#1`, `orb#4`. -/
def case2DisconnComp : Finset (Fin 32) := {0, 1, 4, 5, 8, 9}

private lemma sum_disconnComp {α : Type*} [AddCommMonoid α] (f : Fin 32 → α) :
    ∑ u ∈ case2DisconnComp, f u = f 0 + (f 1 + (f 4 + (f 5 + (f 8 + f 9)))) := by
  dsimp only [case2DisconnComp]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma sum_disconnCompCompl {α : Type*} [AddCommMonoid α] (f : Fin 32 → α) :
    ∑ u ∈ uAll \ case2DisconnComp, f u = f 2 + (f 3 + (f 6 + (f 7 + (f 10 + f 11)))) := by
  have h : uAll \ case2DisconnComp = {2, 3, 6, 7, 10, 11} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

/-- **All Three Disconnected `S₃`-Orbits (`orb#0, orb#1, orb#4`) Carry the 4th Global Kernel `v₄`:**
Matches `canonical_case2_u_configs_s3()` (`uid ∈ {0, 1, 4}`) verbatim:
- `orb#0`: `p01 = [0,1,2,3], p02 = [0,1,2,3], p12 = [0,1,2,3]`
- `orb#1`: `p01 = [0,1,2,3], p02 = [0,1,2,3], p12 = [0,1,3,2]`
- `orb#4`: `p01 = [0,1,2,3], p02 = [0,1,2,3], p12 = [1,0,3,2]`
For every such frame, `4 ≤ Module.finrank ℚ (LinearMap.ker F.v0MMinus15Mat.mulVecLin)` and every
outer orbit `w ∈ T ∪ I` (`12 ≤ w`) satisfies
`Q[0, w] + Q[1, w] + Q[4, w] + Q[5, w] + Q[8, w] + Q[9, w] = 3` and
`Q[2, w] + Q[3, w] + Q[6, w] + Q[7, w] + Q[10, w] + Q[11, w] = 3`. -/
theorem case2_disconn_orbs014_v4_kernel {p01 p02 p12 : Fin 4 → Fin 4}
    (hU : F.HasCase2UConfig p01 p02 p12)
    (hOrb :
      (p01 = ![0, 1, 2, 3] ∧ p02 = ![0, 1, 2, 3] ∧ p12 = ![0, 1, 2, 3]) ∨
      (p01 = ![0, 1, 2, 3] ∧ p02 = ![0, 1, 2, 3] ∧ p12 = ![0, 1, 3, 2]) ∨
      (p01 = ![0, 1, 2, 3] ∧ p02 = ![0, 1, 2, 3] ∧ p12 = ![1, 0, 3, 2])) :
    4 ≤ Module.finrank ℚ (LinearMap.ker F.v0MMinus15Mat.mulVecLin) ∧
    ∀ w : Fin 32, 12 ≤ w.val →
      F.Q 0 w + F.Q 1 w + F.Q 4 w + F.Q 5 w + F.Q 8 w + F.Q 9 w = 3 ∧
      F.Q 2 w + F.Q 3 w + F.Q 6 w + F.Q 7 w + F.Q 10 w + F.Q 11 w = 3 := by
  have hsub : case2DisconnComp ⊆ uAll := by decide
  have hcard : case2DisconnComp.card = 6 := by decide
  have hcm : uAll \ case2DisconnComp = {2, 3, 6, 7, 10, 11} := by decide
  have hU0 := F.Q_u0_internal
  have hU1 := F.Q_u1_internal
  have hU2 := F.Q_u_internal 2
  have hdisc : ∀ i ∈ case2DisconnComp, ∀ j ∈ uAll \ case2DisconnComp, F.Q i j = 0 := by
    rw [hcm]
    intro i hi j hj
    rcases hU with ⟨h01, h02, h12⟩
    have hlow : ∀ a b : Fin 4, a.val < 2 → 2 ≤ b.val →
        p01 a ≠ b ∧ p02 a ≠ b ∧ p12 a ≠ b ∧ p01 b ≠ a ∧ p02 b ≠ a ∧ p12 b ≠ a := by
      rcases hOrb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        (intro a b ha hb; fin_cases a <;> fin_cases b <;> simp_all)
    simp only [case2DisconnComp, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hU0.2.2.1
    · exact hU0.2.2.2.1
    · simpa [(hlow 0 2 (by decide) (by decide)).1] using h01 0 2
    · simpa [(hlow 0 3 (by decide) (by decide)).1] using h01 0 3
    · simpa [(hlow 0 2 (by decide) (by decide)).2.1] using h02 0 2
    · simpa [(hlow 0 3 (by decide) (by decide)).2.1] using h02 0 3
    · exact hU0.2.2.2.2.1
    · exact hU0.2.2.2.2.2
    · simpa [(hlow 1 2 (by decide) (by decide)).1] using h01 1 2
    · simpa [(hlow 1 3 (by decide) (by decide)).1] using h01 1 3
    · simpa [(hlow 1 2 (by decide) (by decide)).2.1] using h02 1 2
    · simpa [(hlow 1 3 (by decide) (by decide)).2.1] using h02 1 3
    · rw [F.Q_symm]; simpa [(hlow 0 2 (by decide) (by decide)).2.2.2.1] using h01 2 0
    · rw [F.Q_symm]; simpa [(hlow 0 3 (by decide) (by decide)).2.2.2.1] using h01 3 0
    · exact hU1.2.2.1
    · exact hU1.2.2.2.1
    · simpa [(hlow 0 2 (by decide) (by decide)).2.2.1] using h12 0 2
    · simpa [(hlow 0 3 (by decide) (by decide)).2.2.1] using h12 0 3
    · rw [F.Q_symm]; simpa [(hlow 1 2 (by decide) (by decide)).2.2.2.1] using h01 2 1
    · rw [F.Q_symm]; simpa [(hlow 1 3 (by decide) (by decide)).2.2.2.1] using h01 3 1
    · exact hU1.2.2.2.2.1
    · exact hU1.2.2.2.2.2
    · simpa [(hlow 1 2 (by decide) (by decide)).2.2.1] using h12 1 2
    · simpa [(hlow 1 3 (by decide) (by decide)).2.2.1] using h12 1 3
    · rw [F.Q_symm]; simpa [(hlow 0 2 (by decide) (by decide)).2.2.2.2.1] using h02 2 0
    · rw [F.Q_symm]; simpa [(hlow 0 3 (by decide) (by decide)).2.2.2.2.1] using h02 3 0
    · rw [F.Q_symm]; simpa [(hlow 0 2 (by decide) (by decide)).2.2.2.2.2] using h12 2 0
    · rw [F.Q_symm]; simpa [(hlow 0 3 (by decide) (by decide)).2.2.2.2.2] using h12 3 0
    · exact hU2.2.2.1
    · exact hU2.2.2.2.1
    · rw [F.Q_symm]; simpa [(hlow 1 2 (by decide) (by decide)).2.2.2.2.1] using h02 2 1
    · rw [F.Q_symm]; simpa [(hlow 1 3 (by decide) (by decide)).2.2.2.2.1] using h02 3 1
    · rw [F.Q_symm]; simpa [(hlow 1 2 (by decide) (by decide)).2.2.2.2.2] using h12 2 1
    · rw [F.Q_symm]; simpa [(hlow 1 3 (by decide) (by decide)).2.2.2.2.2] using h12 3 1
    · exact hU2.2.2.2.2.1
    · exact hU2.2.2.2.2.2
  obtain ⟨_, _, _, _, hOuter, hRank4⟩ := case2_disconnected_u_v4_global_kernel F hsub hcard hdisc
  refine ⟨hRank4, fun w hw => ?_⟩
  obtain ⟨hs1, hs2⟩ := hOuter w hw
  rw [sum_disconnComp] at hs1
  rw [sum_disconnCompCompl] at hs2
  omega

/-! ### Section 5: Universal Pure-`ℤ` `16 × 16` Rayleigh Engine (`Fix(3) ∪ U(12) ∪ {14}`) -/

/-- Normalized `Q = 2` collision bucket on orbit `14`:
`Q[0, 14] = Q[4, 14] = 2`, `Q[8 + ua, 14] = Q[8 + ub, 14] = 1` (`ua ≠ ub`).
Note: `cardFix` automatically pins all remaining `Q[u, 14] = 0` (`u ∈ U`), with NO `abc`
assumption (refuting a bucket kills BOTH `abc = 0` and `abc = 1` simultaneously). -/
def Case2Frame.HasCase2Col14Bucket (ua ub : Fin 4) : Prop :=
  ua ≠ ub ∧ F.Q 0 14 = 2 ∧ F.Q 4 14 = 2 ∧
  F.Q ⟨8 + ua.val, by omega⟩ 14 = 1 ∧ F.Q ⟨8 + ub.val, by omega⟩ 14 = 1

/-- Zero-pad a `16`-coordinate vector on `Fix(3) ∪ U(12) ∪ {14}` (`0..2 = Fix`, `3..14 = U`,
`15 = orbit 14`) to all `35` `V₀` coordinates. -/
def case2Embed16 (w : Fin 16 → ℤ) : Fin 3 ⊕ Fin 32 → ℤ
  | Sum.inl r => w ⟨r.val, by omega⟩
  | Sum.inr i =>
    if hi : i.val < 12 then w ⟨3 + i.val, by omega⟩
    else if i.val = 14 then w 15
    else 0

/-- Sparse `16`-coordinate linear sum `d₁₆ᵀ w`. -/
def case2Lin16 (w : Fin 16 → ℤ) : ℤ :=
  w 0 + w 1 + w 2 + 3 * (w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 +
    w 11 + w 12 + w 13 + w 14 + w 15)

/-- Sparse `16`-coordinate Gram form `wᵀ G₁₆ w`. -/
def case2Gram16 (w : Fin 16 → ℤ) : ℤ :=
  w 0 * w 0 + w 1 * w 1 + w 2 * w 2 + 3 * (
    w 3 * w 3 + w 4 * w 4 + w 5 * w 5 + w 6 * w 6 +
    w 7 * w 7 + w 8 * w 8 + w 9 * w 9 + w 10 * w 10 +
    w 11 * w 11 + w 12 * w 12 + w 13 * w 13 + w 14 * w 14 + w 15 * w 15)

/-- Sparse `16`-coordinate adjacency quadratic form `wᵀ A₁₆ w` for `U`-config `(p01, p02, p12)` and
orbit-`14` bucket `(ua, ub)`. -/
def case2Adj16 (p01 p02 p12 : Fin 4 → Fin 4) (ua ub : Fin 4) (w : Fin 16 → ℤ) : ℤ :=
  2 * (w 0 * w 1 + w 0 * w 2 + w 1 * w 2) +
  6 * (w 0 * (w 3 + w 4 + w 5 + w 6) +
       w 1 * (w 7 + w 8 + w 9 + w 10) +
       w 2 * (w 11 + w 12 + w 13 + w 14)) +
  6 * (w 3 * w 4 + w 5 * w 6 + w 7 * w 8 + w 9 * w 10 + w 11 * w 12 + w 13 * w 14) +
  6 * ∑ a : Fin 4,
    (w ⟨3 + a.val, by omega⟩ * w ⟨7 + (p01 a).val, by omega⟩ +
     w ⟨3 + a.val, by omega⟩ * w ⟨11 + (p02 a).val, by omega⟩ +
     w ⟨7 + a.val, by omega⟩ * w ⟨11 + (p12 a).val, by omega⟩) +
  6 * w 15 * (2 * w 3 + 2 * w 7 + w ⟨11 + ua.val, by omega⟩ + w ⟨11 + ub.val, by omega⟩)

/-- Pure-`ℤ` `16 × 16` `M₋` quadratic form `wᵀ (27 G₁₆ - 9 A₁₆ + d₁₆ d₁₆ᵀ) w`
(multiply by `11` for `297 G₁₆ - 99 A₁₆ + 11 d₁₆ d₁₆ᵀ`). -/
def evalMMinus16 (p01 p02 p12 : Fin 4 → Fin 4) (ua ub : Fin 4) (w : Fin 16 → ℤ) : ℤ :=
  27 * case2Gram16 w - 9 * case2Adj16 p01 p02 p12 ua ub w + case2Lin16 w * case2Lin16 w

/-- Pure-`ℤ` `16 × 16` `M₊` quadratic form `wᵀ (44 G₁₆ + 11 A₁₆ - 2 d₁₆ d₁₆ᵀ) w`. -/
def evalMPlus16 (p01 p02 p12 : Fin 4 → Fin 4) (ua ub : Fin 4) (w : Fin 16 → ℤ) : ℤ :=
  44 * case2Gram16 w + 11 * case2Adj16 p01 p02 p12 ua ub w - 2 * (case2Lin16 w * case2Lin16 w)

private def u14Set : Finset (Fin 32) := insert 14 uAll

private lemma not_mem_u14Set_iff (i : Fin 32) : i ∉ u14Set ↔ ¬ i.val < 12 ∧ i.val ≠ 14 := by
  simp only [u14Set, uAll, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.ext_iff, not_or]
  exact ⟨fun ⟨h14, h12⟩ => ⟨h12, h14⟩, fun ⟨h12, h14⟩ => ⟨h14, h12⟩⟩

private lemma sum_u14Set {α : Type*} [AddCommMonoid α] (f : Fin 32 → α) :
    ∑ i ∈ u14Set, f i =
      f 14 + ((f 0 + (f 1 + (f 2 + f 3))) + (f 4 + (f 5 + (f 6 + f 7))) +
        (f 8 + (f 9 + (f 10 + f 11)))) := by
  rw [u14Set, Finset.sum_insert (by decide : (14 : Fin 32) ∉ uAll), sum_uAll_12]

private lemma sum_fin32_u14 {α : Type*} [AddCommMonoid α]
    (f : Fin 32 → α) (hz : ∀ i : Fin 32, 12 ≤ i.val → i.val ≠ 14 → f i = 0) :
    ∑ i : Fin 32, f i =
      f 14 + ((f 0 + (f 1 + (f 2 + f 3))) + (f 4 + (f 5 + (f 6 + f 7))) +
        (f 8 + (f 9 + (f 10 + f 11)))) := by
  have hsub : ∑ i : Fin 32, f i = ∑ i ∈ u14Set, f i := by
    rw [← Finset.sum_subset (Finset.subset_univ u14Set)]
    intro i _ hi
    rcases (not_mem_u14Set_iff i).mp hi with ⟨h12, h14⟩
    exact hz i (by omega) h14
  rw [hsub, sum_u14Set]

private lemma Case2Frame.col14_pinned {ua ub : Fin 4} (hB : F.HasCase2Col14Bucket ua ub) :
    F.Q 14 0 = 2 ∧ F.Q 14 1 = 0 ∧ F.Q 14 2 = 0 ∧ F.Q 14 3 = 0 ∧
    F.Q 14 4 = 2 ∧ F.Q 14 5 = 0 ∧ F.Q 14 6 = 0 ∧ F.Q 14 7 = 0 ∧
    ∀ c : Fin 4, F.Q 14 ⟨8 + c.val, by omega⟩ =
      (if c = ua then 1 else 0) + (if c = ub then 1 else 0) := by
  rcases hB with ⟨hneq, h0, h4, ha, hb⟩
  rw [F.Q_symm 0 14] at h0
  rw [F.Q_symm 4 14] at h4
  rw [F.Q_symm _ 14] at ha hb
  have h14rhs : (if (14 : Fin 32).val < 12 then (1 : ℕ) else 2) = 2 := by decide
  have hc0 := F.cardFix 0 14
  have hc1 := F.cardFix 1 14
  have hc2 := F.cardFix 2 14
  rw [sum_uBlock0, h14rhs] at hc0
  rw [sum_uBlock1, h14rhs] at hc1
  rw [h14rhs] at hc2
  have h1 : F.Q 14 1 = 0 := by omega
  have h2 : F.Q 14 2 = 0 := by omega
  have h3 : F.Q 14 3 = 0 := by omega
  have h5 : F.Q 14 5 = 0 := by omega
  have h6 : F.Q 14 6 = 0 := by omega
  have h7 : F.Q 14 7 = 0 := by omega
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  have hpair_sub : ({⟨8 + ua.val, by omega⟩, ⟨8 + ub.val, by omega⟩} : Finset (Fin 32)) ⊆
      uBlock 2 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (8 + _) / 4 = 2; omega⟩
  have hpair_ne : (⟨8 + ua.val, by omega⟩ : Fin 32) ≠ ⟨8 + ub.val, by omega⟩ := fun h =>
    hneq (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  have hsplit := Finset.sum_sdiff (f := fun j => F.Q 14 j) hpair_sub
  rw [hc2, Finset.sum_pair hpair_ne, ha, hb] at hsplit
  have hrem0 : ∑ j ∈ uBlock 2 \ {⟨8 + ua.val, by omega⟩, ⟨8 + ub.val, by omega⟩}, F.Q 14 j = 0 := by
    omega
  intro c
  by_cases hca : c = ua
  · subst hca; simp [hneq, ha]
  · by_cases hcb : c = ub
    · subst hcb; simp [hneq.symm, hb]
    · simp only [hca, hcb, ↓reduceIte, add_zero]
      have hmem : (⟨8 + c.val, by omega⟩ : Fin 32) ∈
          uBlock 2 \ {⟨8 + ua.val, by omega⟩, ⟨8 + ub.val, by omega⟩} := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by change (8 + c.val) / 4 = 2; omega⟩, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or]
        exact ⟨fun h => hca (Fin.ext (by omega)),
               fun h => hcb (Fin.ext (by omega))⟩
      exact (Finset.sum_eq_zero_iff.mp hrem0) _ hmem

private lemma case2Embed16_lin (w : Fin 16 → ℤ) :
    case2V0LinearSum (case2Embed16 w) = case2Lin16 w := by
  rw [case2V0LinearSum, Fintype.sum_sum_type, Fin.sum_univ_three]
  rw [sum_fin32_u14 _ (fun i h12 h14 => by
    simp [case2Embed16, show ¬ i.val < 12 by omega, h14])]
  dsimp only [case2V0Weight, case2Embed16, case2Lin16]
  norm_num; ring

private lemma case2Embed16_gram (w : Fin 16 → ℤ) :
    case2V0GramQuad (case2Embed16 w) = case2Gram16 w := by
  rw [case2V0GramQuad, Fintype.sum_sum_type, Fin.sum_univ_three]
  rw [sum_fin32_u14 _ (fun i h12 h14 => by
    simp [case2Embed16, show ¬ i.val < 12 by omega, h14])]
  dsimp only [case2V0Weight, case2Embed16, case2Gram16]
  norm_num; ring

private lemma cross_block_sum_eq (p : Fin 4 → Fin 4) (f g : Fin 4 → ℤ) :
    ∑ a : Fin 4, ∑ b : Fin 4, (if p a = b then (1 : ℤ) else 0) * (f a * g b) =
      ∑ a : Fin 4, f a * g (p a) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpt : ∀ b : Fin 4, (if p a = b then (1 : ℤ) else 0) * (f a * g b) =
      if p a = b then f a * g b else 0 := fun b => by split_ifs <;> ring
  simp_rw [hpt]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma Case2Frame.embed16_adj_quad {p01 p02 p12 : Fin 4 → Fin 4} {ua ub : Fin 4}
    (hU : F.HasCase2UConfig p01 p02 p12) (hB : F.HasCase2Col14Bucket ua ub) (w : Fin 16 → ℤ) :
    F.v0AdjQuad (case2Embed16 w) = case2Adj16 p01 p02 p12 ua ub w := by
  rcases hU with ⟨h01, h02, h12⟩
  obtain ⟨hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hqu2⟩ := F.col14_pinned hB
  have hU0 := F.Q_u0_internal
  have hU1 := F.Q_u1_internal
  have hU2 := F.Q_u_internal 2
  -- Expand outer `Fin 3 ⊕ Fin 32` sum
  rw [Case2Frame.v0AdjQuad, Fintype.sum_sum_type]
  -- 1. Fix rows (`r : Fin 3`): Fix-Fix + Fix-U
  have hFixRows : ∑ r : Fin 3, case2Embed16 w (Sum.inl r) *
      F.v0AdjMul (case2Embed16 w) (Sum.inl r) =
      2 * (w 0 * w 1 + w 0 * w 2 + w 1 * w 2) +
      3 * (w 0 * (w 3 + w 4 + w 5 + w 6) +
           w 1 * (w 7 + w 8 + w 9 + w 10) +
           w 2 * (w 11 + w 12 + w 13 + w 14)) := by
    have hrow : ∀ r : Fin 3, F.v0AdjMul (case2Embed16 w) (Sum.inl r) =
        (∑ s : Fin 3, F.v0Adj (Sum.inl r) (Sum.inl s) * case2Embed16 w (Sum.inl s)) +
        (∑ i ∈ u14Set, F.v0Adj (Sum.inl r) (Sum.inr i) * case2Embed16 w (Sum.inr i)) := by
      intro r
      rw [Case2Frame.v0AdjMul, Fintype.sum_sum_type]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ u14Set)]
      intro i _ hi
      rcases (not_mem_u14Set_iff i).mp hi with ⟨h12, h14⟩
      simp [case2Embed16, h12, h14]
    simp_rw [hrow, sum_u14Set, Fin.sum_univ_three]
    dsimp only [Case2Frame.v0Adj, case2Embed16]
    norm_num; ring
  -- 2. Orb rows (`i : Fin 32`): U-Fix + U-U + U-{14} + {14}-U
  have hOrbSplit : ∑ i : Fin 32, case2Embed16 w (Sum.inr i) *
        F.v0AdjMul (case2Embed16 w) (Sum.inr i) =
      (∑ i ∈ uAll, case2Embed16 w (Sum.inr i) *
        (∑ r : Fin 3, F.v0Adj (Sum.inr i) (Sum.inl r) * case2Embed16 w (Sum.inl r))) +
      (∑ i ∈ uAll, ∑ j ∈ uAll,
        3 * (F.Q i j : ℤ) * (case2Embed16 w (Sum.inr i) * case2Embed16 w (Sum.inr j))) +
      2 * (w 15 * ∑ j ∈ uAll, 3 * (F.Q 14 j : ℤ) * case2Embed16 w (Sum.inr j)) := by
    have houter : ∑ i : Fin 32, case2Embed16 w (Sum.inr i) *
          F.v0AdjMul (case2Embed16 w) (Sum.inr i) =
        (∑ i ∈ uAll, case2Embed16 w (Sum.inr i) * F.v0AdjMul (case2Embed16 w) (Sum.inr i)) +
        w 15 * F.v0AdjMul (case2Embed16 w) (Sum.inr 14) := by
      have hsub : ∑ i : Fin 32, case2Embed16 w (Sum.inr i) *
            F.v0AdjMul (case2Embed16 w) (Sum.inr i) =
          ∑ i ∈ u14Set, case2Embed16 w (Sum.inr i) * F.v0AdjMul (case2Embed16 w) (Sum.inr i) := by
        rw [← Finset.sum_subset (Finset.subset_univ u14Set)]
        intro i _ hi
        rcases (not_mem_u14Set_iff i).mp hi with ⟨h12, h14⟩
        simp [case2Embed16, h12, h14]
      rw [hsub, u14Set, Finset.sum_insert (by decide : (14 : Fin 32) ∉ uAll), add_comm]
      rfl
    rw [houter]
    have hrow_u : ∀ i : Fin 32, F.v0AdjMul (case2Embed16 w) (Sum.inr i) =
        (∑ r : Fin 3, F.v0Adj (Sum.inr i) (Sum.inl r) * case2Embed16 w (Sum.inl r)) +
        (∑ j ∈ uAll, 3 * (F.Q i j : ℤ) * case2Embed16 w (Sum.inr j)) +
        3 * (F.Q i 14 : ℤ) * w 15 := by
      intro i
      rw [Case2Frame.v0AdjMul, Fintype.sum_sum_type]
      have hsub : ∑ j : Fin 32, F.v0Adj (Sum.inr i) (Sum.inr j) * case2Embed16 w (Sum.inr j) =
          ∑ j ∈ u14Set, F.v0Adj (Sum.inr i) (Sum.inr j) * case2Embed16 w (Sum.inr j) := by
        rw [← Finset.sum_subset (Finset.subset_univ u14Set)]
        intro j _ hj
        rcases (not_mem_u14Set_iff j).mp hj with ⟨h12, h14⟩
        simp [case2Embed16, h12, h14]
      rw [hsub, u14Set, Finset.sum_insert (by decide : (14 : Fin 32) ∉ uAll)]
      dsimp only [Case2Frame.v0Adj]
      have h14v : case2Embed16 w (Sum.inr 14) = w 15 := rfl
      rw [h14v]; ring
    -- Simplify `i = 14` row (Fix-14 = 0 and Q[14,14] = 0)
    have hrow14 : F.v0AdjMul (case2Embed16 w) (Sum.inr 14) =
        ∑ j ∈ uAll, 3 * (F.Q 14 j : ℤ) * case2Embed16 w (Sum.inr j) := by
      rw [hrow_u 14]
      have hfix14 : ∑ r : Fin 3, F.v0Adj (Sum.inr 14) (Sum.inl r) * case2Embed16 w (Sum.inl r) = 0 := by
        rw [Fin.sum_univ_three]; simp [Case2Frame.v0Adj]
      have hdiag14 : F.Q 14 14 = 0 := by rw [F.Q_diag]; decide
      rw [hfix14, hdiag14]; norm_num
    rw [hrow14]
    have hU_exp : ∑ i ∈ uAll, case2Embed16 w (Sum.inr i) * F.v0AdjMul (case2Embed16 w) (Sum.inr i) =
        (∑ i ∈ uAll, case2Embed16 w (Sum.inr i) *
          (∑ r : Fin 3, F.v0Adj (Sum.inr i) (Sum.inl r) * case2Embed16 w (Sum.inl r))) +
        (∑ i ∈ uAll, ∑ j ∈ uAll,
          3 * (F.Q i j : ℤ) * (case2Embed16 w (Sum.inr i) * case2Embed16 w (Sum.inr j))) +
        w 15 * ∑ j ∈ uAll, 3 * (F.Q 14 j : ℤ) * case2Embed16 w (Sum.inr j) := by
      have hpt : ∀ i ∈ uAll,
          case2Embed16 w (Sum.inr i) * F.v0AdjMul (case2Embed16 w) (Sum.inr i) =
          case2Embed16 w (Sum.inr i) *
            (∑ r : Fin 3, F.v0Adj (Sum.inr i) (Sum.inl r) * case2Embed16 w (Sum.inl r)) +
          (∑ j ∈ uAll,
            3 * (F.Q i j : ℤ) * (case2Embed16 w (Sum.inr i) * case2Embed16 w (Sum.inr j))) +
          w 15 * (3 * (F.Q 14 i : ℤ) * case2Embed16 w (Sum.inr i)) := by
        intro i _
        rw [hrow_u i, F.Q_symm i 14]
        have hmul : case2Embed16 w (Sum.inr i) *
            (∑ j ∈ uAll, 3 * (F.Q i j : ℤ) * case2Embed16 w (Sum.inr j)) =
            ∑ j ∈ uAll, 3 * (F.Q i j : ℤ) * (case2Embed16 w (Sum.inr i) * case2Embed16 w (Sum.inr j)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hU_exp]; ring
  -- Evaluate the 3 sub-sums of `hOrbSplit`
  have hUFix : ∑ i ∈ uAll, case2Embed16 w (Sum.inr i) *
        (∑ r : Fin 3, F.v0Adj (Sum.inr i) (Sum.inl r) * case2Embed16 w (Sum.inl r)) =
      3 * (w 0 * (w 3 + w 4 + w 5 + w 6) +
           w 1 * (w 7 + w 8 + w 9 + w 10) +
           w 2 * (w 11 + w 12 + w 13 + w 14)) := by
    rw [sum_uAll_12]
    simp_rw [Fin.sum_univ_three]
    dsimp only [Case2Frame.v0Adj, case2Embed16]
    norm_num; ring
  have hCol14Sum : ∑ j ∈ uAll, 3 * (F.Q 14 j : ℤ) * case2Embed16 w (Sum.inr j) =
      3 * (2 * w 3 + 2 * w 7 + w ⟨11 + ua.val, by omega⟩ + w ⟨11 + ub.val, by omega⟩) := by
    rw [sum_uAll_split, sum_uBlock0, sum_uBlock1]
    rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7]
    have hs2 : ∑ j ∈ uBlock 2, 3 * (F.Q 14 j : ℤ) * case2Embed16 w (Sum.inr j) =
        ∑ c : Fin 4, 3 * (F.Q 14 ⟨8 + c.val, by omega⟩ : ℤ) * w ⟨11 + c.val, by omega⟩ := by
      rw [sum_uBlock2, Fin.sum_univ_four]
      dsimp only [case2Embed16]; norm_num; ring
    rw [hs2]
    have hs2' : ∑ c : Fin 4, 3 * (F.Q 14 ⟨8 + c.val, by omega⟩ : ℤ) * w ⟨11 + c.val, by omega⟩ =
        3 * (w ⟨11 + ua.val, by omega⟩ + w ⟨11 + ub.val, by omega⟩) := by
      have hpt : ∀ c : Fin 4,
          3 * (F.Q 14 ⟨8 + c.val, by omega⟩ : ℤ) * w ⟨11 + c.val, by omega⟩ =
          (if c = ua then 3 * w ⟨11 + c.val, by omega⟩ else 0) +
          (if c = ub then 3 * w ⟨11 + c.val, by omega⟩ else 0) := by
        intro c; rw [hqu2 c]; push_cast; split_ifs <;> ring
      simp_rw [hpt, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hs2']; dsimp only [case2Embed16]; norm_num; ring
  have hUU : ∑ i ∈ uAll, ∑ j ∈ uAll,
        3 * (F.Q i j : ℤ) * (case2Embed16 w (Sum.inr i) * case2Embed16 w (Sum.inr j)) =
      6 * (w 3 * w 4 + w 5 * w 6 + w 7 * w 8 + w 9 * w 10 + w 11 * w 12 + w 13 * w 14) +
      6 * ∑ a : Fin 4,
        (w ⟨3 + a.val, by omega⟩ * w ⟨7 + (p01 a).val, by omega⟩ +
         w ⟨3 + a.val, by omega⟩ * w ⟨11 + (p02 a).val, by omega⟩ +
         w ⟨7 + a.val, by omega⟩ * w ⟨11 + (p12 a).val, by omega⟩) := by
    let term : Fin 32 → Fin 32 → ℤ := fun i j =>
      3 * (F.Q i j : ℤ) * (case2Embed16 w (Sum.inr i) * case2Embed16 w (Sum.inr j))
    have hterm_symm : ∀ i j, term j i = term i j := fun i j => by
      dsimp only [term]; rw [F.Q_symm j i]; ring
    have hblock_symm : ∀ A B : Finset (Fin 32),
        (∑ i ∈ B, ∑ j ∈ A, term i j) = ∑ i ∈ A, ∑ j ∈ B, term i j := fun A B => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => hterm_symm i j
    change ∑ i ∈ uAll, ∑ j ∈ uAll, term i j = _
    simp_rw [sum_uAll_split (f := fun j => term _ j)]
    rw [sum_uAll_split]
    simp_rw [Finset.sum_add_distrib]
    rw [hblock_symm (uBlock 0) (uBlock 1), hblock_symm (uBlock 0) (uBlock 2),
        hblock_symm (uBlock 1) (uBlock 2)]
    -- Intra-block diagonal blocks
    have hd0 : ∑ i ∈ uBlock 0, ∑ j ∈ uBlock 0, term i j = 6 * (w 3 * w 4 + w 5 * w 6) := by
      simp_rw [sum_uBlock0]
      dsimp only [term, case2Embed16]
      have hq00 : F.Q 0 0 = 0 := by rw [F.Q_diag]; decide
      have hq11 : F.Q 1 1 = 0 := by rw [F.Q_diag]; decide
      have hq22 : F.Q 2 2 = 0 := by rw [F.Q_diag]; decide
      have hq33 : F.Q 3 3 = 0 := by rw [F.Q_diag]; decide
      have h10 : F.Q 1 0 = 1 := by rw [F.Q_symm]; exact hU0.1
      have h32 : F.Q 3 2 = 1 := by rw [F.Q_symm]; exact hU0.2.1
      have h20 : F.Q 2 0 = 0 := by rw [F.Q_symm]; exact hU0.2.2.1
      have h30 : F.Q 3 0 = 0 := by rw [F.Q_symm]; exact hU0.2.2.2.1
      have h21 : F.Q 2 1 = 0 := by rw [F.Q_symm]; exact hU0.2.2.2.2.1
      have h31 : F.Q 3 1 = 0 := by rw [F.Q_symm]; exact hU0.2.2.2.2.2
      rw [hq00, hq11, hq22, hq33, hU0.1, hU0.2.1, hU0.2.2.1, hU0.2.2.2.1, hU0.2.2.2.2.1,
        hU0.2.2.2.2.2, h10, h32, h20, h30, h21, h31]
      norm_num; ring
    have hd1 : ∑ i ∈ uBlock 1, ∑ j ∈ uBlock 1, term i j = 6 * (w 7 * w 8 + w 9 * w 10) := by
      simp_rw [sum_uBlock1]
      dsimp only [term, case2Embed16]
      have hq44 : F.Q 4 4 = 0 := by rw [F.Q_diag]; decide
      have hq55 : F.Q 5 5 = 0 := by rw [F.Q_diag]; decide
      have hq66 : F.Q 6 6 = 0 := by rw [F.Q_diag]; decide
      have hq77 : F.Q 7 7 = 0 := by rw [F.Q_diag]; decide
      have h54 : F.Q 5 4 = 1 := by rw [F.Q_symm]; exact hU1.1
      have h76 : F.Q 7 6 = 1 := by rw [F.Q_symm]; exact hU1.2.1
      have h64 : F.Q 6 4 = 0 := by rw [F.Q_symm]; exact hU1.2.2.1
      have h74 : F.Q 7 4 = 0 := by rw [F.Q_symm]; exact hU1.2.2.2.1
      have h65 : F.Q 6 5 = 0 := by rw [F.Q_symm]; exact hU1.2.2.2.2.1
      have h75 : F.Q 7 5 = 0 := by rw [F.Q_symm]; exact hU1.2.2.2.2.2
      rw [hq44, hq55, hq66, hq77, hU1.1, hU1.2.1, hU1.2.2.1, hU1.2.2.2.1, hU1.2.2.2.2.1,
        hU1.2.2.2.2.2, h54, h76, h64, h74, h65, h75]
      norm_num; ring
    have hd2 : ∑ i ∈ uBlock 2, ∑ j ∈ uBlock 2, term i j = 6 * (w 11 * w 12 + w 13 * w 14) := by
      simp_rw [sum_uBlock2]
      dsimp only [term, case2Embed16]
      have hU2' : F.Q 8 9 = 1 ∧ F.Q 10 11 = 1 ∧
          F.Q 8 10 = 0 ∧ F.Q 8 11 = 0 ∧ F.Q 9 10 = 0 ∧ F.Q 9 11 = 0 := hU2
      have hq88 : F.Q 8 8 = 0 := by rw [F.Q_diag]; decide
      have hq99 : F.Q 9 9 = 0 := by rw [F.Q_diag]; decide
      have hqaa : F.Q 10 10 = 0 := by rw [F.Q_diag]; decide
      have hqbb : F.Q 11 11 = 0 := by rw [F.Q_diag]; decide
      have h98 : F.Q 9 8 = 1 := by rw [F.Q_symm]; exact hU2'.1
      have hba : F.Q 11 10 = 1 := by rw [F.Q_symm]; exact hU2'.2.1
      have ha8 : F.Q 10 8 = 0 := by rw [F.Q_symm]; exact hU2'.2.2.1
      have hb8 : F.Q 11 8 = 0 := by rw [F.Q_symm]; exact hU2'.2.2.2.1
      have ha9 : F.Q 10 9 = 0 := by rw [F.Q_symm]; exact hU2'.2.2.2.2.1
      have hb9 : F.Q 11 9 = 0 := by rw [F.Q_symm]; exact hU2'.2.2.2.2.2
      rw [hq88, hq99, hqaa, hqbb, hU2'.1, hU2'.2.1, hU2'.2.2.1, hU2'.2.2.2.1, hU2'.2.2.2.2.1,
        hU2'.2.2.2.2.2, h98, hba, ha8, hb8, ha9, hb9]
      norm_num; ring
    have sum_u0_f4 : ∀ f : Fin 32 → ℤ, ∑ i ∈ uBlock 0, f i = ∑ a : Fin 4, f ⟨a.val, by omega⟩ :=
      fun f => by rw [sum_uBlock0, Fin.sum_univ_four]; change f 0 + (f 1 + (f 2 + f 3)) = f 0 + f 1 + f 2 + f 3; ac_rfl
    have sum_u1_f4 : ∀ f : Fin 32 → ℤ, ∑ i ∈ uBlock 1, f i = ∑ a : Fin 4, f ⟨4 + a.val, by omega⟩ :=
      fun f => by rw [sum_uBlock1, Fin.sum_univ_four]; change f 4 + (f 5 + (f 6 + f 7)) = f 4 + f 5 + f 6 + f 7; ac_rfl
    have sum_u2_f4 : ∀ f : Fin 32 → ℤ, ∑ i ∈ uBlock 2, f i = ∑ a : Fin 4, f ⟨8 + a.val, by omega⟩ :=
      fun f => by rw [sum_uBlock2, Fin.sum_univ_four]; change f 8 + (f 9 + (f 10 + f 11)) = f 8 + f 9 + f 10 + f 11; ac_rfl
    -- Cross-block sums via `cross_block_sum_eq`
    have hc01 : ∑ i ∈ uBlock 0, ∑ j ∈ uBlock 1, term i j =
        3 * ∑ a : Fin 4, w ⟨3 + a.val, by omega⟩ * w ⟨7 + (p01 a).val, by omega⟩ := by
      have hre : ∑ i ∈ uBlock 0, ∑ j ∈ uBlock 1, term i j =
          ∑ a : Fin 4, ∑ b : Fin 4, term ⟨a.val, by omega⟩ ⟨4 + b.val, by omega⟩ := by
        rw [sum_u0_f4]; simp_rw [sum_u1_f4]
      rw [hre, ← cross_block_sum_eq p01 (fun a => w ⟨3 + a.val, by omega⟩)
          (fun b => w ⟨7 + b.val, by omega⟩), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [term, case2Embed16]
      rw [dite_eq_left (by omega), dite_eq_left (by omega), h01 a b]
      have h7 : (⟨3 + (4 + b.val), by omega⟩ : Fin 16) = ⟨7 + b.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h7]; split_ifs <;> norm_num
    have hc02 : ∑ i ∈ uBlock 0, ∑ j ∈ uBlock 2, term i j =
        3 * ∑ a : Fin 4, w ⟨3 + a.val, by omega⟩ * w ⟨11 + (p02 a).val, by omega⟩ := by
      have hre : ∑ i ∈ uBlock 0, ∑ j ∈ uBlock 2, term i j =
          ∑ a : Fin 4, ∑ b : Fin 4, term ⟨a.val, by omega⟩ ⟨8 + b.val, by omega⟩ := by
        rw [sum_u0_f4]; simp_rw [sum_u2_f4]
      rw [hre, ← cross_block_sum_eq p02 (fun a => w ⟨3 + a.val, by omega⟩)
          (fun b => w ⟨11 + b.val, by omega⟩), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [term, case2Embed16]
      rw [dite_eq_left (by omega), dite_eq_left (by omega), h02 a b]
      have h11 : (⟨3 + (8 + b.val), by omega⟩ : Fin 16) = ⟨11 + b.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h11]; split_ifs <;> norm_num
    have hc12 : ∑ i ∈ uBlock 1, ∑ j ∈ uBlock 2, term i j =
        3 * ∑ a : Fin 4, w ⟨7 + a.val, by omega⟩ * w ⟨11 + (p12 a).val, by omega⟩ := by
      have hre : ∑ i ∈ uBlock 1, ∑ j ∈ uBlock 2, term i j =
          ∑ a : Fin 4, ∑ b : Fin 4, term ⟨4 + a.val, by omega⟩ ⟨8 + b.val, by omega⟩ := by
        rw [sum_u1_f4]; simp_rw [sum_u2_f4]
      rw [hre, ← cross_block_sum_eq p12 (fun a => w ⟨7 + a.val, by omega⟩)
          (fun b => w ⟨11 + b.val, by omega⟩), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [term, case2Embed16]
      rw [dite_eq_left (by omega), dite_eq_left (by omega), h12 a b]
      have h7 : (⟨3 + (4 + a.val), by omega⟩ : Fin 16) = ⟨7 + a.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h11 : (⟨3 + (8 + b.val), by omega⟩ : Fin 16) = ⟨11 + b.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h7, h11]; split_ifs <;> norm_num
    rw [hd0, hd1, hd2, hc01, hc02, hc12]
    ring
  rw [hFixRows, hOrbSplit, hUFix, hCol14Sum, hUU]
  dsimp only [case2Adj16]
  ring

/-- **Universal `16 × 16` Pure-`ℤ` Rayleigh PSD & Refutation Theorem (`Fix(3) ∪ U(12) ∪ {14}`):**
For **ANY** `Case2Frame`, **ANY** `U`-config `(p01, p02, p12)`, and **ANY** `Q = 2` collision
bucket `(ua, ub)` (`ua ≠ ub`, `Q[0, 14] = Q[4, 14] = 2`, `Q[8+ua, 14] = Q[8+ub, 14] = 1`,
valid for BOTH `abc = 0` and `abc = 1` simultaneously):
1. `0 ≤ evalMMinus16 p01 p02 p12 ua ub w` (`27 G₁₆ - 9 A₁₆ + d₁₆ d₁₆ᵀ ⪰ 0`),
2. `0 ≤ 11 * evalMMinus16 p01 p02 p12 ua ub w` (`297 G₁₆ - 99 A₁₆ + 11 d₁₆ d₁₆ᵀ ⪰ 0`), and
3. `0 ≤ evalMPlus16 p01 p02 p12 ua ub w` (`44 G₁₆ + 11 A₁₆ - 2 d₁₆ d₁₆ᵀ ⪰ 0`)
for every `w : Fin 16 → ℤ`. Hence any `w : Fin 16 → ℤ` with `evalMMinus16 < 0` or
`evalMPlus16 < 0` unconditionally refutes the bucket. -/
theorem case2_g5q0_mminus16_mplus16_psd {p01 p02 p12 : Fin 4 → Fin 4} {ua ub : Fin 4}
    (hU : F.HasCase2UConfig p01 p02 p12) (hB : F.HasCase2Col14Bucket ua ub) (w : Fin 16 → ℤ) :
    0 ≤ evalMMinus16 p01 p02 p12 ua ub w ∧
    0 ≤ 11 * evalMMinus16 p01 p02 p12 ua ub w ∧
    0 ≤ evalMPlus16 p01 p02 p12 ua ub w := by
  have hm := (case2_v0_mminus_psd_and_kernel_lift F (case2Embed16 w)).1
  have hp := (case2_v0_mplus_psd_and_kernel_lift F (case2Embed16 w)).1
  dsimp only [Case2Frame.v0MMinusQuad] at hm
  dsimp only [Case2Frame.v0MPlusQuad] at hp
  rw [case2Embed16_lin, case2Embed16_gram, F.embed16_adj_quad hU hB] at hm hp
  change 0 ≤ evalMMinus16 p01 p02 p12 ua ub w at hm
  change 0 ≤ evalMPlus16 p01 p02 p12 ua ub w at hp
  exact ⟨hm, by linarith, hp⟩

/-! ### Section 6: Pure-`ℤ` `16 × 16` Rayleigh Refutations of `6:0-6`, `7:0-7`, and `3:4-9` -/

/-- Normalized `6:0-6` `U`-config (`norm04_perm_c4(uniq[6], 0, 6)` verbatim from `case2_w18.rs`):
`q01 = [2, 3, 0, 1]`, `q02 = [0, 1, 2, 3]`, `q12 = [0, 1, 2, 3]` (`Q[0, 4] = 0`, `cn_U(0, 4) = 1`
via `8`, `G_Q = 5`). -/
def p01_6_0_6 : Fin 4 → Fin 4 := ![2, 3, 0, 1]
def p02_6_0_6 : Fin 4 → Fin 4 := ![0, 1, 2, 3]
def p12_6_0_6 : Fin 4 → Fin 4 := ![0, 1, 2, 3]

/-- Pure-`ℤ` `M₋` Rayleigh witness for `6:0-6 {8, 9}` (`evalMMinus16 = -54`, `11 * eval = -594`). -/
def w_6_0_6_89 : Fin 16 → ℤ :=
  ![0, 0, 0, -2, 0, 0, 1, -2, 0, 0, 1, -2, -1, 1, 1, -3]

/-- Pure-`ℤ` `M₊` Rayleigh witness for `6:0-6 {9, 10}` (`evalMPlus16 = -24`). -/
def w_6_0_6_910 : Fin 16 → ℤ :=
  ![0, 0, 0, -1, 1, 1, 0, -1, 1, 1, 0, 1, -1, -1, 1, 2]

/-- Pure-`ℤ` `M₊` Rayleigh witness for `6:0-6 {9, 11}` (`evalMPlus16 = -30`). -/
def w_6_0_6_911 : Fin 16 → ℤ :=
  ![-1, -1, -1, 5, -3, -2, 0, 5, -3, -2, 0, -4, 3, 0, 1, -7]

/-- **Pure-`ℤ` `16 × 16` Rayleigh Refutation of `6:0-6` `{8, 9}`, `{9, 10}`, `{9, 11}`:**
For **ANY** `Case2Frame` matching `6:0-6`'s normalized `U`-config (`q01 = [2,3,0,1]`,
`q02 = q12 = [0,1,2,3]`):
- `Q[0, 4] = 0` and `0` and `4` have unique common `U`-neighbor `8` (`G_Q = 5`), and
- buckets `{8, 9}` (`M₋ = -54`, scaled `-594`), `{9, 10}` (`M₊ = -24`), and `{9, 11}`
  (`M₊ = -30`) are ALL impossible (killing `6 / 12` `abc`-buckets of `6:0-6` at `0` conflicts,
  including `{9, 11}:1` which required `113,530` conflicts in Wave 23). -/
theorem case2_6_0_6_spectral16_refutations
    (hU : F.HasCase2UConfig p01_6_0_6 p02_6_0_6 p12_6_0_6) :
    F.Q 0 4 = 0 ∧
    (∑ u ∈ uAll, F.Q 0 u * F.Q 4 u) = 1 ∧
    evalMMinus16 p01_6_0_6 p02_6_0_6 p12_6_0_6 0 1 w_6_0_6_89 = -54 ∧
    evalMPlus16 p01_6_0_6 p02_6_0_6 p12_6_0_6 1 2 w_6_0_6_910 = -24 ∧
    evalMPlus16 p01_6_0_6 p02_6_0_6 p12_6_0_6 1 3 w_6_0_6_911 = -30 ∧
    ¬ F.HasCase2Col14Bucket 0 1 ∧
    ¬ F.HasCase2Col14Bucket 1 2 ∧
    ¬ F.HasCase2Col14Bucket 1 3 := by
  have he89 : evalMMinus16 p01_6_0_6 p02_6_0_6 p12_6_0_6 0 1 w_6_0_6_89 = -54 := by
    simp [evalMMinus16, case2Gram16, case2Adj16, case2Lin16, Fin.sum_univ_four,
      p01_6_0_6, p02_6_0_6, p12_6_0_6, w_6_0_6_89]
  have he910 : evalMPlus16 p01_6_0_6 p02_6_0_6 p12_6_0_6 1 2 w_6_0_6_910 = -24 := by
    simp [evalMPlus16, case2Gram16, case2Adj16, case2Lin16, Fin.sum_univ_four,
      p01_6_0_6, p02_6_0_6, p12_6_0_6, w_6_0_6_910]
  have he911 : evalMPlus16 p01_6_0_6 p02_6_0_6 p12_6_0_6 1 3 w_6_0_6_911 = -30 := by
    simp [evalMPlus16, case2Gram16, case2Adj16, case2Lin16, Fin.sum_univ_four,
      p01_6_0_6, p02_6_0_6, p12_6_0_6, w_6_0_6_911]
  have hQ04 : F.Q 0 4 = 0 := by
    have := hU.1 0 0; simpa [p01_6_0_6] using this
  have hcn1 : ∑ u ∈ uAll, F.Q 0 u * F.Q 4 u = 1 := by
    rw [sum_uAll_12]
    rcases hU with ⟨h01, h02, h12⟩
    have h00 : F.Q 0 0 = 0 := by rw [F.Q_diag]; decide
    have h44 : F.Q 4 4 = 0 := by rw [F.Q_diag]; decide
    have h01' : F.Q 0 1 = 1 := F.Q_u0_internal.1
    have h02' : F.Q 0 2 = 0 := F.Q_u0_internal.2.2.1
    have h03' : F.Q 0 3 = 0 := F.Q_u0_internal.2.2.2.1
    have h41 : F.Q 4 1 = 0 := by rw [F.Q_symm]; simpa [p01_6_0_6] using h01 1 0
    have h05 : F.Q 0 5 = 0 := by simpa [p01_6_0_6] using h01 0 1
    have h06 : F.Q 0 6 = 1 := by simpa [p01_6_0_6] using h01 0 2
    have h07 : F.Q 0 7 = 0 := by simpa [p01_6_0_6] using h01 0 3
    have h46 : F.Q 4 6 = 0 := F.Q_u1_internal.2.2.1
    have h08 : F.Q 0 8 = 1 := by simpa [p02_6_0_6] using h02 0 0
    have h09 : F.Q 0 9 = 0 := by simpa [p02_6_0_6] using h02 0 1
    have h0a : F.Q 0 10 = 0 := by simpa [p02_6_0_6] using h02 0 2
    have h0b : F.Q 0 11 = 0 := by simpa [p02_6_0_6] using h02 0 3
    have h48 : F.Q 4 8 = 1 := by simpa [p12_6_0_6] using h12 0 0
    rw [h00, h44, h01', h41, h02', h03', h05, h06, h46, h07, h08, h48, h09, h0a, h0b]
    norm_num
  refine ⟨hQ04, hcn1, he89, he910, he911, ?_, ?_, ?_⟩
  · intro hB
    have hnn := (case2_g5q0_mminus16_mplus16_psd F hU hB w_6_0_6_89).1
    omega
  · intro hB
    have hnn := (case2_g5q0_mminus16_mplus16_psd F hU hB w_6_0_6_910).2.2
    omega
  · intro hB
    have hnn := (case2_g5q0_mminus16_mplus16_psd F hU hB w_6_0_6_911).2.2
    omega

/-- Normalized `7:0-7` `U`-config (`norm04_perm_c4(uniq[7], 0, 7)`):
`q01 = [2, 3, 1, 0]`, `q02 = q12 = [0, 1, 2, 3]`. -/
def p01_7_0_7 : Fin 4 → Fin 4 := ![2, 3, 1, 0]
def p02_7_0_7 : Fin 4 → Fin 4 := ![0, 1, 2, 3]
def p12_7_0_7 : Fin 4 → Fin 4 := ![0, 1, 2, 3]

/-- Normalized `3:4-9` `U`-config (`norm04_perm_c4(uniq[3], 4, 9)`):
`q01 = [1, 2, 3, 0]`, `q02 = [0, 1, 2, 3]`, `q12 = [1, 0, 2, 3]`. -/
def p01_3_4_9 : Fin 4 → Fin 4 := ![1, 2, 3, 0]
def p02_3_4_9 : Fin 4 → Fin 4 := ![0, 1, 2, 3]
def p12_3_4_9 : Fin 4 → Fin 4 := ![1, 0, 2, 3]

/-- **Pure-`ℤ` `16 × 16` Rayleigh Refutations of `7:0-7` (`3 / 6` buckets = `6 / 12` `abc`) and
`3:4-9` (`5 / 6` buckets = `10 / 12` `abc`):**
- On `7:0-7`: kills `{8, 9}` (`M₋ = -54`), `{9, 10}` (`M₊ = -24`), and `{9, 11}` (`M₊ = -24`).
- On `3:4-9`: kills ALL FIVE buckets `{8, 9}, {8, 10}, {8, 11}, {9, 10}, {9, 11}` (`M₋ = -18`
  each, replacing `~840 MB` of Wave 21 LRAT proofs on `10 / 12` `abc`-buckets). -/
theorem case2_7_0_7_and_3_4_9_spectral16_refutations :
    (F.HasCase2UConfig p01_7_0_7 p02_7_0_7 p12_7_0_7 →
      ¬ F.HasCase2Col14Bucket 0 1 ∧
      ¬ F.HasCase2Col14Bucket 1 2 ∧
      ¬ F.HasCase2Col14Bucket 1 3) ∧
    (F.HasCase2UConfig p01_3_4_9 p02_3_4_9 p12_3_4_9 →
      ¬ F.HasCase2Col14Bucket 0 1 ∧
      ¬ F.HasCase2Col14Bucket 0 2 ∧
      ¬ F.HasCase2Col14Bucket 0 3 ∧
      ¬ F.HasCase2Col14Bucket 1 2 ∧
      ¬ F.HasCase2Col14Bucket 1 3) := by
  constructor
  · intro hU
    refine ⟨fun hB => ?_, fun hB => ?_, fun hB => ?_⟩
    · have hnn := (case2_g5q0_mminus16_mplus16_psd F hU hB
        ![0, 0, 0, -2, 0, 1, 0, -2, 0, 0, 1, -2, -1, 1, 1, -3]).1
      have hev : evalMMinus16 p01_7_0_7 p02_7_0_7 p12_7_0_7 0 1
          ![0, 0, 0, -2, 0, 1, 0, -2, 0, 0, 1, -2, -1, 1, 1, -3] = -54 := by
        simp [evalMMinus16, case2Gram16, case2Adj16, case2Lin16, Fin.sum_univ_four,
          p01_7_0_7, p02_7_0_7, p12_7_0_7]
      omega
    · have hnn := (case2_g5q0_mminus16_mplus16_psd F hU hB
        ![0, 0, 0, -3, 2, 0, 1, -2, 2, 2, 0, 3, -2, -1, 1, 4]).2.2
      have hev : evalMPlus16 p01_7_0_7 p02_7_0_7 p12_7_0_7 1 2
          ![0, 0, 0, -3, 2, 0, 1, -2, 2, 2, 0, 3, -2, -1, 1, 4] = -24 := by
        simp [evalMPlus16, case2Gram16, case2Adj16, case2Lin16, Fin.sum_univ_four,
          p01_7_0_7, p02_7_0_7, p12_7_0_7]
      omega
    · have hnn := (case2_g5q0_mminus16_mplus16_psd F hU hB
        ![0, 0, 0, -2, 2, 0, 2, -3, 2, 1, 0, 3, -2, 1, -1, 4]).2.2
      have hev : evalMPlus16 p01_7_0_7 p02_7_0_7 p12_7_0_7 1 3
          ![0, 0, 0, -2, 2, 0, 2, -3, 2, 1, 0, 3, -2, 1, -1, 4] = -24 := by
        simp [evalMPlus16, case2Gram16, case2Adj16, case2Lin16, Fin.sum_univ_four,
          p01_7_0_7, p02_7_0_7, p12_7_0_7]
      omega
  · intro hU
    refine ⟨fun hB => ?_, fun hB => ?_, fun hB => ?_, fun hB => ?_, fun hB => ?_⟩
    · have hnn := (case2_g5q0_mminus16_mplus16_psd F hU hB
        ![0, 0, 0, 1, 0, 0, 0, 1, 0, -1, -1, 1, 1, -1, -1, 2]).1
      have hev : evalMMinus16 p01_3_4_9 p02_3_4_9 p12_3_4_9 0 1
          ![0, 0, 0, 1, 0, 0, 0, 1, 0, -1, -1, 1, 1, -1, -1, 2] = -18 := by
        simp [evalMMinus16, case2Gram16, case2Adj16, case2Lin16, Fin.sum_univ_four,
          p01_3_4_9, p02_3_4_9, p12_3_4_9]
      omega
    · have hnn := (case2_g5q0_mminus16_mplus16_psd F hU hB
        ![0, 0, 0, -2, 0, 1, 1, -2, -2, 1, 2, -2, -1, 1, 2, -3]).1
      have hev : evalMMinus16 p01_3_4_9 p02_3_4_9 p12_3_4_9 0 2
          ![0, 0, 0, -2, 0, 1, 1, -2, -2, 1, 2, -2, -1, 1, 2, -3] = -18 := by
        simp [evalMMinus16, case2Gram16, case2Adj16, case2Lin16, Fin.sum_univ_four,
          p01_3_4_9, p02_3_4_9, p12_3_4_9]
      omega
    · have hnn := (case2_g5q0_mminus16_mplus16_psd F hU hB
        ![0, 0, 0, 2, 0, -2, 0, 2, 1, -2, -2, 2, 1, -2, -1, 3]).1
      have hev : evalMMinus16 p01_3_4_9 p02_3_4_9 p12_3_4_9 0 3
          ![0, 0, 0, 2, 0, -2, 0, 2, 1, -2, -2, 2, 1, -2, -1, 3] = -18 := by
        simp [evalMMinus16, case2Gram16, case2Adj16, case2Lin16, Fin.sum_univ_four,
          p01_3_4_9, p02_3_4_9, p12_3_4_9]
      omega
    · have hnn := (case2_g5q0_mminus16_mplus16_psd F hU hB
        ![0, 0, 0, -3, 0, 2, 1, -2, -2, 1, 2, -2, -2, 1, 2, -3]).1
      have hev : evalMMinus16 p01_3_4_9 p02_3_4_9 p12_3_4_9 1 2
          ![0, 0, 0, -3, 0, 2, 1, -2, -2, 1, 2, -2, -2, 1, 2, -3] = -18 := by
        simp [evalMMinus16, case2Gram16, case2Adj16, case2Lin16, Fin.sum_univ_four,
          p01_3_4_9, p02_3_4_9, p12_3_4_9]
      omega
    · have hnn := (case2_g5q0_mminus16_mplus16_psd F hU hB
        ![0, 0, 0, 3, 0, -2, 0, 3, 2, -2, -2, 1, 2, -2, 0, 4]).1
      have hev : evalMMinus16 p01_3_4_9 p02_3_4_9 p12_3_4_9 1 3
          ![0, 0, 0, 3, 0, -2, 0, 3, 2, -2, -2, 1, 2, -2, 0, 4] = -18 := by
        simp [evalMMinus16, case2Gram16, case2Adj16, case2Lin16, Fin.sum_univ_four,
          p01_3_4_9, p02_3_4_9, p12_3_4_9]
      omega

end FrameV0

end P3Case2Spectral16

end Graphs.Conway99
