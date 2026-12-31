import Graphs.Steiner.Deficiency
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# General-`q` Impossibility Theorems for Regular-Core Moore Spread Systems in `PG(3, q)`

Building on `Graphs.Steiner.Deficiency` (`PG3 q`), this module defines line spreads, reguli,
opposite reguli, Hall (1-regulus-reversed) spreads, and `k`-regulus-reversed spreads `rev_k`,
and proves the general-`q` computer-free impossibility theorems for regular-core Moore spread
systems:

- `PG3.skew_index_count`: a line `m ∈ R(l₁) \ {p₀, l₁}` is skew to exact `q^2 - q - 2` lines
  of `R₀ \ {p₀, l₁}`.
- `PG3.rev_k_inter_regulus_lower_bound`: `q + 1 - 2 * k ≤ (rev_k B R_s R_opps ∩ R).card`
  whenever `R ⊆ B` has size `q + 1` and meets each reversed regulus in `≤ 2` lines.
- `PG3.case2_hall_impossible`: Case-2 Hall impossibility for all `q ≥ 4`.
- `PG3.u_p0_k2_impossible`: `U_{p₀}` `k = 2` impossibility for all `q ≥ 6`.
- `PG3.b_r0_eq_q_add_one_impossible`: `b_{r₀} = q + 1` impossibility for `2 * k < q`,
  with corollaries for `k = 2, q ≥ 6` and `k = 3, q ≥ 7`.
- `PG3.caseA_regular_impossible`: Case A regular impossibility for all `q ≥ 4`
  (`q^2 - q - 2 ≤ q + 1 ↔ q ≤ 3`).
- `PG3.caseA_1a_hall_impossible`: Case A Subcase `(1a)` Hall impossibility for all `q ≥ 6`
  (`q^2 - q - 2 ≤ 3 * (q + 1) ↔ q ≤ 5`).
- `conic_polar_inter_le_two`: algebraic conic-polar intersection bound `≤ 2` over any field
  of characteristic `≠ 2`.
- `PG3.caseB_all_hall_impossible`: Case B ALL Hall impossibility for all odd `q ≥ 7`
  (`q^2 - q - 2 ≤ 4 * q + 2 ↔ q ≤ 5`).
- `PG3.unique_regular_base_dist_le_3`: for `q ≥ 7`, if every regular spread `B' ≠ R₀`
  satisfies `(B' ∩ S).card ≤ 2 * q + 4`, then `R₀` is the unique regular base at reversal
  distance `≤ 3` from `S`.
-/

namespace Graphs.Steiner

open scoped BigOperators Matrix

/-! ### Algebraic Conic-Polar Bound (`char ≠ 2`) -/

section ConicPolar

/-- **Conic-Polar Bound**: Over any field `K` with `2 ≠ 0`, let `M` be a non-degenerate
symmetric `3 × 3` matrix and `u ≠ 0`. Any finite set `S ⊂ K^3` of nonzero, pairwise
non-collinear vectors lying on both the conic `vᵀ M v = 0` and the polar `uᵀ M v = 0` has
cardinality at most `2`. -/
theorem conic_polar_inter_le_two {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) K) (hsym : M.IsSymm) (hdet : M.det ≠ 0)
    (u : Fin 3 → K) (hu : u ≠ 0)
    (S : Finset (Fin 3 → K))
    (hnonzero : ∀ v ∈ S, v ≠ 0)
    (hproj : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ∀ c : K, v ≠ c • w)
    (hconic : ∀ v ∈ S, dotProduct v (M *ᵥ v) = 0)
    (hpolar : ∀ v ∈ S, dotProduct u (M *ᵥ v) = 0) :
    S.card ≤ 2 := by
  classical
  by_contra hgt
  have h3 : 3 ≤ S.card := by omega
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hcard1 : 2 ≤ (S.erase v₁).card := by rw [Finset.card_erase_of_mem hv₁]; omega
  obtain ⟨v₂, hv₂e⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase v₁).card)
  have hv₂_ne_v₁ : v₂ ≠ v₁ := Finset.ne_of_mem_erase hv₂e
  have hv₂ : v₂ ∈ S := Finset.mem_of_mem_erase hv₂e
  have hcard2 : 1 ≤ ((S.erase v₁).erase v₂).card := by
    rw [Finset.card_erase_of_mem hv₂e]; omega
  obtain ⟨v₃, hv₃e⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase v₁).erase v₂).card)
  have hv₃_ne_v₂ : v₃ ≠ v₂ := Finset.ne_of_mem_erase hv₃e
  have hv₃_ne_v₁ : v₃ ≠ v₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv₃e)
  have hv₃ : v₃ ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv₃e)
  -- `M` is invertible, so `M *ᵥ x = 0 → x = 0`.
  have hM_inj : ∀ x : Fin 3 → K, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
    calc
      x = (1 : Matrix (Fin 3) (Fin 3) K) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (M⁻¹ * M) *ᵥ x := by rw [hinv]
      _ = M⁻¹ *ᵥ (M *ᵥ x) := (Matrix.mulVec_mulVec x M⁻¹ M).symm
      _ = M⁻¹ *ᵥ 0 := by rw [hx]
      _ = 0 := Matrix.mulVec_zero _
  -- Symmetry of the bilinear form `dotProduct x (M *ᵥ y)`.
  have hbilin_sym : ∀ x y : Fin 3 → K, dotProduct x (M *ᵥ y) = dotProduct y (M *ᵥ x) := by
    intro x y
    calc
      dotProduct x (M *ᵥ y) = dotProduct (x ᵥ* M) y := Matrix.dotProduct_mulVec x M y
      _ = dotProduct y (x ᵥ* M) := dotProduct_comm _ _
      _ = dotProduct y (Mᵀ *ᵥ x) := by rw [Matrix.mulVec_transpose]
      _ = dotProduct y (M *ᵥ x) := by rw [hsym.eq]
  -- `w = M *ᵥ u` is nonzero and orthogonal to `v₁, v₂, v₃`.
  set w : Fin 3 → K := M *ᵥ u
  have hw_ne : w ≠ 0 := fun h => hu (hM_inj u h)
  have hw_orth : ∀ v ∈ S, dotProduct v w = 0 := by
    intro v hv
    rw [hbilin_sym v u]
    exact hpolar v hv
  -- Hence the `3 × 3` matrix `A` with rows `v₁, v₂, v₃` has `A *ᵥ w = 0`, so `det A = 0`.
  let A : Matrix (Fin 3) (Fin 3) K := Matrix.of ![v₁, v₂, v₃]
  have hAw : A *ᵥ w = 0 := by
    ext i
    fin_cases i
    · simpa [A, Matrix.mulVec] using hw_orth v₁ hv₁
    · simpa [A, Matrix.mulVec] using hw_orth v₂ hv₂
    · simpa [A, Matrix.mulVec] using hw_orth v₃ hv₃
  have hAdet : A.det = 0 := by
    by_contra hne
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hne
    have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
    have hw0 : w = 0 := by
      calc
        w = (1 : Matrix (Fin 3) (Fin 3) K) *ᵥ w := (Matrix.one_mulVec w).symm
        _ = (A⁻¹ * A) *ᵥ w := by rw [hinv]
        _ = A⁻¹ *ᵥ (A *ᵥ w) := (Matrix.mulVec_mulVec w A⁻¹ A).symm
        _ = 0 := by rw [hAw, Matrix.mulVec_zero]
    exact hw_ne hw0
  have hATdet : Aᵀ.det = 0 := by rw [Matrix.det_transpose, hAdet]
  obtain ⟨c, hc_ne, hATc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hATdet
  -- `Aᵀ *ᵥ c = 0` means `c 0 • v₁ + c 1 • v₂ + c 2 • v₃ = 0`.
  have hlin : c 0 • v₁ + c 1 • v₂ + c 2 • v₃ = 0 := by
    ext j
    have hj := congrFun hATc j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.zero_apply, A] at hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination hj
  -- Since `v₁, v₂, v₃` are nonzero and pairwise non-collinear, `c 0, c 1, c 2` are all nonzero.
  have hc2_ne : c 2 ≠ 0 := by
    intro hc2
    rw [hc2, zero_smul, add_zero] at hlin
    by_cases hc0 : c 0 = 0
    · rw [hc0, zero_smul, zero_add] at hlin
      have hc1 : c 1 = 0 := by
        by_contra h1
        have := congrArg (fun x => (c 1)⁻¹ • x) hlin
        simp only [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_zero] at this
        exact hnonzero v₂ hv₂ this
      apply hc_ne
      ext i; fin_cases i <;> simp [hc0, hc1, hc2]
    · have hv12 : v₁ = (-(c 1 / c 0)) • v₂ := by
        ext j
        have hj := congrFun hlin j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
        field_simp
        linear_combination hj
      exact hproj v₁ hv₁ v₂ hv₂ hv₂_ne_v₁.symm (-(c 1 / c 0)) hv12
  have hc0_ne : c 0 ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul, zero_add] at hlin
    have hv32 : v₃ = (-(c 1 / c 2)) • v₂ := by
      ext j
      have hj := congrFun hlin j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      field_simp
      linear_combination hj
    exact hproj v₃ hv₃ v₂ hv₂ hv₃_ne_v₂ (-(c 1 / c 2)) hv32
  have hc1_ne : c 1 ≠ 0 := by
    intro hc1
    rw [hc1, zero_smul, add_zero] at hlin
    have hv31 : v₃ = (-(c 0 / c 2)) • v₁ := by
      ext j
      have hj := congrFun hlin j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      field_simp
      linear_combination hj
    exact hproj v₃ hv₃ v₁ hv₁ hv₃_ne_v₁ (-(c 0 / c 2)) hv31
  -- Write `v₃ = α • v₁ + β • v₂` with `α ≠ 0` and `β ≠ 0`.
  set α : K := -(c 0 / c 2)
  set β : K := -(c 1 / c 2)
  have hα : α ≠ 0 := neg_ne_zero.mpr (div_ne_zero hc0_ne hc2_ne)
  have hβ : β ≠ 0 := neg_ne_zero.mpr (div_ne_zero hc1_ne hc2_ne)
  have hv3_eq : v₃ = α • v₁ + β • v₂ := by
    ext j
    have hj := congrFun hlin j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, α, β] at hj ⊢
    field_simp
    linear_combination hj
  -- Expand `Q(v₃) = 0` to get `B(v₁, v₂) = 0`.
  have hB12 : dotProduct v₁ (M *ᵥ v₂) = 0 := by
    have hQ3 := hconic v₃ hv₃
    rw [hv3_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hconic v₁ hv₁, hconic v₂ hv₂, hbilin_sym v₂ v₁] at hQ3
    have hmul0 : (2 * α * β) * dotProduct v₁ (M *ᵥ v₂) = 0 := by
      linear_combination hQ3
    have hcoeff : 2 * α * β ≠ 0 := mul_ne_zero (mul_ne_zero h2 hα) hβ
    exact (mul_eq_zero.mp hmul0).resolve_left hcoeff
  -- Now `a = M *ᵥ v₁` and `b = M *ᵥ v₂` are both orthogonal to both `v₁` and `v₂`.
  set a : Fin 3 → K := M *ᵥ v₁
  set b : Fin 3 → K := M *ᵥ v₂
  have ha1 : dotProduct a v₁ = 0 := by rw [dotProduct_comm]; exact hconic v₁ hv₁
  have ha2 : dotProduct a v₂ = 0 := by rw [dotProduct_comm, hbilin_sym v₂ v₁]; exact hB12
  have hb1 : dotProduct b v₁ = 0 := by rw [dotProduct_comm]; exact hB12
  have hb2 : dotProduct b v₂ = 0 := by rw [dotProduct_comm]; exact hconic v₂ hv₂
  -- Cross product `p = a × b` is nonzero (since `a, b` are non-collinear) and collinear with both `v₁, v₂`.
  let p : Fin 3 → K :=
    ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hp00 : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [p] using congrFun hp0 0
    have hp01 : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [p] using congrFun hp0 1
    have hp02 : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [p] using congrFun hp0 2
    have ha_ne : a ≠ 0 := fun h => hnonzero v₁ hv₁ (hM_inj v₁ h)
    have hex : ∃ i : Fin 3, a i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha_ne (funext hall)
    obtain ⟨i, hai⟩ := hex
    have hab_minor : ∀ i j : Fin 3, b j * a i = b i * a j := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        first | linear_combination hp00 | linear_combination -hp00 |
          linear_combination hp01 | linear_combination -hp01 |
          linear_combination hp02 | linear_combination -hp02
    have hcol_ab : b = (b i / a i) • a := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      exact hab_minor i j
    have hMv : M *ᵥ (v₂ - (b i / a i) • v₁) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
      exact sub_eq_zero.mpr hcol_ab
    have hv21 : v₂ = (b i / a i) • v₁ := sub_eq_zero.mp (hM_inj _ hMv)
    exact hproj v₂ hv₂ v₁ hv₁ hv₂_ne_v₁ (b i / a i) hv21
  have hcol_p : ∀ x : Fin 3 → K, dotProduct a x = 0 → dotProduct b x = 0 →
      ∀ i j : Fin 3, p i * x j = x i * p j := by
    intro x hax hbx i j
    simp only [dotProduct, Fin.sum_univ_three] at hax hbx
    fin_cases i <;> fin_cases j <;>
      simp only [p, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · ring
    · linear_combination b 2 * hax - a 2 * hbx
    · linear_combination -b 1 * hax + a 1 * hbx
    · linear_combination -b 2 * hax + a 2 * hbx
    · ring
    · linear_combination b 0 * hax - a 0 * hbx
    · linear_combination b 1 * hax - a 1 * hbx
    · linear_combination -b 0 * hax + a 0 * hbx
    · ring
  have hexp : ∃ i : Fin 3, p i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp_ne (funext hall)
  obtain ⟨i, hpi⟩ := hexp
  have hv1_col : v₁ = (v₁ i / p i) • p := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination hcol_p v₁ ha1 hb1 i j
  have hv2_col : v₂ = (v₂ i / p i) • p := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination hcol_p v₂ ha2 hb2 i j
  have hv1i_ne : v₁ i ≠ 0 := by
    intro h0
    rw [h0, zero_div, zero_smul] at hv1_col
    exact hnonzero v₁ hv₁ hv1_col
  have hv21 : v₂ = (v₂ i / v₁ i) • v₁ := by
    calc
      v₂ = (v₂ i / p i) • p := hv2_col
      _ = ((v₂ i / v₁ i) * (v₁ i / p i)) • p := by
        congr 1; field_simp
      _ = (v₂ i / v₁ i) • ((v₁ i / p i) • p) := (smul_smul _ _ _).symm
      _ = (v₂ i / v₁ i) • v₁ := by rw [← hv1_col]
  exact hproj v₂ hv₂ v₁ hv₁ hv₂_ne_v₁ (v₂ i / v₁ i) hv21

end ConicPolar

/-! ### Line Spreads, Reguli, Opposite Reguli, Hall Spreads, and `k`-Reversals in `PG3 q` -/

namespace PG3

variable {q : ℕ} (P : PG3 q)

/-- A line spread of `PG3 q`: `q^2 + 1` pairwise-skew lines. -/
def IsSpread (S : Finset P.Line) : Prop :=
  S.card = q ^ 2 + 1 ∧ Set.PairwiseDisjoint (S : Set P.Line) P.linePts

/-- Two sets of `q + 1` pairwise-skew lines form opposite reguli iff every line in `R` meets
every line in `R_opp`. -/
def IsOppRegulus (R R_opp : Finset P.Line) : Prop :=
  R.card = q + 1 ∧
  R_opp.card = q + 1 ∧
  Set.PairwiseDisjoint (R : Set P.Line) P.linePts ∧
  Set.PairwiseDisjoint (R_opp : Set P.Line) P.linePts ∧
  ∀ l ∈ R, ∀ t ∈ R_opp, ¬ Disjoint (P.linePts l) (P.linePts t)

/-- A regulus of `PG3 q`: a set of `q + 1` pairwise-skew lines admitting an opposite regulus. -/
def IsRegulus (R : Finset P.Line) : Prop :=
  ∃ R_opp : Finset P.Line, P.IsOppRegulus R R_opp

/-- 1-regulus-reversed spread (Hall spread when `B` is regular): `(B \ R) ∪ R_opp`. -/
def rev1 {P : PG3 q} (B R R_opp : Finset P.Line) : Finset P.Line :=
  (B \ R) ∪ R_opp

/-- `k`-regulus-reversed spread: `(B \ ⋃ i, R_s i) ∪ (⋃ i, R_opps i)`. -/
def rev_k {P : PG3 q} {k : ℕ} (B : Finset P.Line) (R_s R_opps : Fin k → Finset P.Line) :
    Finset P.Line :=
  (B \ Finset.univ.biUnion R_s) ∪ Finset.univ.biUnion R_opps

lemma isSpread_biUnion_eq_univ {S : Finset P.Line} (hS : P.IsSpread S) :
    S.biUnion P.linePts = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_biUnion hS.2]
  have hterm : ∀ L ∈ S, (P.linePts L).card = q + 1 := fun L _ => P.card_linePts L
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hS.1, P.card_points]
  ring

/-- Any line `m` outside a spread `S` intersects exactly `q + 1` lines of `S`. -/
lemma isSpread_card_meeting_line {S : Finset P.Line} (hS : P.IsSpread S)
    {m : P.Line} (hm : m ∉ S) :
    (S.filter fun l => ¬ Disjoint (P.linePts m) (P.linePts l)).card = q + 1 := by
  have huniv := P.isSpread_biUnion_eq_univ hS
  have hex : ∀ x ∈ P.linePts m, ∃ l ∈ S, x ∈ P.linePts l := by
    intro x _
    have hxU : x ∈ S.biUnion P.linePts := huniv ▸ Finset.mem_univ x
    exact Finset.mem_biUnion.mp hxU
  rw [← P.card_linePts m]
  symm
  refine Finset.card_bij (fun x hx => (hex x hx).choose) ?_ ?_ ?_
  · intro x hx
    have hspec := (hex x hx).choose_spec
    refine Finset.mem_filter.mpr ⟨hspec.1, ?_⟩
    rw [Finset.not_disjoint_iff]
    exact ⟨x, hx, hspec.2⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 := (hex x₁ hx₁).choose_spec
    have h2 := (hex x₂ hx₂).choose_spec
    set l := (hex x₁ hx₁).choose
    have hx2l : x₂ ∈ P.linePts l := heq ▸ h2.2
    by_contra hne
    have hml : m = l := P.eq_of_two_pts_mem_line hne hx₁ hx₂ h1.2 hx2l
    exact hm (hml ▸ h1.1)
  · intro l hl
    simp only [Finset.mem_filter, Finset.not_disjoint_iff] at hl
    obtain ⟨hlS, x, hxm, hxl⟩ := hl
    refine ⟨x, hxm, ?_⟩
    have hspec := (hex x hxm).choose_spec
    by_contra hne
    exact Finset.disjoint_left.mp (hS.2 hspec.1 hlS hne) hspec.2 hxl

/-- Any line `m` outside a spread `S` is skew to exactly `q^2 - q` lines of `S`. -/
lemma isSpread_card_skew_line {S : Finset P.Line} (hS : P.IsSpread S)
    {m : P.Line} (hm : m ∉ S) :
    (S.filter fun l => Disjoint (P.linePts m) (P.linePts l)).card = q ^ 2 - q := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (p := fun l => Disjoint (P.linePts m) (P.linePts l))
  rw [P.isSpread_card_meeting_line hS hm, hS.1] at hsplit
  have hq := P.hq
  have : q ≤ q ^ 2 := by nlinarith
  omega

/-- **Skew-Index Count**: If `R₀` is a spread containing distinct lines `p₀, l₁`, and `m ∉ R₀`
is skew to both `p₀` and `l₁`, then `m` is skew to exact `q^2 - q - 2` lines of
`R₀ \ {p₀, l₁}`. -/
theorem skew_index_count {R₀ : Finset P.Line} (hR₀ : P.IsSpread R₀)
    {p₀ l₁ m : P.Line} (hp₀ : p₀ ∈ R₀) (hl₁ : l₁ ∈ R₀) (hne : p₀ ≠ l₁)
    (hm_not : m ∉ R₀)
    (hskew_p₀ : Disjoint (P.linePts m) (P.linePts p₀))
    (hskew_l₁ : Disjoint (P.linePts m) (P.linePts l₁)) :
    (((R₀.erase p₀).erase l₁).filter fun l => Disjoint (P.linePts m) (P.linePts l)).card =
      q ^ 2 - q - 2 := by
  set Sk := R₀.filter fun l => Disjoint (P.linePts m) (P.linePts l)
  have hp₀Sk : p₀ ∈ Sk := Finset.mem_filter.mpr ⟨hp₀, hskew_p₀⟩
  have hl₁Sk : l₁ ∈ Sk.erase p₀ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨hl₁, hskew_l₁⟩⟩
  have hfilt : ((R₀.erase p₀).erase l₁).filter (fun l => Disjoint (P.linePts m) (P.linePts l)) =
      (Sk.erase p₀).erase l₁ := by
    ext l
    simp only [Sk, Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hfilt, Finset.card_erase_of_mem hl₁Sk, Finset.card_erase_of_mem hp₀Sk,
    P.isSpread_card_skew_line hR₀ hm_not]
  omega

/-- Corollary of `skew_index_count` for `m ∈ R(l₁) \ {p₀, l₁}` where `R(l₁)` is a spread
meeting `R₀` in `{p₀, l₁}`. -/
theorem skew_index_count_of_spread {R₀ R_l₁ : Finset P.Line}
    (hR₀ : P.IsSpread R₀) (hRl₁ : P.IsSpread R_l₁)
    {p₀ l₁ m : P.Line} (hp₀ : p₀ ∈ R₀) (hl₁ : l₁ ∈ R₀) (hne : p₀ ≠ l₁)
    (hp₀' : p₀ ∈ R_l₁) (hl₁' : l₁ ∈ R_l₁)
    (hinter : R_l₁ ∩ R₀ = {p₀, l₁})
    (hm : m ∈ R_l₁) (hm_p₀ : m ≠ p₀) (hm_l₁ : m ≠ l₁) :
    (((R₀.erase p₀).erase l₁).filter fun l => Disjoint (P.linePts m) (P.linePts l)).card =
      q ^ 2 - q - 2 := by
  have hm_not : m ∉ R₀ := by
    intro hmR₀
    have hmem : m ∈ R_l₁ ∩ R₀ := Finset.mem_inter.mpr ⟨hm, hmR₀⟩
    rw [hinter, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hm_p₀ rfl
    · exact hm_l₁ rfl
  exact P.skew_index_count hR₀ hp₀ hl₁ hne hm_not
    (hRl₁.2 hm hp₀' hm_p₀) (hRl₁.2 hm hl₁' hm_l₁)

/-! ### Opposite Reguli and Reversal Spreads -/

lemma isOppRegulus_symm {R R_opp : Finset P.Line} (h : P.IsOppRegulus R R_opp) :
    P.IsOppRegulus R_opp R :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, fun t ht l hl hd => h.2.2.2.2 l hl t ht hd.symm⟩

/-- Opposite reguli cover the exact same `(q + 1)^2` points. -/
lemma isOppRegulus_biUnion_eq {R R_opp : Finset P.Line} (h : P.IsOppRegulus R R_opp) :
    R.biUnion P.linePts = R_opp.biUnion P.linePts := by
  have hsub : ∀ {A B : Finset P.Line}, P.IsOppRegulus A B →
      B.biUnion P.linePts ⊆ A.biUnion P.linePts := by
    intro A B hAB x hx
    rcases Finset.mem_biUnion.mp hx with ⟨t, htB, hxt⟩
    have hcard_inter : (P.linePts t ∩ A.biUnion P.linePts).card = q + 1 := by
      have heq : P.linePts t ∩ A.biUnion P.linePts = A.biUnion (fun l => P.linePts t ∩ P.linePts l) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_biUnion]
        exact ⟨fun ⟨h1, l, h2, h3⟩ => ⟨l, h2, h1, h3⟩, fun ⟨l, h2, h1, h3⟩ => ⟨h1, l, h2, h3⟩⟩
      have hdisj : Set.PairwiseDisjoint (A : Set P.Line) (fun l => P.linePts t ∩ P.linePts l) := by
        intro l₁ hl₁ l₂ hl₂ hne
        exact (hAB.2.2.1 hl₁ hl₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
      have hle : (P.linePts t ∩ A.biUnion P.linePts).card ≤ q + 1 := by
        calc
          (P.linePts t ∩ A.biUnion P.linePts).card ≤ (P.linePts t).card :=
            Finset.card_le_card Finset.inter_subset_left
          _ = q + 1 := P.card_linePts t
      have hge : q + 1 ≤ (P.linePts t ∩ A.biUnion P.linePts).card := by
        rw [heq, Finset.card_biUnion hdisj]
        have hpos : ∀ l ∈ A, 1 ≤ (P.linePts t ∩ P.linePts l).card := by
          intro l hl
          have hmeet : ¬ Disjoint (P.linePts t) (P.linePts l) :=
            fun hd => hAB.2.2.2.2 l hl t htB hd.symm
          rw [Finset.not_disjoint_iff] at hmeet
          obtain ⟨y, hy1, hy2⟩ := hmeet
          exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hy1, hy2⟩⟩
        calc
          q + 1 = A.card := hAB.1.symm
          _ = ∑ _l ∈ A, 1 := by simp
          _ ≤ ∑ l ∈ A, (P.linePts t ∩ P.linePts l).card := Finset.sum_le_sum hpos
      omega
    have heq_t : P.linePts t ∩ A.biUnion P.linePts = P.linePts t :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [P.card_linePts t, hcard_inter])
    have hx_inter : x ∈ P.linePts t ∩ A.biUnion P.linePts := heq_t.symm ▸ hxt
    exact (Finset.mem_inter.mp hx_inter).2
  exact Finset.Subset.antisymm (hsub (P.isOppRegulus_symm h)) (hsub h)

/-- An opposite regulus `R_opp` of a regulus `R ⊆ B` in a spread `B` is disjoint from `B`. -/
lemma isOppRegulus_disjoint_spread {B R R_opp : Finset P.Line}
    (hB : P.IsSpread B) (hsub : R ⊆ B) (hopp : P.IsOppRegulus R R_opp) :
    Disjoint B R_opp := by
  rw [Finset.disjoint_left]
  intro t htB htOpp
  have hgt : 1 < R.card := by rw [hopp.1]; have := P.hq; omega
  obtain ⟨l₁, hl₁, l₂, hl₂, hne⟩ := Finset.one_lt_card.mp hgt
  by_cases htl₁ : t = l₁
  · subst htl₁
    exact hopp.2.2.2.2 l₂ hl₂ t htOpp (hB.2 (hsub hl₂) htB hne.symm)
  · exact hopp.2.2.2.2 l₁ hl₁ t htOpp (hB.2 (hsub hl₁) htB (Ne.symm htl₁))

/-- Opposite reguli are line-disjoint. -/
lemma isOppRegulus_disjoint_lines {R R_opp : Finset P.Line} (hopp : P.IsOppRegulus R R_opp) :
    Disjoint R R_opp := by
  rw [Finset.disjoint_left]
  intro t htR htOpp
  have hgt : 1 < R.card := by rw [hopp.1]; have := P.hq; omega
  obtain ⟨l₁, hl₁, l₂, hl₂, hne⟩ := Finset.one_lt_card.mp hgt
  by_cases htl₁ : t = l₁
  · subst htl₁
    exact hopp.2.2.2.2 l₂ hl₂ t htOpp (hopp.2.2.1 hl₂ htR hne.symm)
  · exact hopp.2.2.2.2 l₁ hl₁ t htOpp (hopp.2.2.1 hl₁ htR (Ne.symm htl₁))

/-- Reversing a single regulus `R ⊆ B` in a spread `B` produces a valid spread `rev1 B R R_opp`. -/
theorem isSpread_rev1 {B R R_opp : Finset P.Line}
    (hB : P.IsSpread B) (hsub : R ⊆ B) (hopp : P.IsOppRegulus R R_opp) :
    P.IsSpread (rev1 B R R_opp) := by
  have hdisj_BRopp : Disjoint B R_opp := P.isOppRegulus_disjoint_spread hB hsub hopp
  have hdisj_sdiff : Disjoint (B \ R) R_opp :=
    hdisj_BRopp.mono_left Finset.sdiff_subset
  have hpts_eq : R.biUnion P.linePts = R_opp.biUnion P.linePts := P.isOppRegulus_biUnion_eq hopp
  constructor
  · rw [rev1, Finset.card_union_of_disjoint hdisj_sdiff, Finset.card_sdiff_of_subset hsub,
      hB.1, hopp.1, hopp.2.1]
    have hq := P.hq
    have : q + 1 ≤ q ^ 2 + 1 := by nlinarith
    omega
  · intro l₁ hl₁ l₂ hl₂ hne
    change Disjoint (P.linePts l₁) (P.linePts l₂)
    have hl₁' : l₁ ∈ (B \ R) ∪ R_opp := hl₁
    have hl₂' : l₂ ∈ (B \ R) ∪ R_opp := hl₂
    rcases Finset.mem_union.mp hl₁' with h1 | h1 <;>
    rcases Finset.mem_union.mp hl₂' with h2 | h2
    · exact hB.2 (Finset.sdiff_subset h1) (Finset.sdiff_subset h2) hne
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hxOpp : x ∈ R_opp.biUnion P.linePts := Finset.mem_biUnion.mpr ⟨l₂, h2, hx₂⟩
      rw [← hpts_eq, Finset.mem_biUnion] at hxOpp
      rcases hxOpp with ⟨r, hrR, hxr⟩
      have hne_r : l₁ ≠ r := fun heq => (Finset.mem_sdiff.mp h1).2 (heq ▸ hrR)
      exact Finset.disjoint_left.mp (hB.2 (Finset.sdiff_subset h1) (hsub hrR) hne_r) hx₁ hxr
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hxOpp : x ∈ R_opp.biUnion P.linePts := Finset.mem_biUnion.mpr ⟨l₁, h1, hx₁⟩
      rw [← hpts_eq, Finset.mem_biUnion] at hxOpp
      rcases hxOpp with ⟨r, hrR, hxr⟩
      have hne_r : l₂ ≠ r := fun heq => (Finset.mem_sdiff.mp h2).2 (heq ▸ hrR)
      exact Finset.disjoint_left.mp (hB.2 (Finset.sdiff_subset h2) (hsub hrR) hne_r) hx₂ hxr
    · exact hopp.2.2.2.1 h1 h2 hne

/-- Reversing `k` pairwise-disjoint reguli in a spread `B` produces a valid spread `rev_k`. -/
theorem isSpread_rev_k {k : ℕ} {B : Finset P.Line} {R_s R_opps : Fin k → Finset P.Line}
    (hB : P.IsSpread B) (hsub : ∀ i, R_s i ⊆ B)
    (hopp : ∀ i, P.IsOppRegulus (R_s i) (R_opps i))
    (hdisj : Pairwise fun i j => Disjoint (R_s i) (R_s j)) :
    P.IsSpread (rev_k B R_s R_opps) := by
  have hpts_eq : ∀ i, (R_s i).biUnion P.linePts = (R_opps i).biUnion P.linePts :=
    fun i => P.isOppRegulus_biUnion_eq (hopp i)
  have hU_sub : Finset.univ.biUnion R_s ⊆ B := by
    intro l hl
    rcases Finset.mem_biUnion.mp hl with ⟨i, _, hli⟩
    exact hsub i hli
  have hdisj_opps : Pairwise fun i j => Disjoint (R_opps i) (R_opps j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro t hti htj
    have hne_t : (P.linePts t).Nonempty := by
      rw [← Finset.card_pos, P.card_linePts]; omega
    obtain ⟨x, hxt⟩ := hne_t
    have hxi : x ∈ (R_s i).biUnion P.linePts := by
      rw [hpts_eq i]; exact Finset.mem_biUnion.mpr ⟨t, hti, hxt⟩
    have hxj : x ∈ (R_s j).biUnion P.linePts := by
      rw [hpts_eq j]; exact Finset.mem_biUnion.mpr ⟨t, htj, hxt⟩
    rcases Finset.mem_biUnion.mp hxi with ⟨l₁, hl₁, hx₁⟩
    rcases Finset.mem_biUnion.mp hxj with ⟨l₂, hl₂, hx₂⟩
    have hlne : l₁ ≠ l₂ := fun heq => Finset.disjoint_left.mp (hdisj hij) hl₁ (heq ▸ hl₂)
    exact Finset.disjoint_left.mp (hB.2 (hsub i hl₁) (hsub j hl₂) hlne) hx₁ hx₂
  have hdisj_B_opps : Disjoint B (Finset.univ.biUnion R_opps) := by
    rw [Finset.disjoint_left]
    intro t htB htU
    rcases Finset.mem_biUnion.mp htU with ⟨i, _, hti⟩
    exact Finset.disjoint_left.mp (P.isOppRegulus_disjoint_spread hB (hsub i) (hopp i)) htB hti
  have hcard_Rs : (Finset.univ.biUnion R_s).card = k * (q + 1) := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hdisj hij)]
    simp [fun i => (hopp i).1]
  have hcard_opps : (Finset.univ.biUnion R_opps).card = k * (q + 1) := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hdisj_opps hij)]
    simp [fun i => (hopp i).2.1]
  have hle_B : k * (q + 1) ≤ q ^ 2 + 1 := by
    rw [← hcard_Rs, ← hB.1]
    exact Finset.card_le_card hU_sub
  constructor
  · rw [rev_k, Finset.card_union_of_disjoint (hdisj_B_opps.mono_left Finset.sdiff_subset),
      Finset.card_sdiff_of_subset hU_sub, hB.1, hcard_Rs, hcard_opps]
    omega
  · intro l₁ hl₁ l₂ hl₂ hne
    change Disjoint (P.linePts l₁) (P.linePts l₂)
    have hl₁' : l₁ ∈ (B \ Finset.univ.biUnion R_s) ∪ Finset.univ.biUnion R_opps := hl₁
    have hl₂' : l₂ ∈ (B \ Finset.univ.biUnion R_s) ∪ Finset.univ.biUnion R_opps := hl₂
    rcases Finset.mem_union.mp hl₁' with h1 | h1 <;>
    rcases Finset.mem_union.mp hl₂' with h2 | h2
    · exact hB.2 (Finset.sdiff_subset h1) (Finset.sdiff_subset h2) hne
    · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hl₂i⟩
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hxR : x ∈ (R_s i).biUnion P.linePts := by
        rw [hpts_eq i]; exact Finset.mem_biUnion.mpr ⟨l₂, hl₂i, hx₂⟩
      rcases Finset.mem_biUnion.mp hxR with ⟨r, hr, hxr⟩
      have hner : l₁ ≠ r := fun heq =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, heq ▸ hr⟩)
      exact Finset.disjoint_left.mp (hB.2 (Finset.sdiff_subset h1) (hsub i hr) hner) hx₁ hxr
    · rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hl₁i⟩
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hxR : x ∈ (R_s i).biUnion P.linePts := by
        rw [hpts_eq i]; exact Finset.mem_biUnion.mpr ⟨l₁, hl₁i, hx₁⟩
      rcases Finset.mem_biUnion.mp hxR with ⟨r, hr, hxr⟩
      have hner : l₂ ≠ r := fun heq =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, heq ▸ hr⟩)
      exact Finset.disjoint_left.mp (hB.2 (Finset.sdiff_subset h2) (hsub i hr) hner) hx₂ hxr
    · rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hl₁i⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hl₂j⟩
      by_cases hij : i = j
      · subst hij
        exact (hopp i).2.2.2.1 hl₁i hl₂j hne
      · rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        have hxi : x ∈ (R_s i).biUnion P.linePts := by
          rw [hpts_eq i]; exact Finset.mem_biUnion.mpr ⟨l₁, hl₁i, hx₁⟩
        have hxj : x ∈ (R_s j).biUnion P.linePts := by
          rw [hpts_eq j]; exact Finset.mem_biUnion.mpr ⟨l₂, hl₂j, hx₂⟩
        rcases Finset.mem_biUnion.mp hxi with ⟨r₁, hr₁, hxr₁⟩
        rcases Finset.mem_biUnion.mp hxj with ⟨r₂, hr₂, hxr₂⟩
        have hrne : r₁ ≠ r₂ := fun heq => Finset.disjoint_left.mp (hdisj hij) hr₁ (heq ▸ hr₂)
        exact Finset.disjoint_left.mp (hB.2 (hsub i hr₁) (hsub j hr₂) hrne) hxr₁ hxr₂

/-- Exact intersection cardinality of a base spread `B` with its `k`-regulus reversal `rev_k`:
`|B ∩ rev_k B R_s R_opps| = q^2 + 1 - k * (q + 1)`. -/
theorem card_inter_rev_k {k : ℕ} {B : Finset P.Line} {R_s R_opps : Fin k → Finset P.Line}
    (hB : P.IsSpread B) (hsub : ∀ i, R_s i ⊆ B)
    (hopp : ∀ i, P.IsOppRegulus (R_s i) (R_opps i))
    (hdisj : Pairwise fun i j => Disjoint (R_s i) (R_s j)) :
    (B ∩ rev_k B R_s R_opps).card = q ^ 2 + 1 - k * (q + 1) := by
  have hU_sub : Finset.univ.biUnion R_s ⊆ B := by
    intro l hl
    rcases Finset.mem_biUnion.mp hl with ⟨i, _, hli⟩
    exact hsub i hli
  have hdisj_B_opps : Disjoint B (Finset.univ.biUnion R_opps) := by
    rw [Finset.disjoint_left]
    intro t htB htU
    rcases Finset.mem_biUnion.mp htU with ⟨i, _, hti⟩
    exact Finset.disjoint_left.mp (P.isOppRegulus_disjoint_spread hB (hsub i) (hopp i)) htB hti
  have hinter : B ∩ rev_k B R_s R_opps = B \ Finset.univ.biUnion R_s := by
    ext l
    simp only [rev_k, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hlB, ⟨_, hnot⟩ | hlOpp⟩
      · exact ⟨hlB, hnot⟩
      · exact absurd hlOpp (Finset.disjoint_left.mp hdisj_B_opps hlB)
    · rintro ⟨hlB, hnot⟩
      exact ⟨hlB, Or.inl ⟨hlB, hnot⟩⟩
  have hcard_Rs : (Finset.univ.biUnion R_s).card = k * (q + 1) := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hdisj hij)]
    simp [fun i => (hopp i).1]
  rw [hinter, Finset.card_sdiff_of_subset hU_sub, hB.1, hcard_Rs]

/-! ### General `k`-Reversal Intersection Lower Bound -/

/-- **General `k`-Reversal Intersection Lower Bound**: If `R ⊆ B` has size `q + 1` and meets
each reversed regulus `R_s i` in at most `2` lines, then
`q + 1 ≤ (rev_k B R_s R_opps ∩ R).card + 2 * k` (i.e., `q + 1 - 2 * k ≤ |rev_k ∩ R|`). -/
theorem rev_k_inter_regulus_lower_bound {k : ℕ} {B R : Finset P.Line}
    {R_s R_opps : Fin k → Finset P.Line}
    (hR_sub : R ⊆ B) (hR_card : R.card = q + 1)
    (hmeet : ∀ i : Fin k, (R ∩ R_s i).card ≤ 2) :
    q + 1 - 2 * k ≤ (rev_k B R_s R_opps ∩ R).card := by
  have hkeep : R \ Finset.univ.biUnion R_s ⊆ rev_k B R_s R_opps ∩ R := by
    intro l hl
    rw [Finset.mem_sdiff] at hl
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hR_sub hl.1, hl.2⟩), hl.1⟩
  have hsplit : (R \ Finset.univ.biUnion R_s).card + (R ∩ Finset.univ.biUnion R_s).card = R.card :=
    Finset.card_sdiff_add_card_inter R (Finset.univ.biUnion R_s)
  have hinter_eq : R ∩ Finset.univ.biUnion R_s = Finset.univ.biUnion (fun i => R ∩ R_s i) := by
    ext l
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, i, h2⟩ => ⟨i, h1, h2⟩, fun ⟨i, h1, h2⟩ => ⟨h1, i, h2⟩⟩
  have hbound : (R ∩ Finset.univ.biUnion R_s).card ≤ 2 * k := by
    rw [hinter_eq]
    calc
      (Finset.univ.biUnion fun i => R ∩ R_s i).card
          ≤ ∑ i : Fin k, (R ∩ R_s i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, 2 := Finset.sum_le_sum fun i _ => hmeet i
      _ = 2 * k := by simp [mul_comm]
  have hcard_le : (R \ Finset.univ.biUnion R_s).card ≤ (rev_k B R_s R_opps ∩ R).card :=
    Finset.card_le_card hkeep
  omega

/-- Additive form of `rev_k_inter_regulus_lower_bound`. -/
lemma rev_k_inter_regulus_add_bound {k : ℕ} {B R : Finset P.Line}
    {R_s R_opps : Fin k → Finset P.Line}
    (hR_sub : R ⊆ B) (hR_card : R.card = q + 1)
    (hmeet : ∀ i : Fin k, (R ∩ R_s i).card ≤ 2) :
    q + 1 ≤ (rev_k B R_s R_opps ∩ R).card + 2 * k := by
  have := P.rev_k_inter_regulus_lower_bound (R_opps := R_opps) hR_sub hR_card hmeet
  omega

/-- If a regulus `R ⊆ B` shares a line with `rev_k B R_s R_opps`, then `R` cannot be equal to
any of the reversed reguli `R_s i`. -/
lemma not_reversed_of_mem_inter {k : ℕ} {B R : Finset P.Line}
    {R_s R_opps : Fin k → Finset P.Line}
    (hB : P.IsSpread B) (hR_sub : R ⊆ B)
    (hsub : ∀ i, R_s i ⊆ B) (hopp : ∀ i, P.IsOppRegulus (R_s i) (R_opps i))
    {x : P.Line} (hx : x ∈ rev_k B R_s R_opps ∩ R) :
    ∀ i : Fin k, R ≠ R_s i := by
  intro i heq
  rw [Finset.mem_inter] at hx
  rcases Finset.mem_union.mp hx.1 with h1 | h2
  · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, heq ▸ hx.2⟩)
  · rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hxj⟩
    exact Finset.disjoint_left.mp (P.isOppRegulus_disjoint_spread hB (hsub j) (hopp j))
      (hR_sub hx.2) hxj

/-! ### Case-2 Hall, `U_{p₀}` `k = 2`, and `b_{r₀} = q + 1` Impossibility Theorems -/

/-- **Case-2 Hall Impossibility (`q ≥ 4`)**: If `B ∩ R₀ = R` is a regulus of size `q + 1` and
`S = rev1 B R₁ R₁_opp` is a Hall spread (with `R₁ = R` or `|R ∩ R₁| ≤ 2`), then
`|S ∩ R₀| ≠ 2` for all `q ≥ 4`. -/
theorem case2_hall_impossible (hq4 : 4 ≤ q)
    {R₀ B R R₁ R₁_opp : Finset P.Line}
    (hR₀ : P.IsSpread R₀)
    (hR_eq : R = B ∩ R₀) (hR_card : R.card = q + 1)
    (hopp : P.IsOppRegulus R₁ R₁_opp)
    (hcircle : R₁ = R ∨ (R ∩ R₁).card ≤ 2) :
    (rev1 B R₁ R₁_opp ∩ R₀).card ≠ 2 := by
  have hR_sub_B : R ⊆ B := hR_eq ▸ Finset.inter_subset_left
  have hR_sub_R₀ : R ⊆ R₀ := hR_eq ▸ Finset.inter_subset_right
  rcases hcircle with rfl | hle2
  · -- If `R₁ = R`, then `rev1 B R R₁_opp ∩ R₀ = ∅`, contradicting card `2`.
    have hempty : rev1 B R₁ R₁_opp ∩ R₀ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro l hl
      rw [Finset.mem_inter] at hl
      rcases Finset.mem_union.mp hl.1 with h1 | h2
      · have hlR : l ∈ R₁ := by
          rw [hR_eq]; exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h1).1, hl.2⟩
        exact (Finset.mem_sdiff.mp h1).2 hlR
      · exact Finset.disjoint_left.mp (P.isOppRegulus_disjoint_spread hR₀ hR_sub_R₀ hopp) hl.2 h2
    rw [hempty, Finset.card_empty]
    omega
  · -- Otherwise `|R ∩ R₁| ≤ 2`, so `|S ∩ R₀| ≥ |S ∩ R| ≥ q + 1 - 2 = q - 1 ≥ 3`.
    have hrev : rev1 B R₁ R₁_opp = rev_k B (fun _ : Fin 1 => R₁) (fun _ : Fin 1 => R₁_opp) := by
      ext l; simp [rev1, rev_k]
    have hlb := P.rev_k_inter_regulus_add_bound (R_s := fun _ : Fin 1 => R₁)
      (R_opps := fun _ : Fin 1 => R₁_opp) hR_sub_B hR_card (fun _ => hle2)
    rw [← hrev] at hlb
    have hle : (rev1 B R₁ R₁_opp ∩ R).card ≤ (rev1 B R₁ R₁_opp ∩ R₀).card :=
      Finset.card_le_card (Finset.inter_subset_inter_left hR_sub_R₀)
    omega

/-- **`U_{p₀}` `k = 2` Impossibility (`q ≥ 6`)**: If `R ⊆ B ∩ R₀` has size `q + 1` and each
of two reversed reguli `R_s 0, R_s 1` meets `R` in `≤ 2` lines, then
`|rev_k B R_s R_opps ∩ R₀| ≠ 2` for all `q ≥ 6`. -/
theorem u_p0_k2_impossible (hq6 : 6 ≤ q)
    {R₀ B R : Finset P.Line} {R_s R_opps : Fin 2 → Finset P.Line}
    (hR_sub_B : R ⊆ B) (hR_sub_R₀ : R ⊆ R₀) (hR_card : R.card = q + 1)
    (hmeet : ∀ i : Fin 2, (R ∩ R_s i).card ≤ 2) :
    (rev_k B R_s R_opps ∩ R₀).card ≠ 2 := by
  have hlb := P.rev_k_inter_regulus_add_bound (R_opps := R_opps) hR_sub_B hR_card hmeet
  have hle : (rev_k B R_s R_opps ∩ R).card ≤ (rev_k B R_s R_opps ∩ R₀).card :=
    Finset.card_le_card (Finset.inter_subset_inter_left hR_sub_R₀)
  omega

/-- **`b_{r₀} = q + 1` Impossibility (`2k < q`)**: If `R ⊆ B ∩ R₀` has size `q + 1` and each
of `k` reversed reguli meets `R` in `≤ 2` lines, then `|rev_k B R_s R_opps ∩ R₀| ≥ 2` whenever
`2 * k < q` (so `|S ∩ R₀| ≤ 1` is impossible). -/
theorem b_r0_eq_q_add_one_impossible {k : ℕ} (h2k : 2 * k < q)
    {R₀ B R : Finset P.Line} {R_s R_opps : Fin k → Finset P.Line}
    (hR_sub_B : R ⊆ B) (hR_sub_R₀ : R ⊆ R₀) (hR_card : R.card = q + 1)
    (hmeet : ∀ i : Fin k, (R ∩ R_s i).card ≤ 2) :
    ¬ ((rev_k B R_s R_opps ∩ R₀).card ≤ 1) := by
  have hlb := P.rev_k_inter_regulus_add_bound (R_opps := R_opps) hR_sub_B hR_card hmeet
  have hle : (rev_k B R_s R_opps ∩ R).card ≤ (rev_k B R_s R_opps ∩ R₀).card :=
    Finset.card_le_card (Finset.inter_subset_inter_left hR_sub_R₀)
  omega

/-- Corollary of `b_r0_eq_q_add_one_impossible` for `k = 2, q ≥ 6`. -/
theorem b_r0_eq_q_add_one_impossible_k2 (hq6 : 6 ≤ q)
    {R₀ B R : Finset P.Line} {R_s R_opps : Fin 2 → Finset P.Line}
    (hR_sub_B : R ⊆ B) (hR_sub_R₀ : R ⊆ R₀) (hR_card : R.card = q + 1)
    (hmeet : ∀ i : Fin 2, (R ∩ R_s i).card ≤ 2) :
    ¬ ((rev_k B R_s R_opps ∩ R₀).card ≤ 1) :=
  P.b_r0_eq_q_add_one_impossible (by omega) hR_sub_B hR_sub_R₀ hR_card hmeet

/-- Corollary of `b_r0_eq_q_add_one_impossible` for `k = 3, q ≥ 7`. -/
theorem b_r0_eq_q_add_one_impossible_k3 (hq7 : 7 ≤ q)
    {R₀ B R : Finset P.Line} {R_s R_opps : Fin 3 → Finset P.Line}
    (hR_sub_B : R ⊆ B) (hR_sub_R₀ : R ⊆ R₀) (hR_card : R.card = q + 1)
    (hmeet : ∀ i : Fin 3, (R ∩ R_s i).card ≤ 2) :
    ¬ ((rev_k B R_s R_opps ∩ R₀).card ≤ 1) :=
  P.b_r0_eq_q_add_one_impossible (by omega) hR_sub_B hR_sub_R₀ hR_card hmeet

/-! ### Exact Threshold Equivalences and Case A / Case B Hall Impossibility Theorems -/

lemma skew_index_le_q_add_one_iff (hq : 2 ≤ q) :
    q ^ 2 - q - 2 ≤ q + 1 ↔ q ≤ 3 := by
  have hge : q + 2 ≤ q ^ 2 := by nlinarith
  constructor
  · intro h
    have : q ^ 2 ≤ 2 * q + 3 := by omega
    nlinarith
  · intro h
    interval_cases q <;> omega

lemma skew_index_le_three_q_add_one_iff (hq : 2 ≤ q) :
    q ^ 2 - q - 2 ≤ 3 * (q + 1) ↔ q ≤ 5 := by
  have hge : q + 2 ≤ q ^ 2 := by nlinarith
  constructor
  · intro h
    have : q ^ 2 ≤ 4 * q + 5 := by omega
    nlinarith
  · intro h
    interval_cases q <;> omega

lemma skew_index_le_four_q_add_two_iff (hq : 2 ≤ q) :
    q ^ 2 - q - 2 ≤ 4 * q + 2 ↔ q ≤ 5 := by
  have hge : q + 2 ≤ q ^ 2 := by nlinarith
  constructor
  · intro h
    have : q ^ 2 ≤ 5 * q + 4 := by omega
    nlinarith
  · intro h
    interval_cases q <;> omega

/-- **Hall Skew-Index Decomposition**: Given a Hall spread `S_m = rev1 B_m R_m R_m_opp` and a
family of spreads `R_of l` (`l ∈ I_m`) whose intersections with `S_m` all have size `1` and are
pairwise disjoint across `I_m` (both on `B_m` and on `R_m_opp`), every index `l ∈ I_m` falls
into one of three buckets:
1. `R_m_opp ∩ R_of l` is nonempty (`≤ q + 1` indices),
2. `R_m ∩ R_of l` is nonempty (`≤ q + 1` indices), or
3. `(B_m ∩ R_of l).card = 1` (single-hit indices of the regular base `B_m`).

Consequently `I_m.card ≤ (q + 1) + |{l ∈ I_m | |B_m ∩ R_of l| = 1}| + (q + 1)`. -/
theorem hall_skew_index_le {I_m B_m R_m R_m_opp : Finset P.Line}
    (R_of : P.Line → Finset P.Line)
    (hRm_card : R_m.card = q + 1) (hRm_opp_card : R_m_opp.card = q + 1)
    (hinter1 : ∀ l ∈ I_m, (rev1 B_m R_m R_m_opp ∩ R_of l).card = 1)
    (hdisj_opp : ∀ l₁ ∈ I_m, ∀ l₂ ∈ I_m, l₁ ≠ l₂ →
      Disjoint (R_m_opp ∩ R_of l₁) (R_m_opp ∩ R_of l₂))
    (hdisj_Rm : ∀ l₁ ∈ I_m, ∀ l₂ ∈ I_m, l₁ ≠ l₂ →
      Disjoint (R_m ∩ R_of l₁) (R_m ∩ R_of l₂)) :
    I_m.card ≤
      (q + 1) + (I_m.filter fun l => (B_m ∩ R_of l).card = 1).card + (q + 1) := by
  set A₁ := I_m.filter fun l => (R_m_opp ∩ R_of l).Nonempty
  set A₂ := I_m.filter fun l => (B_m ∩ R_of l).card = 1
  set A₃ := I_m.filter fun l => (R_m ∩ R_of l).Nonempty
  have hcov : I_m ⊆ A₁ ∪ A₂ ∪ A₃ := by
    intro l hl
    by_cases h1 : (R_m_opp ∩ R_of l).Nonempty
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl, h1⟩))
    · by_cases h3 : (R_m ∩ R_of l).Nonempty
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, h3⟩)
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hl, ?_⟩
        rw [Finset.not_nonempty_iff_eq_empty] at h1 h3
        have heq : B_m ∩ R_of l = rev1 B_m R_m R_m_opp ∩ R_of l := by
          ext x
          simp only [rev1, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · intro ⟨hxB, hxR⟩
            refine ⟨Or.inl ⟨hxB, ?_⟩, hxR⟩
            intro hxRm
            have : x ∈ R_m ∩ R_of l := Finset.mem_inter.mpr ⟨hxRm, hxR⟩
            rw [h3] at this
            exact Finset.notMem_empty x this
          · rintro ⟨⟨hxB, _⟩ | hxOpp, hxR⟩
            · exact ⟨hxB, hxR⟩
            · exfalso
              have : x ∈ R_m_opp ∩ R_of l := Finset.mem_inter.mpr ⟨hxOpp, hxR⟩
              rw [h1] at this
              exact Finset.notMem_empty x this
        rw [heq, hinter1 l hl]
  have hA₁_le : A₁.card ≤ q + 1 := by
    rw [← hRm_opp_card]
    refine Finset.card_le_card_of_injOn
      (fun l => if h : (R_m_opp ∩ R_of l).Nonempty then h.choose else l) ?_ ?_
    · intro l hl
      have hne : (R_m_opp ∩ R_of l).Nonempty := (Finset.mem_filter.mp hl).2
      simp only [hne, ↓reduceDIte]
      exact (Finset.mem_inter.mp hne.choose_spec).1
    · intro l₁ hl₁ l₂ hl₂ heq
      have h1 := Finset.mem_filter.mp hl₁
      have h2 := Finset.mem_filter.mp hl₂
      simp only [h1.2, h2.2, ↓reduceDIte] at heq
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj_opp l₁ h1.1 l₂ h2.1 hne)
        h1.2.choose_spec (heq ▸ h2.2.choose_spec)
  have hA₃_le : A₃.card ≤ q + 1 := by
    rw [← hRm_card]
    refine Finset.card_le_card_of_injOn
      (fun l => if h : (R_m ∩ R_of l).Nonempty then h.choose else l) ?_ ?_
    · intro l hl
      have hne : (R_m ∩ R_of l).Nonempty := (Finset.mem_filter.mp hl).2
      simp only [hne, ↓reduceDIte]
      exact (Finset.mem_inter.mp hne.choose_spec).1
    · intro l₁ hl₁ l₂ hl₂ heq
      have h1 := Finset.mem_filter.mp hl₁
      have h2 := Finset.mem_filter.mp hl₂
      simp only [h1.2, h2.2, ↓reduceDIte] at heq
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj_Rm l₁ h1.1 l₂ h2.1 hne)
        h1.2.choose_spec (heq ▸ h2.2.choose_spec)
  calc
    I_m.card ≤ (A₁ ∪ A₂ ∪ A₃).card := Finset.card_le_card hcov
    _ ≤ (A₁ ∪ A₂).card + A₃.card := Finset.card_union_le _ _
    _ ≤ A₁.card + A₂.card + A₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (q + 1) + A₂.card + (q + 1) := by omega

/-- **Case A Regular Impossibility (`q ≥ 4`)**: When every skew index `l ∈ I_m` must be a
single-hit index of the regular spread `S_m` and at most `q + 1` such single-hit indices exist,
`q^2 - q - 2 ≤ q + 1` forces `q ≤ 3`, impossible for all `q ≥ 4`. -/
theorem caseA_regular_impossible (hq4 : 4 ≤ q)
    {R₀ S_m : Finset P.Line} (hR₀ : P.IsSpread R₀)
    {p₀ l₁ m : P.Line} (hp₀ : p₀ ∈ R₀) (hl₁ : l₁ ∈ R₀) (hne : p₀ ≠ l₁)
    (hm_not : m ∉ R₀)
    (hskew_p₀ : Disjoint (P.linePts m) (P.linePts p₀))
    (hskew_l₁ : Disjoint (P.linePts m) (P.linePts l₁))
    (R_of : P.Line → Finset P.Line)
    (hinter1 : ∀ l ∈ ((R₀.erase p₀).erase l₁).filter (fun l => Disjoint (P.linePts m) (P.linePts l)),
      (S_m ∩ R_of l).card = 1)
    (hsingle_le : ((((R₀.erase p₀).erase l₁).filter
      (fun l => Disjoint (P.linePts m) (P.linePts l))).filter
      (fun l => (S_m ∩ R_of l).card = 1)).card ≤ q + 1) :
    False := by
  set I_m := ((R₀.erase p₀).erase l₁).filter fun l => Disjoint (P.linePts m) (P.linePts l)
  have hI_card : I_m.card = q ^ 2 - q - 2 :=
    P.skew_index_count hR₀ hp₀ hl₁ hne hm_not hskew_p₀ hskew_l₁
  have hfilt_eq : I_m.filter (fun l => (S_m ∩ R_of l).card = 1) = I_m :=
    Finset.filter_true_of_mem hinter1
  rw [hfilt_eq, hI_card] at hsingle_le
  have hle3 : q ≤ 3 := (skew_index_le_q_add_one_iff P.hq).mp hsingle_le
  omega

/-- **Case A Subcase `(1a)` Hall Impossibility (`q ≥ 6`)**: Combining `skew_index_count` with
`hall_skew_index_le` when the regular base `B_m` has at most `q + 1` single-hit indices gives
`q^2 - q - 2 ≤ 3 * (q + 1)`, forcing `q ≤ 5`, impossible for all `q ≥ 6`. -/
theorem caseA_1a_hall_impossible (hq6 : 6 ≤ q)
    {R₀ B_m R_m R_m_opp : Finset P.Line} (hR₀ : P.IsSpread R₀)
    (hRm_card : R_m.card = q + 1) (hRm_opp_card : R_m_opp.card = q + 1)
    {p₀ l₁ m : P.Line} (hp₀ : p₀ ∈ R₀) (hl₁ : l₁ ∈ R₀) (hne : p₀ ≠ l₁)
    (hm_not : m ∉ R₀)
    (hskew_p₀ : Disjoint (P.linePts m) (P.linePts p₀))
    (hskew_l₁ : Disjoint (P.linePts m) (P.linePts l₁))
    (R_of : P.Line → Finset P.Line)
    (hinter1 : ∀ l ∈ ((R₀.erase p₀).erase l₁).filter (fun l => Disjoint (P.linePts m) (P.linePts l)),
      (rev1 B_m R_m R_m_opp ∩ R_of l).card = 1)
    (hdisj_opp : ∀ l₁' ∈ ((R₀.erase p₀).erase l₁).filter (fun l => Disjoint (P.linePts m) (P.linePts l)),
      ∀ l₂' ∈ ((R₀.erase p₀).erase l₁).filter (fun l => Disjoint (P.linePts m) (P.linePts l)),
      l₁' ≠ l₂' → Disjoint (R_m_opp ∩ R_of l₁') (R_m_opp ∩ R_of l₂'))
    (hdisj_Rm : ∀ l₁' ∈ ((R₀.erase p₀).erase l₁).filter (fun l => Disjoint (P.linePts m) (P.linePts l)),
      ∀ l₂' ∈ ((R₀.erase p₀).erase l₁).filter (fun l => Disjoint (P.linePts m) (P.linePts l)),
      l₁' ≠ l₂' → Disjoint (R_m ∩ R_of l₁') (R_m ∩ R_of l₂'))
    (hsingle_le : ((((R₀.erase p₀).erase l₁).filter
      (fun l => Disjoint (P.linePts m) (P.linePts l))).filter
      (fun l => (B_m ∩ R_of l).card = 1)).card ≤ q + 1) :
    False := by
  set I_m := ((R₀.erase p₀).erase l₁).filter fun l => Disjoint (P.linePts m) (P.linePts l)
  have hI_card : I_m.card = q ^ 2 - q - 2 :=
    P.skew_index_count hR₀ hp₀ hl₁ hne hm_not hskew_p₀ hskew_l₁
  have hle := P.hall_skew_index_le R_of hRm_card hRm_opp_card hinter1 hdisj_opp hdisj_Rm
  have hbound : q ^ 2 - q - 2 ≤ 3 * (q + 1) := by
    rw [← hI_card]
    omega
  have hle5 : q ≤ 5 := (skew_index_le_three_q_add_one_iff P.hq).mp hbound
  omega

/-- **Case B ALL Hall Impossibility (odd `q ≥ 7`)**: When the Case B single-hit indices of `B_m`
are covered by at most `q` polar fibers each of size `≤ 2` (as bounded algebraically for odd `q`
by `conic_polar_inter_le_two`), `hall_skew_index_le` yields
`q^2 - q - 2 ≤ (q + 1) + 2 * q + (q + 1) = 4 * q + 2`, forcing `q ≤ 5`, impossible for all
odd `q ≥ 7`. -/
theorem caseB_all_hall_impossible (hq7 : 7 ≤ q) (_hodd : Odd q)
    {R₀ B_m R_m R_m_opp : Finset P.Line} (hR₀ : P.IsSpread R₀)
    (hRm_card : R_m.card = q + 1) (hRm_opp_card : R_m_opp.card = q + 1)
    {p₀ l₁ m : P.Line} (hp₀ : p₀ ∈ R₀) (hl₁ : l₁ ∈ R₀) (hne : p₀ ≠ l₁)
    (hm_not : m ∉ R₀)
    (hskew_p₀ : Disjoint (P.linePts m) (P.linePts p₀))
    (hskew_l₁ : Disjoint (P.linePts m) (P.linePts l₁))
    (R_of : P.Line → Finset P.Line)
    (hinter1 : ∀ l ∈ ((R₀.erase p₀).erase l₁).filter (fun l => Disjoint (P.linePts m) (P.linePts l)),
      (rev1 B_m R_m R_m_opp ∩ R_of l).card = 1)
    (hdisj_opp : ∀ l₁' ∈ ((R₀.erase p₀).erase l₁).filter (fun l => Disjoint (P.linePts m) (P.linePts l)),
      ∀ l₂' ∈ ((R₀.erase p₀).erase l₁).filter (fun l => Disjoint (P.linePts m) (P.linePts l)),
      l₁' ≠ l₂' → Disjoint (R_m_opp ∩ R_of l₁') (R_m_opp ∩ R_of l₂'))
    (hdisj_Rm : ∀ l₁' ∈ ((R₀.erase p₀).erase l₁).filter (fun l => Disjoint (P.linePts m) (P.linePts l)),
      ∀ l₂' ∈ ((R₀.erase p₀).erase l₁).filter (fun l => Disjoint (P.linePts m) (P.linePts l)),
      l₁' ≠ l₂' → Disjoint (R_m ∩ R_of l₁') (R_m ∩ R_of l₂'))
    {ι : Type*} [DecidableEq ι] (Polars : Finset ι) (hPolars_card : Polars.card ≤ q)
    (polarOf : P.Line → ι)
    (hpolar_mem : ∀ l ∈ (((R₀.erase p₀).erase l₁).filter
      (fun l => Disjoint (P.linePts m) (P.linePts l))).filter
      (fun l => (B_m ∩ R_of l).card = 1), polarOf l ∈ Polars)
    (hpolar_le2 : ∀ u ∈ Polars,
      (((((R₀.erase p₀).erase l₁).filter
        (fun l => Disjoint (P.linePts m) (P.linePts l))).filter
        (fun l => (B_m ∩ R_of l).card = 1)).filter (fun l => polarOf l = u)).card ≤ 2) :
    False := by
  set I_m := ((R₀.erase p₀).erase l₁).filter fun l => Disjoint (P.linePts m) (P.linePts l)
  set A₂ := I_m.filter fun l => (B_m ∩ R_of l).card = 1
  have hI_card : I_m.card = q ^ 2 - q - 2 :=
    P.skew_index_count hR₀ hp₀ hl₁ hne hm_not hskew_p₀ hskew_l₁
  have hA₂_le : A₂.card ≤ 2 * q := by
    have hcov : A₂ ⊆ Polars.biUnion (fun u => A₂.filter fun l => polarOf l = u) := by
      intro l hl
      exact Finset.mem_biUnion.mpr ⟨polarOf l, hpolar_mem l hl, Finset.mem_filter.mpr ⟨hl, rfl⟩⟩
    calc
      A₂.card ≤ (Polars.biUnion fun u => A₂.filter fun l => polarOf l = u).card :=
        Finset.card_le_card hcov
      _ ≤ ∑ u ∈ Polars, (A₂.filter fun l => polarOf l = u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Polars, 2 := Finset.sum_le_sum hpolar_le2
      _ = Polars.card * 2 := by simp
      _ ≤ 2 * q := by omega
  have hle := P.hall_skew_index_le R_of hRm_card hRm_opp_card hinter1 hdisj_opp hdisj_Rm
  have hbound : q ^ 2 - q - 2 ≤ 4 * q + 2 := by
    rw [← hI_card]
    change I_m.card ≤ (q + 1) + A₂.card + (q + 1) at hle
    omega
  have hle5 : q ≤ 5 := (skew_index_le_four_q_add_two_iff P.hq).mp hbound
  omega

/-! ### Unique Regular Base Theorem (Reversal Distance `≤ 3`) -/

lemma rev3_inter_le_two_q_add_four_iff (hq : 2 ≤ q) :
    q ^ 2 + 1 - 3 * (q + 1) ≤ 2 * q + 4 ↔ q ≤ 6 := by
  constructor
  · intro h
    have : q ^ 2 + 1 ≤ 5 * q + 7 := by omega
    nlinarith
  · intro h
    interval_cases q <;> omega

/-- **Unique Regular Base Theorem (`q ≥ 7`)**: Suppose `S` is a spread, `R₀` is a regular
spread, and every regular spread `B' ≠ R₀` satisfies `(B' ∩ S).card ≤ 2 * q + 4`. Then `R₀`
is the unique regular spread at reversal distance `k ≤ 3` from `S`. -/
theorem unique_regular_base_dist_le_3 (hq7 : 7 ≤ q)
    (IsRegular : Finset P.Line → Prop)
    {S R₀ B' : Finset P.Line}
    (hB'_spread : P.IsSpread B') (hB'_reg : IsRegular B')
    (hinter_bound : ∀ B : Finset P.Line, IsRegular B → B ≠ R₀ → (B ∩ S).card ≤ 2 * q + 4)
    {k : ℕ} (hk : k ≤ 3)
    {R_s R_opps : Fin k → Finset P.Line}
    (hsub : ∀ i, R_s i ⊆ B')
    (hopp : ∀ i, P.IsOppRegulus (R_s i) (R_opps i))
    (hdisj : Pairwise fun i j => Disjoint (R_s i) (R_s j))
    (hS_eq : S = rev_k B' R_s R_opps) :
    B' = R₀ := by
  by_contra hne
  have hupper : (B' ∩ S).card ≤ 2 * q + 4 := hinter_bound B' hB'_reg hne
  have hcard : (B' ∩ S).card = q ^ 2 + 1 - k * (q + 1) := by
    rw [hS_eq]
    exact P.card_inter_rev_k hB'_spread hsub hopp hdisj
  have hk_mul : k * (q + 1) ≤ 3 * (q + 1) := Nat.mul_le_mul_right (q + 1) hk
  have hle : q ^ 2 + 1 - 3 * (q + 1) ≤ 2 * q + 4 := by omega
  have hq6 : q ≤ 6 := (rev3_inter_le_two_q_add_four_iff P.hq).mp hle
  omega

end PG3
end Graphs.Steiner
