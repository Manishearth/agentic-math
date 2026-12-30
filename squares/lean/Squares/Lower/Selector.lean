import Squares.Geometry
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
# Directional-Selector Lower-Bound Soundness

Lean 4 formalization of the directional-selector counting method for
unit-square packing lower bounds in `[0, L]²`:

* `IsHomogeneous`, `shadowHalfWidth`, `Claims`: support-function characterization of
  when a unit square claims a directional functional `q : ℝ × ℝ → ℝ`.
* `claims_disjoint_of_closed_disjoint`: Hahn–Banach separation implies closed-disjoint
  unit squares cannot simultaneously claim the same homogeneous functional.
* `exists_strictly_tilted_closed_disjoint` ("A Little Room"): any valid packing in
  `[0, L']²` with `0 < L' < L` dilates and slightly rotates to a pairwise
  closed-disjoint, strictly tilted family of `n` unit squares in `[0, L]²`.
* `D4Elem`: exact dihedral `D₄` action on `[0, L]²` and `UnitSquare`, preserving
  containment, closed-disjointness, and mapping every strictly tilted square in
  `[0, L]²` (up to quarter-turn equivalence) into the fundamental domain `InFundDomain`.
* `SelectorPiece`, `shiftedSelector`, `claimSet`, `pieceClaimMeasure`,
  `pieceClaimLowerBound`, `claimedWeight`, `totalMass`.
* `selectorMeasure_no_packing_lt`: master counting theorem turning a pointwise
  fundamental-domain claim-weight lower bound into `NoPacking n L'` for all `0 < L' < L`.
-/

namespace Squares.Lower

open scoped BigOperators
open MeasureTheory

/-! ## Support functions, homogeneity, and claims -/

/-- A functional `q : ℝ × ℝ → ℝ` is 1-homogeneous if `q (c * v₁, c * v₂) = c * q (v₁, v₂)`. -/
def IsHomogeneous (q : ℝ × ℝ → ℝ) : Prop :=
  ∀ (c : ℝ) (v : ℝ × ℝ), q (c * v.1, c * v.2) = c * q v

/-- Half-width of the orthogonal shadow (support function centered at the origin) of `sq`
in direction `v = (v.1, v.2)`. -/
noncomputable def shadowHalfWidth (sq : UnitSquare) (v : ℝ × ℝ) : ℝ :=
  (|sq.cos * v.1 + sq.sin * v.2| + |-sq.sin * v.1 + sq.cos * v.2|) / 2

/-- A unit square `sq` claims a functional `q` if for every direction `v`, `q v` lies in
the orthogonal projection interval of `sq` onto `v`. -/
def Claims (sq : UnitSquare) (q : ℝ × ℝ → ℝ) : Prop :=
  ∀ v : ℝ × ℝ, |q v - (sq.cx * v.1 + sq.cy * v.2)| ≤ shadowHalfWidth sq v

lemma shadowHalfWidth_nonneg (sq : UnitSquare) (v : ℝ × ℝ) :
    0 ≤ shadowHalfWidth sq v := by
  unfold shadowHalfWidth
  positivity

private lemma sign_half_mul' (x : ℝ) :
    (if 0 ≤ x then (1 / 2 : ℝ) else -(1 / 2)) * x = |x| / 2 := by
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (not_le.mp h)]; ring

private lemma abs_sign_half' (x : ℝ) :
    |if 0 ≤ x then (1 / 2 : ℝ) else -(1 / 2)| = 1 / 2 := by
  split_ifs <;> norm_num

/-- Every unit square achieves its maximum linear functional value `(cx·v₁ + cy·v₂) + shadowHalfWidth`
at a point of `closedSquare sq`. -/
lemma exists_mem_closedSquare_dot_add (sq : UnitSquare) (v : ℝ × ℝ) :
    ∃ p ∈ closedSquare sq,
      p.1 * v.1 + p.2 * v.2 = (sq.cx * v.1 + sq.cy * v.2) + shadowHalfWidth sq v := by
  let a : ℝ := sq.cos * v.1 + sq.sin * v.2
  let b : ℝ := -sq.sin * v.1 + sq.cos * v.2
  let u : ℝ := if 0 ≤ a then (1 / 2 : ℝ) else -(1 / 2)
  let w : ℝ := if 0 ≤ b then (1 / 2 : ℝ) else -(1 / 2)
  refine ⟨sq.worldPoint u w, ?_, ?_⟩
  · simp only [closedSquare, Set.mem_ofPred_eq, sq.localX_worldPoint, sq.localY_worldPoint]
    exact ⟨le_of_eq (abs_sign_half' a), le_of_eq (abs_sign_half' b)⟩
  · have hu : u * a = |a| / 2 := sign_half_mul' a
    have hw : w * b = |b| / 2 := sign_half_mul' b
    simp only [UnitSquare.worldPoint, shadowHalfWidth]
    have hlin : (sq.cx + u * sq.cos - w * sq.sin) * v.1 +
        (sq.cy + u * sq.sin + w * sq.cos) * v.2 =
        (sq.cx * v.1 + sq.cy * v.2) + u * a + w * b := by
      dsimp only [a, b]; ring
    rw [hlin, hu, hw]
    dsimp only [a, b]; ring

/-- Every unit square achieves its minimum linear functional value `(cx·v₁ + cy·v₂) - shadowHalfWidth`
at a point of `closedSquare sq`. -/
lemma exists_mem_closedSquare_dot_sub (sq : UnitSquare) (v : ℝ × ℝ) :
    ∃ p ∈ closedSquare sq,
      p.1 * v.1 + p.2 * v.2 = (sq.cx * v.1 + sq.cy * v.2) - shadowHalfWidth sq v := by
  let a : ℝ := sq.cos * v.1 + sq.sin * v.2
  let b : ℝ := -sq.sin * v.1 + sq.cos * v.2
  let u : ℝ := -(if 0 ≤ a then (1 / 2 : ℝ) else -(1 / 2))
  let w : ℝ := -(if 0 ≤ b then (1 / 2 : ℝ) else -(1 / 2))
  refine ⟨sq.worldPoint u w, ?_, ?_⟩
  · simp only [closedSquare, Set.mem_ofPred_eq, sq.localX_worldPoint, sq.localY_worldPoint,
      u, w, abs_neg]
    exact ⟨le_of_eq (abs_sign_half' a), le_of_eq (abs_sign_half' b)⟩
  · have hu : u * a = -(|a| / 2) := by
      dsimp only [u]; rw [neg_mul, sign_half_mul']
    have hw : w * b = -(|b| / 2) := by
      dsimp only [w]; rw [neg_mul, sign_half_mul']
    simp only [UnitSquare.worldPoint, shadowHalfWidth]
    have hlin : (sq.cx + u * sq.cos - w * sq.sin) * v.1 +
        (sq.cy + u * sq.sin + w * sq.cos) * v.2 =
        (sq.cx * v.1 + sq.cy * v.2) + u * a + w * b := by
      dsimp only [a, b]; ring
    rw [hlin, hu, hw]
    dsimp only [a, b]; ring

/-! ## Compactness, convexity, and Hahn–Banach disjointness -/

lemma closedSquare_eq_image_worldPoint (sq : UnitSquare) :
    closedSquare sq =
      (fun p : ℝ × ℝ => sq.worldPoint p.1 p.2) ''
        (Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
  ext p
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨(sq.localX p, sq.localY p), ?_, ?_⟩
    · simp only [Set.mem_prod, Set.mem_Icc]
      exact ⟨abs_le.mp hx, abs_le.mp hy⟩
    · ext
      · simp only [UnitSquare.worldPoint]
        linarith [sq.world_sub_cx p]
      · simp only [UnitSquare.worldPoint]
        linarith [sq.world_sub_cy p]
  · rintro ⟨q, hq, rfl⟩
    simp only [Set.mem_prod, Set.mem_Icc] at hq
    simp only [closedSquare, Set.mem_ofPred_eq, sq.localX_worldPoint, sq.localY_worldPoint]
    exact ⟨abs_le.mpr hq.1, abs_le.mpr hq.2⟩

lemma closedSquare_isCompact (sq : UnitSquare) : IsCompact (closedSquare sq) := by
  rw [closedSquare_eq_image_worldPoint]
  refine (isCompact_Icc.prod isCompact_Icc).image ?_
  unfold UnitSquare.worldPoint
  fun_prop

lemma closedSquare_isClosed (sq : UnitSquare) : IsClosed (closedSquare sq) :=
  (closedSquare_isCompact sq).isClosed

lemma closedSquare_convex (sq : UnitSquare) : Convex ℝ (closedSquare sq) := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hpx, hpy⟩
  rcases hq with ⟨hqx, hqy⟩
  have h1 : sq.localX (a • p + b • q) = a * sq.localX p + b * sq.localX q := by
    simp only [UnitSquare.localX, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul]
    have hcx : a * p.1 + b * q.1 - sq.cx = a * (p.1 - sq.cx) + b * (q.1 - sq.cx) := by
      calc
        a * p.1 + b * q.1 - sq.cx = a * p.1 + b * q.1 - (a + b) * sq.cx := by rw [hab, one_mul]
        _ = a * (p.1 - sq.cx) + b * (q.1 - sq.cx) := by ring
    have hcy : a * p.2 + b * q.2 - sq.cy = a * (p.2 - sq.cy) + b * (q.2 - sq.cy) := by
      calc
        a * p.2 + b * q.2 - sq.cy = a * p.2 + b * q.2 - (a + b) * sq.cy := by rw [hab, one_mul]
        _ = a * (p.2 - sq.cy) + b * (q.2 - sq.cy) := by ring
    rw [hcx, hcy]
    ring
  have h2 : sq.localY (a • p + b • q) = a * sq.localY p + b * sq.localY q := by
    simp only [UnitSquare.localY, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul]
    have hcx : a * p.1 + b * q.1 - sq.cx = a * (p.1 - sq.cx) + b * (q.1 - sq.cx) := by
      calc
        a * p.1 + b * q.1 - sq.cx = a * p.1 + b * q.1 - (a + b) * sq.cx := by rw [hab, one_mul]
        _ = a * (p.1 - sq.cx) + b * (q.1 - sq.cx) := by ring
    have hcy : a * p.2 + b * q.2 - sq.cy = a * (p.2 - sq.cy) + b * (q.2 - sq.cy) := by
      calc
        a * p.2 + b * q.2 - sq.cy = a * p.2 + b * q.2 - (a + b) * sq.cy := by rw [hab, one_mul]
        _ = a * (p.2 - sq.cy) + b * (q.2 - sq.cy) := by ring
    rw [hcx, hcy]
    ring
  refine ⟨?_, ?_⟩
  · rw [h1]
    calc
      |a * sq.localX p + b * sq.localX q|
        ≤ |a * sq.localX p| + |b * sq.localX q| := abs_add_le _ _
      _ = a * |sq.localX p| + b * |sq.localX q| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (1 / 2) + b * (1 / 2) := by gcongr
      _ = 1 / 2 := by linarith
  · rw [h2]
    calc
      |a * sq.localY p + b * sq.localY q|
        ≤ |a * sq.localY p| + |b * sq.localY q| := abs_add_le _ _
      _ = a * |sq.localY p| + b * |sq.localY q| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (1 / 2) + b * (1 / 2) := by gcongr
      _ = 1 / 2 := by linarith

/-- **Disjointness Lemma**: if two unit squares are closed-disjoint, no homogeneous
functional can be claimed by both. -/
theorem claims_disjoint_of_closed_disjoint {s₁ s₂ : UnitSquare}
    (hdisj : Disjoint (closedSquare s₁) (closedSquare s₂))
    {q : ℝ × ℝ → ℝ} (_hq : IsHomogeneous q) :
    ¬ (Claims s₁ q ∧ Claims s₂ q) := by
  rintro ⟨hc₁, hc₂⟩
  obtain ⟨f, u, v, hfu, huv, hfv⟩ :=
    geometric_hahn_banach_compact_closed
      (closedSquare_convex s₁) (closedSquare_isCompact s₁)
      (closedSquare_convex s₂) (closedSquare_isClosed s₂) hdisj
  let dir : ℝ × ℝ := (f (1, 0), f (0, 1))
  have hf_eval : ∀ p : ℝ × ℝ, f p = p.1 * dir.1 + p.2 * dir.2 := by
    intro p
    have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul]
    simp [dir, smul_eq_mul]
  obtain ⟨p₁, hp₁, hdot₁⟩ := exists_mem_closedSquare_dot_add s₁ dir
  obtain ⟨p₂, hp₂, hdot₂⟩ := exists_mem_closedSquare_dot_sub s₂ dir
  have h1 : (s₁.cx * dir.1 + s₁.cy * dir.2) + shadowHalfWidth s₁ dir < u := by
    rw [← hdot₁, ← hf_eval p₁]
    exact hfu p₁ hp₁
  have h2 : v < (s₂.cx * dir.1 + s₂.cy * dir.2) - shadowHalfWidth s₂ dir := by
    rw [← hdot₂, ← hf_eval p₂]
    exact hfv p₂ hp₂
  have hq₁ : q dir ≤ (s₁.cx * dir.1 + s₁.cy * dir.2) + shadowHalfWidth s₁ dir := by
    linarith [(abs_le.mp (hc₁ dir)).2]
  have hq₂ : (s₂.cx * dir.1 + s₂.cy * dir.2) - shadowHalfWidth s₂ dir ≤ q dir := by
    linarith [(abs_le.mp (hc₂ dir)).1]
  linarith

/-! ## Step 1: "A Little Room" (dilation + small shared rotation) -/

private lemma bad_rotation_subsingleton (θ ε : ℝ) (hε : ε ≤ Real.pi / 2) :
    {δ : ℝ | δ ∈ Set.Ioo 0 ε ∧ (Real.cos (θ + δ) = 0 ∨ Real.sin (θ + δ) = 0)}.Subsingleton := by
  intro δ₁ h₁ δ₂ h₂
  by_contra hne
  have hsin2 : ∀ δ, Real.cos (θ + δ) = 0 ∨ Real.sin (θ + δ) = 0 →
      Real.sin (2 * (θ + δ)) = 0 := by
    intro δ h
    rw [Real.sin_two_mul]
    rcases h with hc | hs
    · simp [hc]
    · simp [hs]
  have hs1 : Real.sin (2 * (θ + δ₁)) = 0 := hsin2 δ₁ h₁.2
  have hs2 : Real.sin (2 * (θ + δ₂)) = 0 := hsin2 δ₂ h₂.2
  rw [Real.sin_eq_zero_iff] at hs1 hs2
  obtain ⟨k₁, hk₁⟩ := hs1
  obtain ⟨k₂, hk₂⟩ := hs2
  have hdiff : ((k₂ - k₁ : ℤ) : ℝ) * Real.pi = 2 * (δ₂ - δ₁) := by
    push_cast
    linarith
  have habs_lt : |2 * (δ₂ - δ₁)| < Real.pi := by
    have h1lo : 0 < δ₁ := h₁.1.1
    have h1hi : δ₁ < ε := h₁.1.2
    have h2lo : 0 < δ₂ := h₂.1.1
    have h2hi : δ₂ < ε := h₂.1.2
    rw [abs_lt]
    constructor <;> linarith
  have hk_abs : |((k₂ - k₁ : ℤ) : ℝ)| < 1 := by
    rw [← hdiff, abs_mul, abs_of_pos Real.pi_pos] at habs_lt
    nlinarith [Real.pi_pos]
  have hk_int : k₂ - k₁ = 0 := by
    have h1 : (-(1 : ℤ) : ℝ) < ((k₂ - k₁ : ℤ) : ℝ) ∧ ((k₂ - k₁ : ℤ) : ℝ) < (1 : ℤ) := by
      have := abs_lt.mp hk_abs
      simpa using this
    have hlt1 : (-1 : ℤ) < k₂ - k₁ := by exact_mod_cast h1.1
    have hlt2 : k₂ - k₁ < 1 := by exact_mod_cast h1.2
    omega
  rw [hk_int] at hdiff
  simp at hdiff
  apply hne
  linarith

/-- **Step 1 ("A Little Room")**: Any valid packing of `n` unit squares in `[0, L']²` with
`0 < L' < L` can be dilated and slightly rotated to yield `n` pairwise closed-disjoint,
strictly tilted unit squares contained in `[0, L]²`. -/
theorem exists_strictly_tilted_closed_disjoint {n : ℕ} {L' L : ℝ}
    (hpack : ValidPacking n L') (hL' : 0 < L') (hL : L' < L) :
    ∃ f : Fin n → UnitSquare,
      (∀ i, ContainedIn (f i) L) ∧
      (∀ i j, i ≠ j → Disjoint (closedSquare (f i)) (closedSquare (f j))) ∧
      (∀ i, (f i).cos ≠ 0 ∧ (f i).sin ≠ 0) := by
  obtain ⟨f₀, hcont₀, hdisj₀⟩ := hpack
  let lam : ℝ := L / L'
  have hlam_gt : 1 < lam := by
    dsimp only [lam]
    exact (one_lt_div hL').mpr hL
  have hlam_pos : 0 < lam := by linarith
  have hcont_trig : ContinuousAt (fun x : ℝ => |Real.cos x| + |Real.sin x|) 0 := by
    fun_prop
  have htrig_near : ∃ ε₀ > 0, ∀ δ : ℝ, |δ| < ε₀ → |Real.cos δ| + |Real.sin δ| < lam := by
    have hlt0 : |Real.cos 0| + |Real.sin 0| < lam := by simpa using hlam_gt
    obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.continuousAt_iff.mp hcont_trig (lam - 1) (by linarith)
    refine ⟨ε₀, hε₀_pos, fun δ hδ => ?_⟩
    have hdist := hε₀ (by simpa [Real.dist_eq] using hδ)
    rw [Real.dist_eq, Real.cos_zero, Real.sin_zero] at hdist
    simp only [abs_one, abs_zero, add_zero] at hdist
    linarith [(abs_lt.mp hdist).2]
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := htrig_near
  let ε : ℝ := min ε₀ (Real.pi / 2)
  have hε_pos : 0 < ε := lt_min hε₀_pos (by positivity)
  have hε_le_pi : ε ≤ Real.pi / 2 := min_le_right _ _
  have hε_le_eps0 : ε ≤ ε₀ := min_le_left _ _
  let bad : Set ℝ :=
    ⋃ i : Fin n,
      {δ : ℝ | δ ∈ Set.Ioo 0 ε ∧
        (Real.cos ((f₀ i).theta + δ) = 0 ∨ Real.sin ((f₀ i).theta + δ) = 0)}
  have hbad_fin : bad.Finite :=
    Set.finite_iUnion (fun i => (bad_rotation_subsingleton (f₀ i).theta ε hε_le_pi).finite)
  have hgood_inf : (Set.Ioo (0 : ℝ) ε \ bad).Infinite :=
    (Set.Ioo_infinite hε_pos).sdiff hbad_fin
  obtain ⟨δ, hδ_ioo, hδ_not_bad⟩ := hgood_inf.nonempty
  have hδ_pos : 0 < δ := hδ_ioo.1
  have hδ_lt_eps : δ < ε := hδ_ioo.2
  have hδ_sum_lt : |Real.cos δ| + |Real.sin δ| < lam :=
    hε₀ δ (by rw [abs_of_pos hδ_pos]; linarith)
  let f : Fin n → UnitSquare := fun i =>
    ⟨lam * (f₀ i).cx, lam * (f₀ i).cy, (f₀ i).theta + δ⟩
  have hmem_open : ∀ (i : Fin n) (p : ℝ × ℝ),
      p ∈ closedSquare (f i) → (p.1 / lam, p.2 / lam) ∈ openSquare (f₀ i) := by
    intro i p hp
    rcases hp with ⟨hux, huy⟩
    set u' : ℝ := (f i).localX p
    set v' : ℝ := (f i).localY p
    have hdx : p.1 / lam - (f₀ i).cx = (p.1 - (f i).cx) / lam := by
      dsimp only [f]; field_simp
    have hdy : p.2 / lam - (f₀ i).cy = (p.2 - (f i).cy) / lam := by
      dsimp only [f]; field_simp
    have hcos_add : (f i).cos = (f₀ i).cos * Real.cos δ - (f₀ i).sin * Real.sin δ := by
      change Real.cos ((f₀ i).theta + δ) = _
      exact Real.cos_add (f₀ i).theta δ
    have hsin_add : (f i).sin = (f₀ i).sin * Real.cos δ + (f₀ i).cos * Real.sin δ := by
      change Real.sin ((f₀ i).theta + δ) = _
      exact Real.sin_add (f₀ i).theta δ
    have hlocX : (f₀ i).localX (p.1 / lam, p.2 / lam) =
        (u' * Real.cos δ - v' * Real.sin δ) / lam := by
      have hcs := Real.cos_sq_add_sin_sq δ
      simp only [UnitSquare.localX, hdx, hdy]
      have hnum : (p.1 - (f i).cx) * (f₀ i).cos + (p.2 - (f i).cy) * (f₀ i).sin =
          u' * Real.cos δ - v' * Real.sin δ := by
        dsimp only [u', v', UnitSquare.localX, UnitSquare.localY]
        rw [hcos_add, hsin_add]
        linear_combination -((p.1 - (f i).cx) * (f₀ i).cos + (p.2 - (f i).cy) * (f₀ i).sin) * hcs
      rw [← hnum]
      ring
    have hlocY : (f₀ i).localY (p.1 / lam, p.2 / lam) =
        (u' * Real.sin δ + v' * Real.cos δ) / lam := by
      have hcs := Real.cos_sq_add_sin_sq δ
      simp only [UnitSquare.localY, hdx, hdy]
      have hnum : -(p.1 - (f i).cx) * (f₀ i).sin + (p.2 - (f i).cy) * (f₀ i).cos =
          u' * Real.sin δ + v' * Real.cos δ := by
        dsimp only [u', v', UnitSquare.localX, UnitSquare.localY]
        rw [hcos_add, hsin_add]
        linear_combination -(-(p.1 - (f i).cx) * (f₀ i).sin + (p.2 - (f i).cy) * (f₀ i).cos) * hcs
      rw [← hnum]
      ring
    have hbound_num : |u' * Real.cos δ - v' * Real.sin δ| < lam / 2 := by
      calc
        |u' * Real.cos δ - v' * Real.sin δ|
          ≤ |u' * Real.cos δ| + |v' * Real.sin δ| := abs_sub _ _
        _ = |u'| * |Real.cos δ| + |v'| * |Real.sin δ| := by rw [abs_mul, abs_mul]
        _ ≤ (1 / 2) * |Real.cos δ| + (1 / 2) * |Real.sin δ| := by gcongr
        _ = (|Real.cos δ| + |Real.sin δ|) / 2 := by ring
        _ < lam / 2 := by linarith
    have hbound_num2 : |u' * Real.sin δ + v' * Real.cos δ| < lam / 2 := by
      calc
        |u' * Real.sin δ + v' * Real.cos δ|
          ≤ |u' * Real.sin δ| + |v' * Real.cos δ| := abs_add_le _ _
        _ = |u'| * |Real.sin δ| + |v'| * |Real.cos δ| := by rw [abs_mul, abs_mul]
        _ ≤ (1 / 2) * |Real.sin δ| + (1 / 2) * |Real.cos δ| := by gcongr
        _ = (|Real.cos δ| + |Real.sin δ|) / 2 := by ring
        _ < lam / 2 := by linarith
    refine ⟨?_, ?_⟩
    · rw [hlocX, abs_div, abs_of_pos hlam_pos, div_lt_iff₀ hlam_pos]
      linarith
    · rw [hlocY, abs_div, abs_of_pos hlam_pos, div_lt_iff₀ hlam_pos]
      linarith
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i p hp
    have hop := hmem_open i p hp
    have hcl : (p.1 / lam, p.2 / lam) ∈ closedSquare (f₀ i) :=
      ⟨le_of_lt hop.1, le_of_lt hop.2⟩
    have hc := hcont₀ i hcl
    rcases hc with ⟨hx0, hxL', hy0, hyL'⟩
    have hlamL' : lam * L' = L := by
      dsimp only [lam]
      field_simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := mul_nonneg (le_of_lt hlam_pos) hx0
      rwa [mul_div_cancel₀ _ (ne_of_gt hlam_pos)] at this
    · have := mul_le_mul_of_nonneg_left hxL' (le_of_lt hlam_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hlam_pos), hlamL'] at this
    · have := mul_nonneg (le_of_lt hlam_pos) hy0
      rwa [mul_div_cancel₀ _ (ne_of_gt hlam_pos)] at this
    · have := mul_le_mul_of_nonneg_left hyL' (le_of_lt hlam_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hlam_pos), hlamL'] at this
  · intro i j hij
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    exact Set.disjoint_left.mp (hdisj₀ i j hij) (hmem_open i p hp₁) (hmem_open j p hp₂)
  · intro i
    have hnot : ¬ (Real.cos ((f₀ i).theta + δ) = 0 ∨ Real.sin ((f₀ i).theta + δ) = 0) := by
      intro hbad_i
      apply hδ_not_bad
      exact Set.mem_iUnion.mpr ⟨i, hδ_ioo, hbad_i⟩
    push Not at hnot
    exact hnot

/-! ## Quarter-turn equivalence and `D₄` symmetry of `[0, L]²` -/

/-- Rotating a unit square by `+π/2` around its own center preserves its shadow half-width. -/
lemma shadowHalfWidth_add_pi_div_two (s : UnitSquare) (v : ℝ × ℝ) :
    shadowHalfWidth ⟨s.cx, s.cy, s.theta + Real.pi / 2⟩ v = shadowHalfWidth s v := by
  simp only [shadowHalfWidth, UnitSquare.cos, UnitSquare.sin,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have h2 : |-Real.cos s.theta * v.1 + -Real.sin s.theta * v.2| =
      |Real.cos s.theta * v.1 + Real.sin s.theta * v.2| := by
    rw [← abs_neg]
    congr 1; ring
  rw [h2]; ring

/-- Rotating a unit square by any integer multiple of `π/2` around its own center preserves
its `shadowHalfWidth`, `Claims`, and `closedSquare`. -/
lemma shadowHalfWidth_add_int_mul_pi_div_two (s : UnitSquare) (k : ℤ) (v : ℝ × ℝ) :
    shadowHalfWidth ⟨s.cx, s.cy, s.theta + (k : ℝ) * (Real.pi / 2)⟩ v = shadowHalfWidth s v := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : s.theta + (((n : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 2) =
        (s.theta + ((n : ℤ) : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by push_cast; ring
    rw [hstep]
    exact (shadowHalfWidth_add_pi_div_two ⟨s.cx, s.cy, s.theta + ((n : ℤ) : ℝ) * (Real.pi / 2)⟩ v).trans ih
  | pred n ih =>
    have hstep : s.theta + (-(n : ℤ) : ℝ) * (Real.pi / 2) =
        (s.theta + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by
      push_cast; ring
    have h1 := shadowHalfWidth_add_pi_div_two
      ⟨s.cx, s.cy, s.theta + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (Real.pi / 2)⟩ v
    rw [← hstep] at h1
    exact h1.symm.trans ih

lemma closedSquare_add_pi_div_two (s : UnitSquare) :
    closedSquare ⟨s.cx, s.cy, s.theta + Real.pi / 2⟩ = closedSquare s := by
  ext p
  simp only [closedSquare, Set.mem_ofPred_eq, UnitSquare.localX, UnitSquare.localY,
    UnitSquare.cos, UnitSquare.sin, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have h1 : (p.1 - s.cx) * -Real.sin s.theta + (p.2 - s.cy) * Real.cos s.theta =
      -(p.1 - s.cx) * Real.sin s.theta + (p.2 - s.cy) * Real.cos s.theta := by ring
  have h2 : |-(p.1 - s.cx) * Real.cos s.theta + (p.2 - s.cy) * -Real.sin s.theta| =
      |(p.1 - s.cx) * Real.cos s.theta + (p.2 - s.cy) * Real.sin s.theta| := by
    rw [← abs_neg]
    congr 1; ring
  rw [h1, h2, and_comm]

lemma closedSquare_add_int_mul_pi_div_two (s : UnitSquare) (k : ℤ) :
    closedSquare ⟨s.cx, s.cy, s.theta + (k : ℝ) * (Real.pi / 2)⟩ = closedSquare s := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : s.theta + (((n : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 2) =
        (s.theta + ((n : ℤ) : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by push_cast; ring
    rw [hstep]
    exact (closedSquare_add_pi_div_two ⟨s.cx, s.cy, s.theta + ((n : ℤ) : ℝ) * (Real.pi / 2)⟩).trans ih
  | pred n ih =>
    have hstep : s.theta + (-(n : ℤ) : ℝ) * (Real.pi / 2) =
        (s.theta + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by
      push_cast; ring
    have h1 := closedSquare_add_pi_div_two
      ⟨s.cx, s.cy, s.theta + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (Real.pi / 2)⟩
    rw [← hstep] at h1
    exact h1.symm.trans ih

lemma claims_add_int_mul_pi_div_two (s : UnitSquare) (k : ℤ) (q : ℝ × ℝ → ℝ) :
    Claims ⟨s.cx, s.cy, s.theta + (k : ℝ) * (Real.pi / 2)⟩ q ↔ Claims s q := by
  simp only [Claims, shadowHalfWidth_add_int_mul_pi_div_two]

/-- The 8 elements of the dihedral group `D₄` acting on `[0, L]²`, parameterized as
`rot` quarter-turns counterclockwise after an optional horizontal reflection `refl`. -/
structure D4Elem where
  rot : Fin 4
  refl : Bool
  deriving DecidableEq, Repr

instance : Fintype D4Elem :=
  Fintype.ofEquiv (Fin 4 × Bool)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.rot, g.refl)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

lemma D4Elem.card : Fintype.card D4Elem = 8 := by decide

/-- Group multiplication on `D₄`: `(r₁, b₁) * (r₂, b₂) = (r₁ + (-1)^{b₁} r₂, b₁ ^^ b₂)`. -/
def D4Elem.mul (g₁ g₂ : D4Elem) : D4Elem :=
  ⟨if g₁.refl then ⟨(4 + g₁.rot.val - g₂.rot.val) % 4, by omega⟩
   else ⟨(g₁.rot.val + g₂.rot.val) % 4, by omega⟩,
   xor g₁.refl g₂.refl⟩

/-- Group inverse on `D₄`. -/
def D4Elem.inv (g : D4Elem) : D4Elem :=
  ⟨if g.refl then g.rot else ⟨(4 - g.rot.val) % 4, by omega⟩, g.refl⟩

lemma D4Elem.mul_inv_cancel_right (g g₀ : D4Elem) : (g.mul g₀).mul g₀.inv = g := by
  revert g g₀; decide

lemma D4Elem.inv_mul_cancel_right (g g₀ : D4Elem) : (g.mul g₀.inv).mul g₀ = g := by
  revert g g₀; decide

/-- Right multiplication by `g₀` as an explicit equivalence on `D4Elem`. -/
def D4Elem.mulRightEquiv (g₀ : D4Elem) : D4Elem ≃ D4Elem where
  toFun g := g.mul g₀
  invFun g := g.mul g₀.inv
  left_inv g := D4Elem.mul_inv_cancel_right g g₀
  right_inv g := D4Elem.inv_mul_cancel_right g g₀

/-- Action of `r : Fin 4` counterclockwise quarter-turns around `(L/2, L/2)` on a point. -/
def D4Elem.rotPoint (L : ℝ) : Fin 4 → ℝ × ℝ → ℝ × ℝ
  | ⟨0, _⟩, p => (p.1, p.2)
  | ⟨1, _⟩, p => (L - p.2, p.1)
  | ⟨2, _⟩, p => (L - p.1, L - p.2)
  | ⟨3, _⟩, p => (p.2, L - p.1)

/-- Action of `g ∈ D₄` on a point `p ∈ ℝ²` preserving `[0, L]²`. -/
def D4Elem.actPoint (g : D4Elem) (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let p₁ := if g.refl then (L - p.1, p.2) else p
  D4Elem.rotPoint L g.rot p₁

/-- Action of `g ∈ D₄` on a `UnitSquare` preserving `[0, L]²`. -/
noncomputable def D4Elem.actSquare (g : D4Elem) (L : ℝ) (s : UnitSquare) : UnitSquare :=
  let c := g.actPoint L (s.cx, s.cy)
  let θ₁ := if g.refl then -s.theta else s.theta
  ⟨c.1, c.2, θ₁ + (g.rot.val : ℝ) * (Real.pi / 2)⟩

lemma D4Elem.actPoint_mul (g₁ g₂ : D4Elem) (L : ℝ) (p : ℝ × ℝ) :
    g₁.actPoint L (g₂.actPoint L p) = (g₁.mul g₂).actPoint L p := by
  rcases g₁ with ⟨r₁, b₁⟩
  rcases g₂ with ⟨r₂, b₂⟩
  rcases p with ⟨x, y⟩
  fin_cases r₁ <;> fin_cases r₂ <;> cases b₁ <;> cases b₂ <;>
    simp [D4Elem.actPoint, D4Elem.rotPoint, D4Elem.mul]

lemma D4Elem.actPoint_inv_left (g : D4Elem) (L : ℝ) (p : ℝ × ℝ) :
    g.inv.actPoint L (g.actPoint L p) = p := by
  rcases g with ⟨r, b⟩
  rcases p with ⟨x, y⟩
  fin_cases r <;> cases b <;>
    simp [D4Elem.actPoint, D4Elem.rotPoint, D4Elem.inv]

lemma D4Elem.actPoint_injective (g : D4Elem) (L : ℝ) :
    Function.Injective (g.actPoint L) := by
  intro p₁ p₂ h
  have := congrArg (g.inv.actPoint L) h
  simpa [D4Elem.actPoint_inv_left] using this

lemma D4Elem.actPoint_mem_container (g : D4Elem) (L : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ container L) : g.actPoint L p ∈ container L := by
  rcases hp with ⟨hx0, hxL, hy0, hyL⟩
  rcases g with ⟨r, b⟩
  fin_cases r <;> cases b <;>
    simp only [D4Elem.actPoint, D4Elem.rotPoint, container, Set.mem_ofPred_eq, Bool.false_eq_true,
      ↓reduceIte] <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma D4Elem.actPoint_mem_closedSquare (g : D4Elem) (L : ℝ) (s : UnitSquare) (p : ℝ × ℝ) :
    g.actPoint L p ∈ closedSquare (g.actSquare L s) ↔ p ∈ closedSquare s := by
  let s₁ : UnitSquare :=
    if g.refl then ⟨L - s.cx, s.cy, -s.theta⟩ else s
  let p₁ : ℝ × ℝ :=
    if g.refl then (L - p.1, p.2) else p
  have hrefl : p₁ ∈ closedSquare s₁ ↔ p ∈ closedSquare s := by
    cases hb : g.refl
    · simp [s₁, p₁, hb]
    · simp only [s₁, p₁, hb, ↓reduceIte, closedSquare, Set.mem_ofPred_eq,
        UnitSquare.localX, UnitSquare.localY, UnitSquare.cos, UnitSquare.sin,
        Real.cos_neg, Real.sin_neg]
      have hx : |((L - p.1) - (L - s.cx)) * Real.cos s.theta + (p.2 - s.cy) * -Real.sin s.theta| =
          |(p.1 - s.cx) * Real.cos s.theta + (p.2 - s.cy) * Real.sin s.theta| := by
        rw [← abs_neg]; congr 1; ring
      have hy : |-((L - p.1) - (L - s.cx)) * -Real.sin s.theta + (p.2 - s.cy) * Real.cos s.theta| =
          |-(p.1 - s.cx) * Real.sin s.theta + (p.2 - s.cy) * Real.cos s.theta| := by
        congr 1; ring
      rw [hx, hy]
  have hrot : D4Elem.rotPoint L g.rot p₁ ∈ closedSquare (g.actSquare L s) ↔ p₁ ∈ closedSquare s₁ := by
    rcases g with ⟨r, b⟩
    have hs_eq : (D4Elem.mk r b).actSquare L s =
        ⟨(D4Elem.rotPoint L r (s₁.cx, s₁.cy)).1,
         (D4Elem.rotPoint L r (s₁.cx, s₁.cy)).2,
         s₁.theta + (r.val : ℝ) * (Real.pi / 2)⟩ := by
      cases b <;> rfl
    rw [hs_eq]
    fin_cases r
    · simp [D4Elem.rotPoint]
    · simp only [D4Elem.rotPoint, Nat.cast_one, one_mul,
        closedSquare, Set.mem_ofPred_eq, UnitSquare.localX, UnitSquare.localY,
        UnitSquare.cos, UnitSquare.sin, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
      have hx : (L - p₁.2 - (L - s₁.cy)) * -Real.sin s₁.theta + (p₁.1 - s₁.cx) * Real.cos s₁.theta =
          (p₁.1 - s₁.cx) * Real.cos s₁.theta + (p₁.2 - s₁.cy) * Real.sin s₁.theta := by ring
      have hy : -(L - p₁.2 - (L - s₁.cy)) * Real.cos s₁.theta + (p₁.1 - s₁.cx) * -Real.sin s₁.theta =
          -(p₁.1 - s₁.cx) * Real.sin s₁.theta + (p₁.2 - s₁.cy) * Real.cos s₁.theta := by ring
      rw [hx, hy]
    · have hpi : s₁.theta + (2 : ℝ) * (Real.pi / 2) = s₁.theta + Real.pi := by ring
      simp only [D4Elem.rotPoint, Nat.cast_ofNat, hpi,
        closedSquare, Set.mem_ofPred_eq, UnitSquare.localX, UnitSquare.localY,
        UnitSquare.cos, UnitSquare.sin, Real.cos_add_pi, Real.sin_add_pi]
      have hx : |(L - p₁.1 - (L - s₁.cx)) * -Real.cos s₁.theta +
          (L - p₁.2 - (L - s₁.cy)) * -Real.sin s₁.theta| =
          |(p₁.1 - s₁.cx) * Real.cos s₁.theta + (p₁.2 - s₁.cy) * Real.sin s₁.theta| := by
        congr 1; ring
      have hy : |-(L - p₁.1 - (L - s₁.cx)) * -Real.sin s₁.theta +
          (L - p₁.2 - (L - s₁.cy)) * -Real.cos s₁.theta| =
          |-(p₁.1 - s₁.cx) * Real.sin s₁.theta + (p₁.2 - s₁.cy) * Real.cos s₁.theta| := by
        congr 1; ring
      rw [hx, hy]
    · have h3pi : s₁.theta + (3 : ℝ) * (Real.pi / 2) = (s₁.theta + Real.pi) + Real.pi / 2 := by ring
      simp only [D4Elem.rotPoint, Nat.cast_ofNat, h3pi,
        closedSquare, Set.mem_ofPred_eq, UnitSquare.localX, UnitSquare.localY,
        UnitSquare.cos, UnitSquare.sin, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
        Real.cos_add_pi, Real.sin_add_pi]
      have hx : |(p₁.2 - s₁.cy) * (- -Real.sin s₁.theta) + (L - p₁.1 - (L - s₁.cx)) * -Real.cos s₁.theta| =
          |(p₁.1 - s₁.cx) * Real.cos s₁.theta + (p₁.2 - s₁.cy) * Real.sin s₁.theta| := by
        congr 1; ring
      have hy : |-(p₁.2 - s₁.cy) * -Real.cos s₁.theta + (L - p₁.1 - (L - s₁.cx)) * (- -Real.sin s₁.theta)| =
          |-(p₁.1 - s₁.cx) * Real.sin s₁.theta + (p₁.2 - s₁.cy) * Real.cos s₁.theta| := by
        congr 1; ring
      rw [hx, hy]
  exact hrot.trans hrefl

lemma D4Elem.closedSquare_actSquare (g : D4Elem) (L : ℝ) (s : UnitSquare) :
    closedSquare (g.actSquare L s) = g.actPoint L '' closedSquare s := by
  ext q
  constructor
  · intro hq
    refine ⟨g.inv.actPoint L q, ?_, ?_⟩
    · rw [← D4Elem.actPoint_mem_closedSquare g L s]
      have hcancel : g.actPoint L (g.inv.actPoint L q) = q := by
        have := D4Elem.actPoint_mul g g.inv L q
        rw [this]
        rcases g with ⟨r, b⟩
        fin_cases r <;> cases b <;> simp [D4Elem.mul, D4Elem.inv, D4Elem.actPoint, D4Elem.rotPoint]
      rwa [hcancel]
    · have := D4Elem.actPoint_mul g g.inv L q
      rw [this]
      rcases g with ⟨r, b⟩
      fin_cases r <;> cases b <;> simp [D4Elem.mul, D4Elem.inv, D4Elem.actPoint, D4Elem.rotPoint]
  · rintro ⟨p, hp, rfl⟩
    exact (D4Elem.actPoint_mem_closedSquare g L s p).mpr hp

/-- `D4Elem.actSquare` preserves containment in `[0, L]²`. -/
theorem D4Elem.actSquare_containedIn (g : D4Elem) (L : ℝ) {s : UnitSquare}
    (hs : ContainedIn s L) : ContainedIn (g.actSquare L s) L := by
  intro q hq
  rw [D4Elem.closedSquare_actSquare] at hq
  rcases hq with ⟨p, hp, rfl⟩
  exact g.actPoint_mem_container L (hs hp)

/-- `D4Elem.actSquare` preserves closed-disjointness. -/
theorem D4Elem.actSquare_closed_disjoint (g : D4Elem) (L : ℝ) {s₁ s₂ : UnitSquare}
    (hdisj : Disjoint (closedSquare s₁) (closedSquare s₂)) :
    Disjoint (closedSquare (g.actSquare L s₁)) (closedSquare (g.actSquare L s₂)) := by
  rw [D4Elem.closedSquare_actSquare, D4Elem.closedSquare_actSquare, Set.disjoint_left]
  rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
  have hp : p₁ = p₂ := g.actPoint_injective L heq.symm
  exact Set.disjoint_left.mp hdisj hp₁ (hp ▸ hp₂)

private lemma D4Elem.actSquare_theta_mul (g₁ g₂ : D4Elem) (L : ℝ) (s : UnitSquare) :
    ∃ k : ℤ, (g₁.actSquare L (g₂.actSquare L s)).theta =
      ((g₁.mul g₂).actSquare L s).theta + (k : ℝ) * (Real.pi / 2) := by
  rcases g₁ with ⟨r₁, b₁⟩
  rcases g₂ with ⟨r₂, b₂⟩
  cases b₁ <;> cases b₂
  · let m : ℕ := (r₁.val + r₂.val) % 4
    refine ⟨(r₁.val : ℤ) + (r₂.val : ℤ) - (m : ℤ), ?_⟩
    simp only [D4Elem.actSquare, D4Elem.mul, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    change (s.theta + (r₂.val : ℝ) * (Real.pi / 2)) + (r₁.val : ℝ) * (Real.pi / 2) =
      (s.theta + (m : ℝ) * (Real.pi / 2)) + (((r₁.val : ℤ) + (r₂.val : ℤ) - (m : ℤ) : ℤ) : ℝ) * (Real.pi / 2)
    push_cast; ring
  · let m : ℕ := (r₁.val + r₂.val) % 4
    refine ⟨(r₁.val : ℤ) + (r₂.val : ℤ) - (m : ℤ), ?_⟩
    simp only [D4Elem.actSquare, D4Elem.mul, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
    change (-s.theta + (r₂.val : ℝ) * (Real.pi / 2)) + (r₁.val : ℝ) * (Real.pi / 2) =
      (-s.theta + (m : ℝ) * (Real.pi / 2)) + (((r₁.val : ℤ) + (r₂.val : ℤ) - (m : ℤ) : ℤ) : ℝ) * (Real.pi / 2)
    push_cast; ring
  · let m : ℕ := (4 + r₁.val - r₂.val) % 4
    refine ⟨(r₁.val : ℤ) - (r₂.val : ℤ) - (m : ℤ), ?_⟩
    simp only [D4Elem.actSquare, D4Elem.mul, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    change -(s.theta + (r₂.val : ℝ) * (Real.pi / 2)) + (r₁.val : ℝ) * (Real.pi / 2) =
      (-s.theta + (m : ℝ) * (Real.pi / 2)) + (((r₁.val : ℤ) - (r₂.val : ℤ) - (m : ℤ) : ℤ) : ℝ) * (Real.pi / 2)
    push_cast; ring
  · let m : ℕ := (4 + r₁.val - r₂.val) % 4
    refine ⟨(r₁.val : ℤ) - (r₂.val : ℤ) - (m : ℤ), ?_⟩
    simp only [D4Elem.actSquare, D4Elem.mul, Bool.false_eq_true, ↓reduceIte, Bool.xor_self]
    change -(-s.theta + (r₂.val : ℝ) * (Real.pi / 2)) + (r₁.val : ℝ) * (Real.pi / 2) =
      (s.theta + (m : ℝ) * (Real.pi / 2)) + (((r₁.val : ℤ) - (r₂.val : ℤ) - (m : ℤ) : ℤ) : ℝ) * (Real.pi / 2)
    push_cast; ring

lemma D4Elem.claims_actSquare_mul (g₁ g₂ : D4Elem) (L : ℝ) (s : UnitSquare) (q : ℝ × ℝ → ℝ) :
    Claims (g₁.actSquare L (g₂.actSquare L s)) q ↔ Claims ((g₁.mul g₂).actSquare L s) q := by
  have hc : (g₁.actSquare L (g₂.actSquare L s)).cx = ((g₁.mul g₂).actSquare L s).cx ∧
            (g₁.actSquare L (g₂.actSquare L s)).cy = ((g₁.mul g₂).actSquare L s).cy := by
    have hpt := D4Elem.actPoint_mul g₁ g₂ L (s.cx, s.cy)
    exact ⟨congrArg Prod.fst hpt, congrArg Prod.snd hpt⟩
  obtain ⟨k, hk⟩ := D4Elem.actSquare_theta_mul g₁ g₂ L s
  have hsq : g₁.actSquare L (g₂.actSquare L s) =
      ⟨((g₁.mul g₂).actSquare L s).cx,
       ((g₁.mul g₂).actSquare L s).cy,
       ((g₁.mul g₂).actSquare L s).theta + (k : ℝ) * (Real.pi / 2)⟩ := by
    cases h : g₁.actSquare L (g₂.actSquare L s) with
    | mk cx cy theta =>
      simp only [h] at hc hk
      simp [hc.1, hc.2, hk]
  rw [hsq]
  exact claims_add_int_mul_pi_div_two _ k q

lemma D4Elem.claims_actSquare_add_int_mul_pi_div_two (g : D4Elem) (L : ℝ) (s : UnitSquare)
    (k : ℤ) (q : ℝ × ℝ → ℝ) :
    Claims (g.actSquare L ⟨s.cx, s.cy, s.theta + (k : ℝ) * (Real.pi / 2)⟩) q ↔
      Claims (g.actSquare L s) q := by
  let k' : ℤ := if g.refl then -k else k
  have hsq : g.actSquare L ⟨s.cx, s.cy, s.theta + (k : ℝ) * (Real.pi / 2)⟩ =
      ⟨(g.actSquare L s).cx, (g.actSquare L s).cy,
       (g.actSquare L s).theta + (k' : ℝ) * (Real.pi / 2)⟩ := by
    cases hb : g.refl <;> simp [D4Elem.actSquare, k', hb] <;> ring
  rw [hsq]
  exact claims_add_int_mul_pi_div_two _ k' q

/-- The `D₄` fundamental domain for strictly tilted unit squares in `[0, L]²`:
center in `[0, L/2]²` and angle representative in `(0, π/4]` (`0 < sin θ ≤ cos θ`). -/
def InFundDomain (L : ℝ) (s : UnitSquare) : Prop :=
  ContainedIn s L ∧
  s.cx ≤ L / 2 ∧
  s.cy ≤ L / 2 ∧
  0 < s.cos ∧
  0 < s.sin ∧
  s.sin ≤ s.cos

/-- Every strictly tilted unit square has a quarter-turn equivalent angle with
`0 < cos` and `0 < sin`. -/
lemma exists_quarter_turn_pos (s : UnitSquare) (hc : s.cos ≠ 0) (hs : s.sin ≠ 0) :
    ∃ k : ℤ,
      0 < (UnitSquare.mk s.cx s.cy (s.theta + (k : ℝ) * (Real.pi / 2))).cos ∧
      0 < (UnitSquare.mk s.cx s.cy (s.theta + (k : ℝ) * (Real.pi / 2))).sin := by
  unfold UnitSquare.cos UnitSquare.sin at *
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
    · refine ⟨2, ?_, ?_⟩
      · have hpi : s.theta + ((2 : ℤ) : ℝ) * (Real.pi / 2) = s.theta + Real.pi := by push_cast; ring
        rw [hpi, Real.cos_add_pi]; linarith
      · have hpi : s.theta + ((2 : ℤ) : ℝ) * (Real.pi / 2) = s.theta + Real.pi := by push_cast; ring
        rw [hpi, Real.sin_add_pi]; linarith
    · refine ⟨3, ?_, ?_⟩
      · have h3 : s.theta + ((3 : ℤ) : ℝ) * (Real.pi / 2) = (s.theta + Real.pi) + Real.pi / 2 := by
          push_cast; ring
        rw [h3, Real.cos_add_pi_div_two, Real.sin_add_pi]; linarith
      · have h3 : s.theta + ((3 : ℤ) : ℝ) * (Real.pi / 2) = (s.theta + Real.pi) + Real.pi / 2 := by
          push_cast; ring
        rw [h3, Real.sin_add_pi_div_two, Real.cos_add_pi]; linarith
  · rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
    · refine ⟨1, ?_, ?_⟩
      · simp only [Int.cast_one, one_mul, Real.cos_add_pi_div_two]; linarith
      · simp only [Int.cast_one, one_mul, Real.sin_add_pi_div_two]; exact hc_pos
    · exact ⟨0, by simpa using hc_pos, by simpa using hs_pos⟩

/-- Every strictly tilted unit square in `[0, L]²` has a `D₄`-image (up to quarter-turn
equivalence around its center) in `InFundDomain L`. -/
theorem exists_d4_fundDomain (L : ℝ) (s : UnitSquare)
    (hcont : ContainedIn s L) (hc : s.cos ≠ 0) (hs : s.sin ≠ 0) :
    ∃ (g : D4Elem) (k : ℤ),
      InFundDomain L ⟨(g.actSquare L s).cx, (g.actSquare L s).cy,
        (g.actSquare L s).theta + (k : ℝ) * (Real.pi / 2)⟩ := by
  let g₁ : D4Elem :=
    if s.cx ≤ L / 2 then
      if s.cy ≤ L / 2 then ⟨0, false⟩ else ⟨2, true⟩
    else
      if s.cy ≤ L / 2 then ⟨0, true⟩ else ⟨2, false⟩
  let s₁ := g₁.actSquare L s
  have hs₁_cont : ContainedIn s₁ L := g₁.actSquare_containedIn L hcont
  have hs₁_cx : s₁.cx ≤ L / 2 := by
    dsimp only [s₁, g₁]
    split_ifs with hx hy hy <;>
      simp [D4Elem.actSquare, D4Elem.actPoint, D4Elem.rotPoint] <;> linarith
  have hs₁_cy : s₁.cy ≤ L / 2 := by
    dsimp only [s₁, g₁]
    split_ifs with hx hy hy <;>
      simp [D4Elem.actSquare, D4Elem.actPoint, D4Elem.rotPoint] <;> linarith
  have hs₁_tilt : s₁.cos ≠ 0 ∧ s₁.sin ≠ 0 := by
    dsimp only [s₁, g₁]
    split_ifs with hx hy hy
    · simp only [D4Elem.actSquare, UnitSquare.cos, UnitSquare.sin, Fin.val_zero, Nat.cast_zero,
        zero_mul, add_zero, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hc, hs⟩
    · have hpi : -s.theta + (2 : ℝ) * (Real.pi / 2) = -s.theta + Real.pi := by ring
      simp only [D4Elem.actSquare, UnitSquare.cos, UnitSquare.sin, Fin.val_two, Nat.cast_ofNat,
        ↓reduceIte, hpi, Real.cos_add_pi, Real.sin_add_pi, Real.cos_neg, Real.sin_neg]
      exact ⟨neg_ne_zero.mpr hc, neg_ne_zero.mpr (neg_ne_zero.mpr hs)⟩
    · simp only [D4Elem.actSquare, UnitSquare.cos, UnitSquare.sin, Fin.val_zero, Nat.cast_zero,
        zero_mul, add_zero, ↓reduceIte, Real.cos_neg, Real.sin_neg]
      exact ⟨hc, neg_ne_zero.mpr hs⟩
    · have hpi : s.theta + (2 : ℝ) * (Real.pi / 2) = s.theta + Real.pi := by ring
      simp only [D4Elem.actSquare, UnitSquare.cos, UnitSquare.sin, Fin.val_two, Nat.cast_ofNat,
        Bool.false_eq_true, ↓reduceIte, hpi, Real.cos_add_pi, Real.sin_add_pi]
      exact ⟨neg_ne_zero.mpr hc, neg_ne_zero.mpr hs⟩
  obtain ⟨k₁, hk₁c, hk₁s⟩ := exists_quarter_turn_pos s₁ hs₁_tilt.1 hs₁_tilt.2
  let s₂ : UnitSquare := ⟨s₁.cx, s₁.cy, s₁.theta + (k₁ : ℝ) * (Real.pi / 2)⟩
  have hs₂_cont : ContainedIn s₂ L := by
    unfold ContainedIn
    rw [closedSquare_add_int_mul_pi_div_two]
    exact hs₁_cont
  by_cases hle : s₂.sin ≤ s₂.cos
  · exact ⟨g₁, k₁, hs₂_cont, hs₁_cx, hs₁_cy, hk₁c, hk₁s, hle⟩
  · push Not at hle
    let gSwap : D4Elem := ⟨3, true⟩
    let g : D4Elem := gSwap.mul g₁
    have hpt : g.actPoint L (s.cx, s.cy) = (s₁.cy, s₁.cx) := by
      rw [← D4Elem.actPoint_mul]
      simp [gSwap, D4Elem.actPoint, D4Elem.rotPoint, s₁, D4Elem.actSquare]
    obtain ⟨k₀, hk₀⟩ := D4Elem.actSquare_theta_mul gSwap g₁ L s
    let k : ℤ := k₀ - k₁ - 2
    let s₃ : UnitSquare :=
      ⟨(g.actSquare L s).cx, (g.actSquare L s).cy,
       (g.actSquare L s).theta + (k : ℝ) * (Real.pi / 2)⟩
    have hs₃_θ : s₃.theta = Real.pi / 2 - s₂.theta := by
      have hsw : (gSwap.actSquare L s₁).theta = -s₁.theta + (3 : ℝ) * (Real.pi / 2) := by
        simp [gSwap, D4Elem.actSquare]
      dsimp only [s₃, s₂, k]
      push_cast
      linarith
    have hs₃_cont : ContainedIn s₃ L := by
      unfold ContainedIn
      rw [closedSquare_add_int_mul_pi_div_two]
      exact g.actSquare_containedIn L hcont
    have hs₃_cx : s₃.cx ≤ L / 2 := by
      change (g.actPoint L (s.cx, s.cy)).1 ≤ L / 2
      rw [hpt]; exact hs₁_cy
    have hs₃_cy : s₃.cy ≤ L / 2 := by
      change (g.actPoint L (s.cx, s.cy)).2 ≤ L / 2
      rw [hpt]; exact hs₁_cx
    have hs₃_cos : s₃.cos = s₂.sin := by
      simp only [UnitSquare.cos, UnitSquare.sin, hs₃_θ, Real.cos_pi_div_two_sub]
    have hs₃_sin : s₃.sin = s₂.cos := by
      simp only [UnitSquare.cos, UnitSquare.sin, hs₃_θ, Real.sin_pi_div_two_sub]
    exact ⟨g, k, hs₃_cont, hs₃_cx, hs₃_cy, by rw [hs₃_cos]; exact hk₁s,
      by rw [hs₃_sin]; exact hk₁c, by rw [hs₃_cos, hs₃_sin]; exact le_of_lt hle⟩

/-! ## Selector pieces, claimed measure, and master counting theorem -/

/-- A weighted horizontal selector piece over `X ∈ [a, b]` with vertical slope `h`,
nonnegative weight `w`, and 1-homogeneous perturbation functional `f`. -/
structure SelectorPiece where
  h : ℝ
  a : ℝ
  b : ℝ
  w : ℝ
  f : ℝ × ℝ → ℝ
  hab : a ≤ b
  hw : 0 ≤ w
  hf : IsHomogeneous f

/-- The horizontally shifted directional selector `q(X, h, f)(v) = X·v₁ + h·v₂ + f(v)`. -/
def shiftedSelector (X h : ℝ) (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ) : ℝ :=
  X * v.1 + h * v.2 + f v

lemma shiftedSelector_isHomogeneous (X h : ℝ) {f : ℝ × ℝ → ℝ} (hf : IsHomogeneous f) :
    IsHomogeneous (shiftedSelector X h f) := by
  intro c v
  simp only [shiftedSelector, hf c v]
  ring

/-- The set of shifts `X ∈ [p.a, p.b]` at which `sq` claims `shiftedSelector X p.h p.f`. -/
def claimSet (p : SelectorPiece) (sq : UnitSquare) : Set ℝ :=
  {X ∈ Set.Icc p.a p.b | Claims sq (shiftedSelector X p.h p.f)}

/-- For any selector piece and any unit square, `claimSet p sq` is closed in `ℝ`. -/
lemma claimSet_isClosed (p : SelectorPiece) (sq : UnitSquare) :
    IsClosed (claimSet p sq) := by
  have heq : claimSet p sq =
      Set.Icc p.a p.b ∩
        ⋂ v : ℝ × ℝ,
          {X : ℝ | |shiftedSelector X p.h p.f v - (sq.cx * v.1 + sq.cy * v.2)| ≤
            shadowHalfWidth sq v} := by
    ext X
    simp [claimSet, Claims]
  rw [heq]
  refine isClosed_Icc.inter (isClosed_iInter fun v => ?_)
  have hcont : Continuous (fun X : ℝ =>
      |shiftedSelector X p.h p.f v - (sq.cx * v.1 + sq.cy * v.2)|) := by
    unfold shiftedSelector
    fun_prop
  exact isClosed_le hcont continuous_const

lemma claimSet_measurableSet (p : SelectorPiece) (sq : UnitSquare) :
    MeasurableSet (claimSet p sq) :=
  (claimSet_isClosed p sq).measurableSet

lemma claimSet_subset_Icc (p : SelectorPiece) (sq : UnitSquare) :
    claimSet p sq ⊆ Set.Icc p.a p.b :=
  fun _ h => h.1

lemma volume_claimSet_ne_top (p : SelectorPiece) (sq : UnitSquare) :
    volume (claimSet p sq) ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt (measure_mono (claimSet_subset_Icc p sq)) ?_)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- The Lebesgue measure of `claimSet p sq` as a real number. -/
noncomputable def pieceClaimMeasure (p : SelectorPiece) (sq : UnitSquare) : ℝ :=
  (volume (claimSet p sq)).toReal

lemma pieceClaimMeasure_nonneg (p : SelectorPiece) (sq : UnitSquare) :
    0 ≤ pieceClaimMeasure p sq :=
  ENNReal.toReal_nonneg

/-- Direct interval lower bound on `pieceClaimMeasure`: if `[u, v] ⊆ [p.a, p.b]` is
claimed pointwise by `sq`, then `v - u ≤ pieceClaimMeasure p sq`. -/
theorem pieceClaimLowerBound (p : SelectorPiece) (sq : UnitSquare) (u v : ℝ)
    (huv : u ≤ v) (ha : p.a ≤ u) (hb : v ≤ p.b)
    (hclaim : ∀ X ∈ Set.Icc u v, Claims sq (shiftedSelector X p.h p.f)) :
    v - u ≤ pieceClaimMeasure p sq := by
  have hsub : Set.Icc u v ⊆ claimSet p sq := by
    intro X hX
    exact ⟨⟨le_trans ha hX.1, le_trans hX.2 hb⟩, hclaim X hX⟩
  have hmono : volume (Set.Icc u v) ≤ volume (claimSet p sq) := measure_mono hsub
  rw [Real.volume_Icc] at hmono
  have htoReal := ENNReal.toReal_mono (volume_claimSet_ne_top p sq) hmono
  rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr huv)] at htoReal

/-- Endpoint version of `pieceClaimLowerBound`: because `Claims` is convex in `X`,
claiming the endpoints `u` and `v` suffices to claim the entire interval `[u, v]`. -/
theorem pieceClaimLowerBound_of_endpoints (p : SelectorPiece) (sq : UnitSquare) (u v : ℝ)
    (huv : u ≤ v) (ha : p.a ≤ u) (hb : v ≤ p.b)
    (hu : Claims sq (shiftedSelector u p.h p.f))
    (hv : Claims sq (shiftedSelector v p.h p.f)) :
    v - u ≤ pieceClaimMeasure p sq := by
  refine pieceClaimLowerBound p sq u v huv ha hb ?_
  intro X hX dir
  rcases eq_or_lt_of_le huv with rfl | hlt
  · have hXu : X = u := le_antisymm hX.2 hX.1
    rw [hXu]
    exact hu dir
  · set t : ℝ := (X - u) / (v - u)
    have hvu_pos : 0 < v - u := sub_pos.mpr hlt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hX.1) (le_of_lt hvu_pos)
    have ht1 : t ≤ 1 := (div_le_one hvu_pos).mpr (by linarith [hX.2])
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hX_eq : X = (1 - t) * u + t * v := by
      dsimp only [t]
      field_simp
      ring
    have haff : shiftedSelector X p.h p.f dir - (sq.cx * dir.1 + sq.cy * dir.2) =
        (1 - t) * (shiftedSelector u p.h p.f dir - (sq.cx * dir.1 + sq.cy * dir.2)) +
        t * (shiftedSelector v p.h p.f dir - (sq.cx * dir.1 + sq.cy * dir.2)) := by
      simp only [shiftedSelector, hX_eq]
      ring
    rw [haff]
    calc
      |(1 - t) * (shiftedSelector u p.h p.f dir - (sq.cx * dir.1 + sq.cy * dir.2)) +
          t * (shiftedSelector v p.h p.f dir - (sq.cx * dir.1 + sq.cy * dir.2))|
        ≤ |(1 - t) * (shiftedSelector u p.h p.f dir - (sq.cx * dir.1 + sq.cy * dir.2))| +
          |t * (shiftedSelector v p.h p.f dir - (sq.cx * dir.1 + sq.cy * dir.2))| :=
            abs_add_le _ _
      _ = (1 - t) * |shiftedSelector u p.h p.f dir - (sq.cx * dir.1 + sq.cy * dir.2)| +
          t * |shiftedSelector v p.h p.f dir - (sq.cx * dir.1 + sq.cy * dir.2)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0]
      _ ≤ (1 - t) * shadowHalfWidth sq dir + t * shadowHalfWidth sq dir := by
            gcongr
            · exact hu dir
            · exact hv dir
      _ = shadowHalfWidth sq dir := by ring

/-- `D₄`-symmetrized total claimed weight of a unit square `sq` across all selector pieces. -/
noncomputable def claimedWeight (L : ℝ) (pieces : List SelectorPiece) (sq : UnitSquare) : ℝ :=
  ∑ g : D4Elem, (pieces.map (fun p => p.w * pieceClaimMeasure p (g.actSquare L sq))).sum

/-- Total `D₄`-symmetrized mass of a list of selector pieces. -/
noncomputable def totalMass (pieces : List SelectorPiece) : ℝ :=
  8 * (pieces.map (fun p => p.w * (p.b - p.a))).sum

private lemma pieceClaimMeasure_congr {p : SelectorPiece} {s₁ s₂ : UnitSquare}
    (h : ∀ q, Claims s₁ q ↔ Claims s₂ q) :
    pieceClaimMeasure p s₁ = pieceClaimMeasure p s₂ := by
  unfold pieceClaimMeasure claimSet
  have heq : {X ∈ Set.Icc p.a p.b | Claims s₁ (shiftedSelector X p.h p.f)} =
      {X ∈ Set.Icc p.a p.b | Claims s₂ (shiftedSelector X p.h p.f)} := by
    ext X
    simp only [Set.mem_ofPred_eq, h]
  rw [heq]

lemma claimedWeight_actSquare (L : ℝ) (pieces : List SelectorPiece) (g₀ : D4Elem)
    (sq : UnitSquare) :
    claimedWeight L pieces (g₀.actSquare L sq) = claimedWeight L pieces sq := by
  unfold claimedWeight
  refine Fintype.sum_equiv (D4Elem.mulRightEquiv g₀) _ _ ?_
  intro g
  have hmap : pieces.map (fun p => p.w * pieceClaimMeasure p (g.actSquare L (g₀.actSquare L sq))) =
      pieces.map (fun p => p.w * pieceClaimMeasure p ((g.mul g₀).actSquare L sq)) := by
    refine List.map_congr_left fun p _ => ?_
    rw [pieceClaimMeasure_congr (D4Elem.claims_actSquare_mul g g₀ L sq)]
  exact congrArg List.sum hmap

lemma claimedWeight_add_int_mul_pi_div_two (L : ℝ) (pieces : List SelectorPiece)
    (sq : UnitSquare) (k : ℤ) :
    claimedWeight L pieces ⟨sq.cx, sq.cy, sq.theta + (k : ℝ) * (Real.pi / 2)⟩ =
      claimedWeight L pieces sq := by
  unfold claimedWeight
  refine Finset.sum_congr rfl fun g _ => ?_
  have hmap : pieces.map (fun p => p.w * pieceClaimMeasure p (g.actSquare L
        ⟨sq.cx, sq.cy, sq.theta + (k : ℝ) * (Real.pi / 2)⟩)) =
      pieces.map (fun p => p.w * pieceClaimMeasure p (g.actSquare L sq)) := by
    refine List.map_congr_left fun p _ => ?_
    rw [pieceClaimMeasure_congr (D4Elem.claims_actSquare_add_int_mul_pi_div_two g L sq k)]
  exact congrArg List.sum hmap

/-- For a single selector piece `p` and pairwise closed-disjoint unit squares `f : Fin n → UnitSquare`,
the sum of claimed measures is at most `p.b - p.a`. -/
lemma sum_pieceClaimMeasure_le {n : ℕ} (p : SelectorPiece) (f : Fin n → UnitSquare)
    (hdisj : ∀ i j, i ≠ j → Disjoint (closedSquare (f i)) (closedSquare (f j))) :
    ∑ i : Fin n, pieceClaimMeasure p (f i) ≤ p.b - p.a := by
  have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun i => claimSet p (f i)) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro X hXi hXj
    exact claims_disjoint_of_closed_disjoint (hdisj i j hij)
      (shiftedSelector_isHomogeneous X p.h p.hf) ⟨hXi.2, hXj.2⟩
  have hunion : volume (⋃ i ∈ (Finset.univ : Finset (Fin n)), claimSet p (f i)) =
      ∑ i ∈ (Finset.univ : Finset (Fin n)), volume (claimSet p (f i)) :=
    measure_biUnion_finset hpair (fun i _ => claimSet_measurableSet p (f i))
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin n)), claimSet p (f i)) ⊆ Set.Icc p.a p.b :=
    Set.iUnion₂_subset (fun i _ => claimSet_subset_Icc p (f i))
  have hle : (∑ i : Fin n, volume (claimSet p (f i))) ≤ ENNReal.ofReal (p.b - p.a) := by
    rw [← hunion, ← Real.volume_Icc]
    exact measure_mono hsub
  have hsum_toReal :
      (∑ i : Fin n, volume (claimSet p (f i))).toReal =
      ∑ i : Fin n, (volume (claimSet p (f i))).toReal :=
    ENNReal.toReal_sum (fun i _ => volume_claimSet_ne_top p (f i))
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [hsum_toReal, ENNReal.toReal_ofReal (sub_nonneg.mpr p.hab)] at htoReal
  exact htoReal

private lemma sum_list_map_sum {ι α : Type*} [Fintype ι] (l : List α) (F : ι → α → ℝ) :
    ∑ i : ι, (l.map (fun a => F i a)).sum = (l.map (fun a => ∑ i : ι, F i a)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private lemma list_sum_le_list_sum {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : f a ≤ g a := h a (List.mem_cons_self ..)
    have hrest : (rest.map f).sum ≤ (rest.map g).sum :=
      ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    linarith

/-- **Master Counting Theorem (`selectorMeasure_no_packing_lt`)**:
If a finite list of weighted selector pieces has total `D₄`-symmetrized mass strictly less
than `n * θ` (`θ > 0`), and every strictly tilted unit square in the `D₄` fundamental domain
of `[0, L]²` claims at least `θ`, then no valid packing of `n` unit squares fits in `[0, L']²`
for any `0 < L' < L`. -/
theorem selectorMeasure_no_packing_lt (n : ℕ) (L θ : ℝ) (pieces : List SelectorPiece)
    (_hθ : 0 < θ)
    (hmass : totalMass pieces < (n : ℝ) * θ)
    (hbound : ∀ s : UnitSquare, InFundDomain L s → θ ≤ claimedWeight L pieces s) :
    ∀ L' : ℝ, 0 < L' → L' < L → NoPacking n L' := by
  intro L' hL'_pos hL'_lt hpack
  obtain ⟨f, hcont, hdisj, htilt⟩ :=
    exists_strictly_tilted_closed_disjoint hpack hL'_pos hL'_lt
  have hsq_ge : ∀ i : Fin n, θ ≤ claimedWeight L pieces (f i) := by
    intro i
    obtain ⟨g, k, hfd⟩ := exists_d4_fundDomain L (f i) (hcont i) (htilt i).1 (htilt i).2
    have h := hbound _ hfd
    rwa [claimedWeight_add_int_mul_pi_div_two, claimedWeight_actSquare] at h
  have hlower : (n : ℝ) * θ ≤ ∑ i : Fin n, claimedWeight L pieces (f i) := by
    calc
      (n : ℝ) * θ = ∑ _i : Fin n, θ := by simp
      _ ≤ ∑ i : Fin n, claimedWeight L pieces (f i) :=
        Finset.sum_le_sum (fun i _ => hsq_ge i)
  have hupper : ∑ i : Fin n, claimedWeight L pieces (f i) ≤ totalMass pieces := by
    unfold claimedWeight totalMass
    rw [Finset.sum_comm]
    have hper_g : ∀ g : D4Elem,
        ∑ i : Fin n, (pieces.map (fun p => p.w * pieceClaimMeasure p (g.actSquare L (f i)))).sum ≤
        (pieces.map (fun p => p.w * (p.b - p.a))).sum := by
      intro g
      rw [sum_list_map_sum]
      refine list_sum_le_list_sum pieces _ _ ?_
      intro p _
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ p.hw
      exact sum_pieceClaimMeasure_le p (fun i => g.actSquare L (f i))
        (fun i j hij => g.actSquare_closed_disjoint L (hdisj i j hij))
    calc
      ∑ g : D4Elem, ∑ i : Fin n,
          (pieces.map (fun p => p.w * pieceClaimMeasure p (g.actSquare L (f i)))).sum
        ≤ ∑ _g : D4Elem, (pieces.map (fun p => p.w * (p.b - p.a))).sum :=
          Finset.sum_le_sum (fun g _ => hper_g g)
      _ = (Fintype.card D4Elem : ℝ) * (pieces.map (fun p => p.w * (p.b - p.a))).sum := by
          simp
      _ = 8 * (pieces.map (fun p => p.w * (p.b - p.a))).sum := by
          rw [D4Elem.card]; norm_num
  linarith

end Squares.Lower
