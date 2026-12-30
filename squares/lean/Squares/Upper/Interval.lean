import Mathlib.Topology.Order.IntermediateValue
import Squares.Geometry
import Squares.Upper.Sweep

/-!
# Integer Interval Packing Checker with IVT Unit-Circle Lifting

Verifies arbitrary-angle unit square packings using pure integer arithmetic (`Int`):

* Each square is represented by an integer center `(x, y)` (representing `(x / D, y / D)`)
  and an integer bounding box `[cLo, cHi] × [sLo, sHi]` (scaled by `D`) in the first quadrant
  straddling the unit circle `c² + s² = 1`.
* Soundness uses the Intermediate Value Theorem along the diagonal of `[cLo, cHi] × [sLo, sHi]`
  to guarantee existence of an exact unit vector `(cos θ, sin θ)` inside the box.
* Pairwise interior-disjointness is checked with a sorted-X sweep-line (`Squares.Upper.Sweep`)
  combining fast AABB checks and conservative Separating Axis Theorem checks along all 4 square
  edge normals.
-/

namespace Squares.Upper

/-- A unit square represented by integer coordinates over a common denominator `D > 0`.
Center is `(x / D, y / D)`, and `(cos θ, sin θ)` lies in `[cLo/D, cHi/D] × [sLo/D, sHi/D]`. -/
structure IntervalSquare where
  x : Int
  y : Int
  cLo : Int
  cHi : Int
  sLo : Int
  sHi : Int
  deriving DecidableEq, Repr

/-- Twice the conservative left x-bound (scaled by `D`): `2x - (cHi + sHi)`. -/
def IntervalSquare.xLo2 (sq : IntervalSquare) : Int :=
  2 * sq.x - (sq.cHi + sq.sHi)

/-- Twice the conservative right x-bound (scaled by `D`): `2x + (cHi + sHi)`. -/
def IntervalSquare.xHi2 (sq : IntervalSquare) : Int :=
  2 * sq.x + (sq.cHi + sq.sHi)

/-- Lower bound on `k * v` when `lo ≤ v ≤ hi`. -/
def mulLo (k lo hi : Int) : Int :=
  if 0 ≤ k then k * lo else k * hi

/-- Upper bound on `k * v` when `lo ≤ v ≤ hi`. -/
def mulHi (k lo hi : Int) : Int :=
  if 0 ≤ k then k * hi else k * lo

/-- Check that `sq` has a valid first-quadrant unit-circle box and fits in `[0, Lnum / Lden]²`. -/
def checkIntervalSquare (D Lnum Lden : Int) (sq : IntervalSquare) : Bool :=
  decide (0 ≤ sq.cLo) &&
  decide (sq.cLo ≤ sq.cHi) &&
  decide (0 ≤ sq.sLo) &&
  decide (sq.sLo ≤ sq.sHi) &&
  decide (sq.cLo * sq.cLo + sq.sLo * sq.sLo ≤ D * D) &&
  decide (D * D ≤ sq.cHi * sq.cHi + sq.sHi * sq.sHi) &&
  decide (sq.cHi + sq.sHi ≤ 2 * sq.x) &&
  decide (sq.cHi + sq.sHi ≤ 2 * sq.y) &&
  decide ((2 * sq.x + sq.cHi + sq.sHi) * Lden ≤ 2 * D * Lnum) &&
  decide ((2 * sq.y + sq.cHi + sq.sHi) * Lden ≤ 2 * D * Lnum)

/-- Sort key on conservative left x-bound. -/
def intervalLe (a b : IntervalSquare) : Bool :=
  decide (a.xLo2 ≤ b.xLo2)

/-- Sweep-line early-stop predicate: `a`'s conservative right x-bound is at most `b`'s left x-bound. -/
def intervalStop (a b : IntervalSquare) : Bool :=
  decide (a.xHi2 ≤ b.xLo2)

/-- Fast axis-aligned bounding-box separation along X or Y. -/
def intervalSepAABB (a b : IntervalSquare) : Bool :=
  let sumH := (a.cHi + a.sHi) + (b.cHi + b.sHi)
  let dx2 := 2 * (b.x - a.x)
  let dy2 := 2 * (b.y - a.y)
  decide (sumH ≤ dx2) || decide (sumH ≤ -dx2) ||
  decide (sumH ≤ dy2) || decide (sumH ≤ -dy2)

/-- Conservative SAT separation along the two edge-normal axes of `a`: `(c_a, s_a)` and `(-s_a, c_a)`. -/
def intervalSepAxesOf (D : Int) (a b : IntervalSquare) : Bool :=
  let dx := b.x - a.x
  let dy := b.y - a.y
  let rhs := D * D + a.cHi * b.cHi + a.sHi * b.sHi +
    max (a.sHi * b.cHi - a.cLo * b.sLo) (a.cHi * b.sHi - a.sLo * b.cLo)
  let p1Lo := mulLo dx a.cLo a.cHi + mulLo dy a.sLo a.sHi
  let p1Hi := mulHi dx a.cLo a.cHi + mulHi dy a.sLo a.sHi
  let p2Lo := mulLo (-dx) a.sLo a.sHi + mulLo dy a.cLo a.cHi
  let p2Hi := mulHi (-dx) a.sLo a.sHi + mulHi dy a.cLo a.cHi
  decide (rhs ≤ 2 * p1Lo) || decide (rhs ≤ -2 * p1Hi) ||
  decide (rhs ≤ 2 * p2Lo) || decide (rhs ≤ -2 * p2Hi)

/-- Pairwise separation check between two `IntervalSquare`s. -/
def intervalPairCheck (D : Int) (a b : IntervalSquare) : Bool :=
  intervalSepAABB a b || intervalSepAxesOf D a b || intervalSepAxesOf D b a

/-- Full decidable packing verifier for a list of `IntervalSquare`s in `[0, Lnum / Lden]²`. -/
def checkIntervalPacking (D Lnum Lden : Int) (squares : List IntervalSquare) : Bool :=
  decide (0 < D) &&
  decide (0 < Lden) &&
  squares.all (checkIntervalSquare D Lnum Lden) &&
  isSortedBy intervalLe squares &&
  sweepPairs intervalStop (intervalPairCheck D) squares

/-- Semantics: a real `UnitSquare` realizes an `IntervalSquare` at denominator `D`. -/
def IntervalRealizes (D : Int) (sq : IntervalSquare) (u : UnitSquare) : Prop :=
  u.cx = (sq.x : ℝ) / (D : ℝ) ∧
  u.cy = (sq.y : ℝ) / (D : ℝ) ∧
  0 ≤ sq.cLo ∧
  0 ≤ sq.sLo ∧
  (sq.cLo : ℝ) / (D : ℝ) ≤ u.cos ∧
  u.cos ≤ (sq.cHi : ℝ) / (D : ℝ) ∧
  (sq.sLo : ℝ) / (D : ℝ) ≤ u.sin ∧
  u.sin ≤ (sq.sHi : ℝ) / (D : ℝ)

private lemma mulLo_le_mul (k lo hi : Int) {D v : ℝ} (hD : 0 < D)
    (hlo : (lo : ℝ) / D ≤ v) (hhi : v ≤ (hi : ℝ) / D) :
    ((mulLo k lo hi : Int) : ℝ) / D ^ 2 ≤ ((k : ℝ) / D) * v := by
  unfold mulLo
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : (k : ℝ) * ((lo : ℝ) / D) ≤ (k : ℝ) * v := mul_le_mul_of_nonneg_left hlo hkR
    have h2 : ((k : ℝ) * ((lo : ℝ) / D)) / D ≤ ((k : ℝ) * v) / D :=
      div_le_div_of_nonneg_right h1 (le_of_lt hD)
    push_cast
    calc
      ((k : ℝ) * (lo : ℝ)) / D ^ 2 = ((k : ℝ) * ((lo : ℝ) / D)) / D := by ring
      _ ≤ ((k : ℝ) * v) / D := h2
      _ = ((k : ℝ) / D) * v := by ring
  · have hkR : (k : ℝ) ≤ 0 := by
      have : k < 0 := Int.not_le.mp hk
      exact_mod_cast le_of_lt this
    have h1 : (k : ℝ) * ((hi : ℝ) / D) ≤ (k : ℝ) * v := mul_le_mul_of_nonpos_left hhi hkR
    have h2 : ((k : ℝ) * ((hi : ℝ) / D)) / D ≤ ((k : ℝ) * v) / D :=
      div_le_div_of_nonneg_right h1 (le_of_lt hD)
    push_cast
    calc
      ((k : ℝ) * (hi : ℝ)) / D ^ 2 = ((k : ℝ) * ((hi : ℝ) / D)) / D := by ring
      _ ≤ ((k : ℝ) * v) / D := h2
      _ = ((k : ℝ) / D) * v := by ring

private lemma mul_le_mulHi (k lo hi : Int) {D v : ℝ} (hD : 0 < D)
    (hlo : (lo : ℝ) / D ≤ v) (hhi : v ≤ (hi : ℝ) / D) :
    ((k : ℝ) / D) * v ≤ ((mulHi k lo hi : Int) : ℝ) / D ^ 2 := by
  unfold mulHi
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : (k : ℝ) * v ≤ (k : ℝ) * ((hi : ℝ) / D) := mul_le_mul_of_nonneg_left hhi hkR
    have h2 : ((k : ℝ) * v) / D ≤ ((k : ℝ) * ((hi : ℝ) / D)) / D :=
      div_le_div_of_nonneg_right h1 (le_of_lt hD)
    push_cast
    calc
      ((k : ℝ) / D) * v = ((k : ℝ) * v) / D := by ring
      _ ≤ ((k : ℝ) * ((hi : ℝ) / D)) / D := h2
      _ = ((k : ℝ) * (hi : ℝ)) / D ^ 2 := by ring
  · have hkR : (k : ℝ) ≤ 0 := by
      have : k < 0 := Int.not_le.mp hk
      exact_mod_cast le_of_lt this
    have h1 : (k : ℝ) * v ≤ (k : ℝ) * ((lo : ℝ) / D) := mul_le_mul_of_nonpos_left hlo hkR
    have h2 : ((k : ℝ) * v) / D ≤ ((k : ℝ) * ((lo : ℝ) / D)) / D :=
      div_le_div_of_nonneg_right h1 (le_of_lt hD)
    push_cast
    calc
      ((k : ℝ) / D) * v = ((k : ℝ) * v) / D := by ring
      _ ≤ ((k : ℝ) * ((lo : ℝ) / D)) / D := h2
      _ = ((k : ℝ) * (lo : ℝ)) / D ^ 2 := by ring

/-- IVT unit-circle lifting + containment from `checkIntervalSquare`. -/
private lemma lift_intervalSquare {D Lnum Lden : Int} {sq : IntervalSquare}
    (hD : 0 < D) (hLden : 0 < Lden)
    (hcheck : checkIntervalSquare D Lnum Lden sq = true) :
    ∃ u : UnitSquare, IntervalRealizes D sq u ∧ ContainedIn u ((Lnum : ℝ) / (Lden : ℝ)) := by
  simp only [checkIntervalSquare, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc0, hcLe⟩, hs0⟩, hsLe⟩, hIn⟩, hOut⟩, hxLo⟩, hyLo⟩, hxHi⟩, hyHi⟩
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hLdenR : (0 : ℝ) < (Lden : ℝ) := by exact_mod_cast hLden
  -- Define continuous norm-squared along the diagonal of [cLo, cHi] × [sLo, sHi]
  let f : ℝ → ℝ := fun t =>
    ((1 - t) * (sq.cLo : ℝ) + t * (sq.cHi : ℝ)) ^ 2 +
    ((1 - t) * (sq.sLo : ℝ) + t * (sq.sHi : ℝ)) ^ 2
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    apply Continuous.continuousOn
    fun_prop
  have hf0 : f 0 ≤ ((D : ℝ) ^ 2) := by
    dsimp only [f]
    have hInR : (sq.cLo : ℝ) * (sq.cLo : ℝ) + (sq.sLo : ℝ) * (sq.sLo : ℝ) ≤ (D : ℝ) * (D : ℝ) := by
      exact_mod_cast hIn
    nlinarith
  have hf1 : ((D : ℝ) ^ 2) ≤ f 1 := by
    dsimp only [f]
    have hOutR : (D : ℝ) * (D : ℝ) ≤ (sq.cHi : ℝ) * (sq.cHi : ℝ) + (sq.sHi : ℝ) * (sq.sHi : ℝ) := by
      exact_mod_cast hOut
    nlinarith
  have hmem : (D : ℝ) ^ 2 ∈ Set.Icc (f 0) (f 1) := ⟨hf0, hf1⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf_cont hmem
  set c : ℝ := ((1 - t) * (sq.cLo : ℝ) + t * (sq.cHi : ℝ)) / (D : ℝ)
  set s : ℝ := ((1 - t) * (sq.sLo : ℝ) + t * (sq.sHi : ℝ)) / (D : ℝ)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDR
    dsimp only [c, s]
    dsimp only [f] at hft
    field_simp [hDne]
    exact hft
  obtain ⟨u, hux, huy, huc, hus⟩ :=
    unitSquare_of_unit_vec ((sq.x : ℝ) / (D : ℝ)) ((sq.y : ℝ) / (D : ℝ)) c s hcs
  have hcLeR : (sq.cLo : ℝ) ≤ (sq.cHi : ℝ) := by exact_mod_cast hcLe
  have hsLeR : (sq.sLo : ℝ) ≤ (sq.sHi : ℝ) := by exact_mod_cast hsLe
  have hc_lo : (sq.cLo : ℝ) / (D : ℝ) ≤ u.cos := by
    rw [huc]; dsimp only [c]
    apply div_le_div_of_nonneg_right _ (le_of_lt hDR)
    nlinarith [ht.1, ht.2]
  have hc_hi : u.cos ≤ (sq.cHi : ℝ) / (D : ℝ) := by
    rw [huc]; dsimp only [c]
    apply div_le_div_of_nonneg_right _ (le_of_lt hDR)
    nlinarith [ht.1, ht.2]
  have hs_lo : (sq.sLo : ℝ) / (D : ℝ) ≤ u.sin := by
    rw [hus]; dsimp only [s]
    apply div_le_div_of_nonneg_right _ (le_of_lt hDR)
    nlinarith [ht.1, ht.2]
  have hs_hi : u.sin ≤ (sq.sHi : ℝ) / (D : ℝ) := by
    rw [hus]; dsimp only [s]
    apply div_le_div_of_nonneg_right _ (le_of_lt hDR)
    nlinarith [ht.1, ht.2]
  have hreal : IntervalRealizes D sq u :=
    ⟨hux, huy, hc0, hs0, hc_lo, hc_hi, hs_lo, hs_hi⟩
  have huc_nonneg : 0 ≤ u.cos := by
    have : (0 : ℝ) ≤ (sq.cLo : ℝ) := by exact_mod_cast hc0
    exact le_trans (div_nonneg this (le_of_lt hDR)) hc_lo
  have hus_nonneg : 0 ≤ u.sin := by
    have : (0 : ℝ) ≤ (sq.sLo : ℝ) := by exact_mod_cast hs0
    exact le_trans (div_nonneg this (le_of_lt hDR)) hs_lo
  have hhalf : (|u.cos| + |u.sin|) / 2 ≤ ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (2 * (D : ℝ)) := by
    rw [abs_of_nonneg huc_nonneg, abs_of_nonneg hus_nonneg]
    have hsum : u.cos + u.sin ≤ ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (D : ℝ) := by
      linarith [add_div (sq.cHi : ℝ) (sq.sHi : ℝ) (D : ℝ)]
    linarith [div_div ((sq.cHi : ℝ) + (sq.sHi : ℝ)) (D : ℝ) 2,
      show ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (D : ℝ) / 2 =
        ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (2 * (D : ℝ)) by ring]
  have hxLoR : (sq.cHi : ℝ) + (sq.sHi : ℝ) ≤ 2 * (sq.x : ℝ) := by exact_mod_cast hxLo
  have hyLoR : (sq.cHi : ℝ) + (sq.sHi : ℝ) ≤ 2 * (sq.y : ℝ) := by exact_mod_cast hyLo
  have hxHiR : (2 * (sq.x : ℝ) + (sq.cHi : ℝ) + (sq.sHi : ℝ)) * (Lden : ℝ) ≤
      2 * (D : ℝ) * (Lnum : ℝ) := by exact_mod_cast hxHi
  have hyHiR : (2 * (sq.y : ℝ) + (sq.cHi : ℝ) + (sq.sHi : ℝ)) * (Lden : ℝ) ≤
      2 * (D : ℝ) * (Lnum : ℝ) := by exact_mod_cast hyHi
  have hcont : ContainedIn u ((Lnum : ℝ) / (Lden : ℝ)) := by
    rw [containedIn_iff_center, hux, huy]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (2 * (D : ℝ)) ≤ (sq.x : ℝ) / (D : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hDR]; nlinarith
      linarith
    · have h1 : (sq.x : ℝ) / (D : ℝ) + ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (2 * (D : ℝ)) ≤
          (Lnum : ℝ) / (Lden : ℝ) := by
        have hlhs : (sq.x : ℝ) / (D : ℝ) + ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (2 * (D : ℝ)) =
            (2 * (sq.x : ℝ) + (sq.cHi : ℝ) + (sq.sHi : ℝ)) / (2 * (D : ℝ)) := by
          field_simp [ne_of_gt hDR]; ring
        rw [hlhs, div_le_div_iff₀ (by positivity) hLdenR]
        linarith
      linarith
    · have h1 : ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (2 * (D : ℝ)) ≤ (sq.y : ℝ) / (D : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hDR]; nlinarith
      linarith
    · have h1 : (sq.y : ℝ) / (D : ℝ) + ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (2 * (D : ℝ)) ≤
          (Lnum : ℝ) / (Lden : ℝ) := by
        have hlhs : (sq.y : ℝ) / (D : ℝ) + ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (2 * (D : ℝ)) =
            (2 * (sq.y : ℝ) + (sq.cHi : ℝ) + (sq.sHi : ℝ)) / (2 * (D : ℝ)) := by
          field_simp [ne_of_gt hDR]; ring
        rw [hlhs, div_le_div_iff₀ (by positivity) hLdenR]
        linarith
      linarith
  exact ⟨u, hreal, hcont⟩

private lemma projHalfWidth_x_le {D : Int} {sq : IntervalSquare} {u : UnitSquare}
    (hD : 0 < D) (h : IntervalRealizes D sq u) :
    u.projHalfWidth 1 0 ≤ ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (2 * (D : ℝ)) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rcases h with ⟨_, _, hc0, hs0, hcLo, hcHi, hsLo, hsHi⟩
  have huc : 0 ≤ u.cos := le_trans (div_nonneg (by exact_mod_cast hc0) (le_of_lt hDR)) hcLo
  have hus : 0 ≤ u.sin := le_trans (div_nonneg (by exact_mod_cast hs0) (le_of_lt hDR)) hsLo
  simp only [UnitSquare.projHalfWidth, one_mul, zero_mul, add_zero, neg_mul, abs_neg,
    abs_of_nonneg huc, abs_of_nonneg hus]
  have hsum : u.cos + u.sin ≤ ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (D : ℝ) := by
    rw [add_div]; linarith
  have hdiv : ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (D : ℝ) / 2 =
      ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (2 * (D : ℝ)) := by ring
  linarith

private lemma projHalfWidth_y_le {D : Int} {sq : IntervalSquare} {u : UnitSquare}
    (hD : 0 < D) (h : IntervalRealizes D sq u) :
    u.projHalfWidth 0 1 ≤ ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (2 * (D : ℝ)) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rcases h with ⟨_, _, hc0, hs0, hcLo, hcHi, hsLo, hsHi⟩
  have huc : 0 ≤ u.cos := le_trans (div_nonneg (by exact_mod_cast hc0) (le_of_lt hDR)) hcLo
  have hus : 0 ≤ u.sin := le_trans (div_nonneg (by exact_mod_cast hs0) (le_of_lt hDR)) hsLo
  simp only [UnitSquare.projHalfWidth, zero_mul, one_mul, zero_add, neg_zero,
    abs_of_nonneg huc, abs_of_nonneg hus]
  have hsum : u.sin + u.cos ≤ ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (D : ℝ) := by
    rw [add_div]; linarith
  have hdiv : ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (D : ℝ) / 2 =
      ((sq.cHi : ℝ) + (sq.sHi : ℝ)) / (2 * (D : ℝ)) := by ring
  linarith

private lemma intervalStop_sound {D : Int} (hD : 0 < D) {a b : IntervalSquare}
    (hstop : intervalStop a b = true) {ua ub : UnitSquare}
    (ha : IntervalRealizes D a ua) (hb : IntervalRealizes D b ub) :
    InteriorDisjoint ua ub := by
  have hstop' : a.xHi2 ≤ b.xLo2 := of_decide_eq_true hstop
  unfold IntervalSquare.xHi2 IntervalSquare.xLo2 at hstop'
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hstopR : ((a.cHi : ℝ) + (a.sHi : ℝ)) + ((b.cHi : ℝ) + (b.sHi : ℝ)) ≤
      2 * ((b.x : ℝ) - (a.x : ℝ)) := by
    have : 2 * (a.x : ℝ) + ((a.cHi : ℝ) + (a.sHi : ℝ)) ≤
        2 * (b.x : ℝ) - ((b.cHi : ℝ) + (b.sHi : ℝ)) := by exact_mod_cast hstop'
    linarith
  apply interiorDisjoint_of_sat ua ub 1 0 (Or.inl one_ne_zero)
  have hpa := projHalfWidth_x_le hD ha
  have hpb := projHalfWidth_x_le hD hb
  have hdx : (ub.cx - ua.cx) * 1 + (ub.cy - ua.cy) * 0 = ((b.x : ℝ) - (a.x : ℝ)) / (D : ℝ) := by
    rw [ha.1, hb.1]; ring
  rw [hdx]
  have hle : (((a.cHi : ℝ) + (a.sHi : ℝ)) + ((b.cHi : ℝ) + (b.sHi : ℝ))) / (2 * (D : ℝ)) ≤
      ((b.x : ℝ) - (a.x : ℝ)) / (D : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hDR]; nlinarith
  have hadd : ((a.cHi : ℝ) + (a.sHi : ℝ)) / (2 * (D : ℝ)) +
      ((b.cHi : ℝ) + (b.sHi : ℝ)) / (2 * (D : ℝ)) =
      (((a.cHi : ℝ) + (a.sHi : ℝ)) + ((b.cHi : ℝ) + (b.sHi : ℝ))) / (2 * (D : ℝ)) := by ring
  exact le_trans (by linarith) (le_abs_self _)

private lemma intervalSepAABB_sound {D : Int} (hD : 0 < D) {a b : IntervalSquare}
    (hsep : intervalSepAABB a b = true) {ua ub : UnitSquare}
    (ha : IntervalRealizes D a ua) (hb : IntervalRealizes D b ub) :
    InteriorDisjoint ua ub := by
  simp only [intervalSepAABB, Bool.or_eq_true, decide_eq_true_eq] at hsep
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hadd : ((a.cHi : ℝ) + (a.sHi : ℝ)) / (2 * (D : ℝ)) +
      ((b.cHi : ℝ) + (b.sHi : ℝ)) / (2 * (D : ℝ)) =
      (((a.cHi : ℝ) + (a.sHi : ℝ)) + ((b.cHi : ℝ) + (b.sHi : ℝ))) / (2 * (D : ℝ)) := by ring
  rcases hsep with ((hxp | hxn) | hyp) | hyn
  · apply interiorDisjoint_of_sat ua ub 1 0 (Or.inl one_ne_zero)
    have hpa := projHalfWidth_x_le hD ha
    have hpb := projHalfWidth_x_le hD hb
    have hR : ((a.cHi : ℝ) + (a.sHi : ℝ)) + ((b.cHi : ℝ) + (b.sHi : ℝ)) ≤
        2 * ((b.x : ℝ) - (a.x : ℝ)) := by exact_mod_cast hxp
    have hdx : (ub.cx - ua.cx) * 1 + (ub.cy - ua.cy) * 0 = ((b.x : ℝ) - (a.x : ℝ)) / (D : ℝ) := by
      rw [ha.1, hb.1]; ring
    rw [hdx]
    have hle : (((a.cHi : ℝ) + (a.sHi : ℝ)) + ((b.cHi : ℝ) + (b.sHi : ℝ))) / (2 * (D : ℝ)) ≤
        ((b.x : ℝ) - (a.x : ℝ)) / (D : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hDR]; nlinarith
    exact le_trans (by linarith) (le_abs_self _)
  · apply interiorDisjoint_of_sat ua ub 1 0 (Or.inl one_ne_zero)
    have hpa := projHalfWidth_x_le hD ha
    have hpb := projHalfWidth_x_le hD hb
    have hR : ((a.cHi : ℝ) + (a.sHi : ℝ)) + ((b.cHi : ℝ) + (b.sHi : ℝ)) ≤
        -(2 * ((b.x : ℝ) - (a.x : ℝ))) := by exact_mod_cast hxn
    have hdx : (ub.cx - ua.cx) * 1 + (ub.cy - ua.cy) * 0 = ((b.x : ℝ) - (a.x : ℝ)) / (D : ℝ) := by
      rw [ha.1, hb.1]; ring
    rw [hdx]
    have hle : (((a.cHi : ℝ) + (a.sHi : ℝ)) + ((b.cHi : ℝ) + (b.sHi : ℝ))) / (2 * (D : ℝ)) ≤
        -(((b.x : ℝ) - (a.x : ℝ)) / (D : ℝ)) := by
      rw [show -(((b.x : ℝ) - (a.x : ℝ)) / (D : ℝ)) = (-((b.x : ℝ) - (a.x : ℝ))) / (D : ℝ) by ring]
      rw [div_le_div_iff₀ (by positivity) hDR]; nlinarith
    exact le_trans (by linarith) (neg_le_abs _)
  · apply interiorDisjoint_of_sat ua ub 0 1 (Or.inr one_ne_zero)
    have hpa := projHalfWidth_y_le hD ha
    have hpb := projHalfWidth_y_le hD hb
    have hR : ((a.cHi : ℝ) + (a.sHi : ℝ)) + ((b.cHi : ℝ) + (b.sHi : ℝ)) ≤
        2 * ((b.y : ℝ) - (a.y : ℝ)) := by exact_mod_cast hyp
    have hdy : (ub.cx - ua.cx) * 0 + (ub.cy - ua.cy) * 1 = ((b.y : ℝ) - (a.y : ℝ)) / (D : ℝ) := by
      rw [ha.2.1, hb.2.1]; ring
    rw [hdy]
    have hle : (((a.cHi : ℝ) + (a.sHi : ℝ)) + ((b.cHi : ℝ) + (b.sHi : ℝ))) / (2 * (D : ℝ)) ≤
        ((b.y : ℝ) - (a.y : ℝ)) / (D : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hDR]; nlinarith
    exact le_trans (by linarith) (le_abs_self _)
  · apply interiorDisjoint_of_sat ua ub 0 1 (Or.inr one_ne_zero)
    have hpa := projHalfWidth_y_le hD ha
    have hpb := projHalfWidth_y_le hD hb
    have hR : ((a.cHi : ℝ) + (a.sHi : ℝ)) + ((b.cHi : ℝ) + (b.sHi : ℝ)) ≤
        -(2 * ((b.y : ℝ) - (a.y : ℝ))) := by exact_mod_cast hyn
    have hdy : (ub.cx - ua.cx) * 0 + (ub.cy - ua.cy) * 1 = ((b.y : ℝ) - (a.y : ℝ)) / (D : ℝ) := by
      rw [ha.2.1, hb.2.1]; ring
    rw [hdy]
    have hle : (((a.cHi : ℝ) + (a.sHi : ℝ)) + ((b.cHi : ℝ) + (b.sHi : ℝ))) / (2 * (D : ℝ)) ≤
        -(((b.y : ℝ) - (a.y : ℝ)) / (D : ℝ)) := by
      rw [show -(((b.y : ℝ) - (a.y : ℝ)) / (D : ℝ)) = (-((b.y : ℝ) - (a.y : ℝ))) / (D : ℝ) by ring]
      rw [div_le_div_iff₀ (by positivity) hDR]; nlinarith
    exact le_trans (by linarith) (neg_le_abs _)

private lemma div_two_sq_le_add_div_sq {a b c D : ℝ} (hD : 0 < D) (h : a ≤ 2 * (b + c)) :
    a / (2 * D ^ 2) ≤ b / D ^ 2 + c / D ^ 2 := by
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma div_two_sq_le_neg_add_div_sq {a b c D : ℝ} (hD : 0 < D) (h : a ≤ -2 * (b + c)) :
    a / (2 * D ^ 2) ≤ -(b / D ^ 2 + c / D ^ 2) := by
  rw [← add_div, ← neg_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma intervalSepAxesOf_sound {D : Int} (hD : 0 < D) {a b : IntervalSquare}
    (hsep : intervalSepAxesOf D a b = true) {ua ub : UnitSquare}
    (ha : IntervalRealizes D a ua) (hb : IntervalRealizes D b ub) :
    InteriorDisjoint ua ub := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  rcases ha with ⟨hax, hay, hac0, has0, hacLo, hacHi, hasLo, hasHi⟩
  rcases hb with ⟨hbx, hby, hbc0, hbs0, hbcLo, hbcHi, hbsLo, hbsHi⟩
  have huac0 : 0 ≤ ua.cos := le_trans (div_nonneg (by exact_mod_cast hac0) (le_of_lt hDR)) hacLo
  have huas0 : 0 ≤ ua.sin := le_trans (div_nonneg (by exact_mod_cast has0) (le_of_lt hDR)) hasLo
  have hubc0 : 0 ≤ ub.cos := le_trans (div_nonneg (by exact_mod_cast hbc0) (le_of_lt hDR)) hbcLo
  have hubs0 : 0 ≤ ub.sin := le_trans (div_nonneg (by exact_mod_cast hbs0) (le_of_lt hDR)) hbsLo
  have hdir1 : ua.cos ≠ 0 ∨ ua.sin ≠ 0 := by
    by_contra h
    push Not at h
    have hcs := ua.cos_sq_add_sin_sq
    rw [h.1, h.2] at hcs
    norm_num at hcs
  have hdir2 : -ua.sin ≠ 0 ∨ ua.cos ≠ 0 := by
    rcases hdir1 with h | h
    · exact Or.inr h
    · exact Or.inl (neg_ne_zero.mpr h)
  -- Common bound on |cos a cos b + sin a sin b| + |-cos a sin b + sin a cos b|
  have hdot_le : |ua.cos * ub.cos + ua.sin * ub.sin| ≤
      ((a.cHi : ℝ) * (b.cHi : ℝ) + (a.sHi : ℝ) * (b.sHi : ℝ)) / (D : ℝ) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have h1 : ua.cos * ub.cos ≤ ((a.cHi : ℝ) / (D : ℝ)) * ((b.cHi : ℝ) / (D : ℝ)) :=
      mul_le_mul hacHi hbcHi hubc0 (le_trans huac0 hacHi)
    have h2 : ua.sin * ub.sin ≤ ((a.sHi : ℝ) / (D : ℝ)) * ((b.sHi : ℝ) / (D : ℝ)) :=
      mul_le_mul hasHi hbsHi hubs0 (le_trans huas0 hasHi)
    have h3 : ((a.cHi : ℝ) / (D : ℝ)) * ((b.cHi : ℝ) / (D : ℝ)) +
        ((a.sHi : ℝ) / (D : ℝ)) * ((b.sHi : ℝ) / (D : ℝ)) =
        ((a.cHi : ℝ) * (b.cHi : ℝ) + (a.sHi : ℝ) * (b.sHi : ℝ)) / (D : ℝ) ^ 2 := by ring
    linarith
  have hcross_le : |-ua.cos * ub.sin + ua.sin * ub.cos| ≤
      ((max (a.sHi * b.cHi - a.cLo * b.sLo) (a.cHi * b.sHi - a.sLo * b.cLo) : Int) : ℝ) /
      (D : ℝ) ^ 2 := by
    have h1 : ua.sin * ub.cos ≤ ((a.sHi : ℝ) / (D : ℝ)) * ((b.cHi : ℝ) / (D : ℝ)) :=
      mul_le_mul hasHi hbcHi hubc0 (le_trans huas0 hasHi)
    have h2 : ((a.cLo : ℝ) / (D : ℝ)) * ((b.sLo : ℝ) / (D : ℝ)) ≤ ua.cos * ub.sin :=
      mul_le_mul hacLo hbsLo (div_nonneg (by exact_mod_cast hbs0) (le_of_lt hDR)) huac0
    have h3 : ua.cos * ub.sin ≤ ((a.cHi : ℝ) / (D : ℝ)) * ((b.sHi : ℝ) / (D : ℝ)) :=
      mul_le_mul hacHi hbsHi hubs0 (le_trans huac0 hacHi)
    have h4 : ((a.sLo : ℝ) / (D : ℝ)) * ((b.cLo : ℝ) / (D : ℝ)) ≤ ua.sin * ub.cos :=
      mul_le_mul hasLo hbcLo (div_nonneg (by exact_mod_cast hbc0) (le_of_lt hDR)) huas0
    rw [abs_le]
    have hmax1 : ((a.sHi : ℝ) * (b.cHi : ℝ) - (a.cLo : ℝ) * (b.sLo : ℝ)) ≤
        ((max (a.sHi * b.cHi - a.cLo * b.sLo) (a.cHi * b.sHi - a.sLo * b.cLo) : Int) : ℝ) := by
      have hm : ((a.sHi * b.cHi - a.cLo * b.sLo : Int) : ℝ) ≤
          ((max (a.sHi * b.cHi - a.cLo * b.sLo) (a.cHi * b.sHi - a.sLo * b.cLo) : Int) : ℝ) := by
        exact_mod_cast le_max_left (a.sHi * b.cHi - a.cLo * b.sLo) (a.cHi * b.sHi - a.sLo * b.cLo)
      simpa only [Int.cast_sub, Int.cast_mul] using hm
    have hmax2 : ((a.cHi : ℝ) * (b.sHi : ℝ) - (a.sLo : ℝ) * (b.cLo : ℝ)) ≤
        ((max (a.sHi * b.cHi - a.cLo * b.sLo) (a.cHi * b.sHi - a.sLo * b.cLo) : Int) : ℝ) := by
      have hm : ((a.cHi * b.sHi - a.sLo * b.cLo : Int) : ℝ) ≤
          ((max (a.sHi * b.cHi - a.cLo * b.sLo) (a.cHi * b.sHi - a.sLo * b.cLo) : Int) : ℝ) := by
        exact_mod_cast le_max_right (a.sHi * b.cHi - a.cLo * b.sLo) (a.cHi * b.sHi - a.sLo * b.cLo)
      simpa only [Int.cast_sub, Int.cast_mul] using hm
    constructor
    · have hlo : -(((a.cHi : ℝ) * (b.sHi : ℝ) - (a.sLo : ℝ) * (b.cLo : ℝ)) / (D : ℝ) ^ 2) ≤
          -ua.cos * ub.sin + ua.sin * ub.cos := by
        have : ((a.sLo : ℝ) / (D : ℝ)) * ((b.cLo : ℝ) / (D : ℝ)) -
            ((a.cHi : ℝ) / (D : ℝ)) * ((b.sHi : ℝ) / (D : ℝ)) =
            -(((a.cHi : ℝ) * (b.sHi : ℝ) - (a.sLo : ℝ) * (b.cLo : ℝ)) / (D : ℝ) ^ 2) := by ring
        linarith
      have hdiv : ((a.cHi : ℝ) * (b.sHi : ℝ) - (a.sLo : ℝ) * (b.cLo : ℝ)) / (D : ℝ) ^ 2 ≤
          ((max (a.sHi * b.cHi - a.cLo * b.sLo) (a.cHi * b.sHi - a.sLo * b.cLo) : Int) : ℝ) /
          (D : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hmax2 (le_of_lt hD2)
      linarith
    · have hhi : -ua.cos * ub.sin + ua.sin * ub.cos ≤
          ((a.sHi : ℝ) * (b.cHi : ℝ) - (a.cLo : ℝ) * (b.sLo : ℝ)) / (D : ℝ) ^ 2 := by
        have : ((a.sHi : ℝ) / (D : ℝ)) * ((b.cHi : ℝ) / (D : ℝ)) -
            ((a.cLo : ℝ) / (D : ℝ)) * ((b.sLo : ℝ) / (D : ℝ)) =
            ((a.sHi : ℝ) * (b.cHi : ℝ) - (a.cLo : ℝ) * (b.sLo : ℝ)) / (D : ℝ) ^ 2 := by ring
        linarith
      have hdiv : ((a.sHi : ℝ) * (b.cHi : ℝ) - (a.cLo : ℝ) * (b.sLo : ℝ)) / (D : ℝ) ^ 2 ≤
          ((max (a.sHi * b.cHi - a.cLo * b.sLo) (a.cHi * b.sHi - a.sLo * b.cLo) : Int) : ℝ) /
          (D : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hmax1 (le_of_lt hD2)
      linarith
  set rhs : Int := D * D + a.cHi * b.cHi + a.sHi * b.sHi +
    max (a.sHi * b.cHi - a.cLo * b.sLo) (a.cHi * b.sHi - a.sLo * b.cLo)
  have hrhs_real : (rhs : ℝ) / (2 * (D : ℝ) ^ 2) =
      1 / 2 + (((a.cHi : ℝ) * (b.cHi : ℝ) + (a.sHi : ℝ) * (b.sHi : ℝ)) / (D : ℝ) ^ 2 +
      ((max (a.sHi * b.cHi - a.cLo * b.sLo) (a.cHi * b.sHi - a.sLo * b.cLo) : Int) : ℝ) /
      (D : ℝ) ^ 2) / 2 := by
    have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDR
    dsimp only [rhs]
    push_cast
    field_simp [hDne]
    ring
  -- Self-projection along both axes is 1/2
  have hself1 : ua.projHalfWidth ua.cos ua.sin = 1 / 2 := by
    unfold UnitSquare.projHalfWidth
    have h1 : ua.cos * ua.cos + ua.sin * ua.sin = 1 := by
      simpa [sq] using ua.cos_sq_add_sin_sq
    have h2 : -ua.cos * ua.sin + ua.sin * ua.cos = 0 := by ring
    rw [h1, h2]; norm_num
  have hself2 : ua.projHalfWidth (-ua.sin) ua.cos = 1 / 2 := by
    unfold UnitSquare.projHalfWidth
    have h1 : -ua.sin * ua.cos + ua.cos * ua.sin = 0 := by ring
    have h2 : -(-ua.sin) * ua.sin + ua.cos * ua.cos = 1 := by
      have := ua.cos_sq_add_sin_sq; linarith
    rw [h1, h2]; norm_num
  -- Bound on ub projection along both axes
  have hsum1 : ua.projHalfWidth ua.cos ua.sin + ub.projHalfWidth ua.cos ua.sin ≤
      (rhs : ℝ) / (2 * (D : ℝ) ^ 2) := by
    rw [hself1, hrhs_real]
    unfold UnitSquare.projHalfWidth
    linarith
  have hsum2 : ua.projHalfWidth (-ua.sin) ua.cos + ub.projHalfWidth (-ua.sin) ua.cos ≤
      (rhs : ℝ) / (2 * (D : ℝ) ^ 2) := by
    rw [hself2, hrhs_real]
    unfold UnitSquare.projHalfWidth
    have habs1 : |-ua.sin * ub.cos + ua.cos * ub.sin| = |-ua.cos * ub.sin + ua.sin * ub.cos| := by
      rw [show -ua.sin * ub.cos + ua.cos * ub.sin = -(-ua.cos * ub.sin + ua.sin * ub.cos) by ring,
        abs_neg]
    have habs2 : |-(-ua.sin) * ub.sin + ua.cos * ub.cos| = |ua.cos * ub.cos + ua.sin * ub.sin| := by
      congr 1; ring
    rw [habs1, habs2]
    linarith
  -- Unpack boolean disjunction
  simp only [intervalSepAxesOf, Bool.or_eq_true, decide_eq_true_eq] at hsep
  have hdx_eq : ub.cx - ua.cx = (((b.x - a.x : Int) : ℝ)) / (D : ℝ) := by
    rw [hax, hbx]; push_cast; ring
  have hdy_eq : ub.cy - ua.cy = (((b.y - a.y : Int) : ℝ)) / (D : ℝ) := by
    rw [hay, hby]; push_cast; ring
  rcases hsep with ((h1 | h2) | h3) | h4
  · apply interiorDisjoint_of_sat ua ub ua.cos ua.sin hdir1
    have hp1 := mulLo_le_mul (b.x - a.x) a.cLo a.cHi hDR hacLo hacHi
    have hp2 := mulLo_le_mul (b.y - a.y) a.sLo a.sHi hDR hasLo hasHi
    have hR : (rhs : ℝ) ≤
        2 * (((mulLo (b.x - a.x) a.cLo a.cHi : Int) : ℝ) +
          ((mulLo (b.y - a.y) a.sLo a.sHi : Int) : ℝ)) := by exact_mod_cast h1
    have hdiv := div_two_sq_le_add_div_sq hDR hR
    rw [hdx_eq, hdy_eq]
    exact le_trans hsum1 (le_trans hdiv (le_trans (by linarith) (le_abs_self _)))
  · apply interiorDisjoint_of_sat ua ub ua.cos ua.sin hdir1
    have hp1 := mul_le_mulHi (b.x - a.x) a.cLo a.cHi hDR hacLo hacHi
    have hp2 := mul_le_mulHi (b.y - a.y) a.sLo a.sHi hDR hasLo hasHi
    have hR : (rhs : ℝ) ≤
        -2 * (((mulHi (b.x - a.x) a.cLo a.cHi : Int) : ℝ) +
          ((mulHi (b.y - a.y) a.sLo a.sHi : Int) : ℝ)) := by exact_mod_cast h2
    have hdiv := div_two_sq_le_neg_add_div_sq hDR hR
    rw [hdx_eq, hdy_eq]
    exact le_trans hsum1 (le_trans hdiv (le_trans (by linarith) (neg_le_abs _)))
  · apply interiorDisjoint_of_sat ua ub (-ua.sin) ua.cos hdir2
    have hp1 := mulLo_le_mul (-(b.x - a.x)) a.sLo a.sHi hDR hasLo hasHi
    have hp2 := mulLo_le_mul (b.y - a.y) a.cLo a.cHi hDR hacLo hacHi
    have hR : (rhs : ℝ) ≤
        2 * (((mulLo (-(b.x - a.x)) a.sLo a.sHi : Int) : ℝ) +
          ((mulLo (b.y - a.y) a.cLo a.cHi : Int) : ℝ)) := by exact_mod_cast h3
    have hdiv := div_two_sq_le_add_div_sq hDR hR
    have hproj : (ub.cx - ua.cx) * (-ua.sin) + (ub.cy - ua.cy) * ua.cos =
        (((-(b.x - a.x) : Int) : ℝ) / (D : ℝ)) * ua.sin +
        (((b.y - a.y : Int) : ℝ) / (D : ℝ)) * ua.cos := by
      rw [hdx_eq, hdy_eq]; push_cast; ring
    rw [hproj]
    exact le_trans hsum2 (le_trans hdiv (le_trans (by linarith) (le_abs_self _)))
  · apply interiorDisjoint_of_sat ua ub (-ua.sin) ua.cos hdir2
    have hp1 := mul_le_mulHi (-(b.x - a.x)) a.sLo a.sHi hDR hasLo hasHi
    have hp2 := mul_le_mulHi (b.y - a.y) a.cLo a.cHi hDR hacLo hacHi
    have hR : (rhs : ℝ) ≤
        -2 * (((mulHi (-(b.x - a.x)) a.sLo a.sHi : Int) : ℝ) +
          ((mulHi (b.y - a.y) a.cLo a.cHi : Int) : ℝ)) := by exact_mod_cast h4
    have hdiv := div_two_sq_le_neg_add_div_sq hDR hR
    have hproj : (ub.cx - ua.cx) * (-ua.sin) + (ub.cy - ua.cy) * ua.cos =
        (((-(b.x - a.x) : Int) : ℝ) / (D : ℝ)) * ua.sin +
        (((b.y - a.y : Int) : ℝ) / (D : ℝ)) * ua.cos := by
      rw [hdx_eq, hdy_eq]; push_cast; ring
    rw [hproj]
    exact le_trans hsum2 (le_trans hdiv (le_trans (by linarith) (neg_le_abs _)))

/-- Soundness of the integer interval packing checker: if `checkIntervalPacking` returns `true`,
then there exists a valid packing of `squares.length` unit squares in `[0, Lnum / Lden]²`. -/
theorem checkIntervalPacking_sound (D Lnum Lden : Int) (squares : List IntervalSquare)
    (h : checkIntervalPacking D Lnum Lden squares = true) :
    ValidPacking squares.length ((Lnum : ℝ) / (Lden : ℝ)) := by
  simp only [checkIntervalPacking, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hD, hLden⟩, hall⟩, hsort⟩, hsweep⟩
  rw [List.all_eq_true] at hall
  have hlift : ∀ i : Fin squares.length,
      ∃ u : UnitSquare, IntervalRealizes D squares[i] u ∧
        ContainedIn u ((Lnum : ℝ) / (Lden : ℝ)) := fun i =>
    lift_intervalSquare hD hLden (hall squares[i] (List.getElem_mem i.isLt))
  let f : Fin squares.length → UnitSquare := fun i => Classical.choose (hlift i)
  have hf_real : ∀ i : Fin squares.length, IntervalRealizes D squares[i] (f i) := fun i =>
    (Classical.choose_spec (hlift i)).1
  have hf_cont : ∀ i : Fin squares.length, ContainedIn (f i) ((Lnum : ℝ) / (Lden : ℝ)) := fun i =>
    (Classical.choose_spec (hlift i)).2
  have hpair : ∀ i j : Nat, (hij : i < j) → (hj : j < squares.length) →
      ∀ ua ub, IntervalRealizes D squares[i] ua → IntervalRealizes D squares[j] ub →
        InteriorDisjoint ua ub := by
    apply sweepPairs_sound
      (le := intervalLe) (stop := intervalStop) (pairCheck := intervalPairCheck D)
      (pairProp := fun a b => ∀ ua ub, IntervalRealizes D a ua → IntervalRealizes D b ub →
        InteriorDisjoint ua ub)
    · intro a b c hab hbc
      simp only [intervalLe, decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc
    · intro a b c hstop hle
      simp only [intervalStop, intervalLe, decide_eq_true_eq] at hstop hle ⊢
      exact le_trans hstop hle
    · intro a b hstop ua ub ha hb
      exact intervalStop_sound hD hstop ha hb
    · intro a b hchk ua ub ha hb
      simp only [intervalPairCheck, Bool.or_eq_true] at hchk
      rcases hchk with (haabb | haxA) | haxB
      · exact intervalSepAABB_sound hD haabb ha hb
      · exact intervalSepAxesOf_sound hD haxA ha hb
      · exact interiorDisjoint_symm (intervalSepAxesOf_sound hD haxB hb ha)
    · exact hsort
    · exact hsweep
  refine ⟨f, hf_cont, ?_⟩
  intro i j hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hpair i.val j.val hlt j.isLt (f i) (f j) (hf_real i) (hf_real j)
  · exact interiorDisjoint_symm
      (hpair j.val i.val hgt i.isLt (f j) (f i) (hf_real j) (hf_real i))

end Squares.Upper
