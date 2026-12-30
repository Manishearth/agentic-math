import Squares.Geometry
import Squares.Upper.Sweep

/-!
# Exact `ℤ[√2]` Quarter-Integer Packing Checker (`{0°, 45°}`)

Verifies zero-padding packings of unit squares rotated by `0°` or `45°` whose centers
and container side length lie in `(1/4) ℤ[√2]`:

* `ZSqrt2`: elements `a + b√2` with exact sign decision `ZSqrt2.nonneg`.
* `Sqrt2Square`: center `(xa + xb√2)/4, (ya + yb√2)/4` and orientation `rot : Bool`
  (`false` = `0°`, `true` = `45°`).
* `checkSqrt2Packing`: sorted-X sweep-line verifier checking containment and exact
  4-axis SAT along `(1, 0)`, `(0, 1)`, `(1, 1)`, and `(1, -1)`.
-/

namespace Squares.Upper

/-- An element `a + b√2` of `ℤ[√2]`. -/
structure ZSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

/-- Real value `a + b√2`. -/
noncomputable def ZSqrt2.toReal (z : ZSqrt2) : ℝ :=
  (z.a : ℝ) + (z.b : ℝ) * Real.sqrt 2

/-- Addition in `ℤ[√2]`. -/
def ZSqrt2.add (x y : ZSqrt2) : ZSqrt2 :=
  ⟨x.a + y.a, x.b + y.b⟩

/-- Subtraction in `ℤ[√2]`. -/
def ZSqrt2.sub (x y : ZSqrt2) : ZSqrt2 :=
  ⟨x.a - y.a, x.b - y.b⟩

/-- Negation in `ℤ[√2]`. -/
def ZSqrt2.neg (x : ZSqrt2) : ZSqrt2 :=
  ⟨-x.a, -x.b⟩

/-- Multiplication in `ℤ[√2]`. -/
def ZSqrt2.mul (x y : ZSqrt2) : ZSqrt2 :=
  ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩

/-- Exact sign decision for `a + b√2 ≥ 0` using pure integer arithmetic. -/
def ZSqrt2.nonneg (z : ZSqrt2) : Bool :=
  if 0 ≤ z.a then
    if 0 ≤ z.b then true else decide (2 * z.b * z.b ≤ z.a * z.a)
  else
    if 0 ≤ z.b then decide (z.a * z.a ≤ 2 * z.b * z.b) else false

lemma ZSqrt2.toReal_add (x y : ZSqrt2) : (x.add y).toReal = x.toReal + y.toReal := by
  simp only [toReal, add]; push_cast; ring

lemma ZSqrt2.toReal_sub (x y : ZSqrt2) : (x.sub y).toReal = x.toReal - y.toReal := by
  simp only [toReal, sub]; push_cast; ring

lemma ZSqrt2.toReal_neg (x : ZSqrt2) : x.neg.toReal = -x.toReal := by
  simp only [toReal, neg]; push_cast; ring

lemma ZSqrt2.toReal_mul (x y : ZSqrt2) : (x.mul y).toReal = x.toReal * y.toReal := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [toReal, mul]
  push_cast
  calc
    (x.a : ℝ) * (y.a : ℝ) + 2 * (x.b : ℝ) * (y.b : ℝ) +
        ((x.a : ℝ) * (y.b : ℝ) + (x.b : ℝ) * (y.a : ℝ)) * Real.sqrt 2
      = (x.a : ℝ) * (y.a : ℝ) +
        ((x.a : ℝ) * (y.b : ℝ) + (x.b : ℝ) * (y.a : ℝ)) * Real.sqrt 2 +
        (x.b : ℝ) * (y.b : ℝ) * (Real.sqrt 2 * Real.sqrt 2) := by rw [h2]; ring
    _ = ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2) * ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 2) := by ring

/-- Exact correctness of `ZSqrt2.nonneg`: `z.nonneg = true ↔ 0 ≤ z.toReal`. -/
theorem ZSqrt2.nonneg_iff (z : ZSqrt2) : z.nonneg = true ↔ 0 ≤ z.toReal := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold nonneg toReal
  split_ifs with ha hb hb2
  · have haR : (0 : ℝ) ≤ (z.a : ℝ) := by exact_mod_cast ha
    have hbR : (0 : ℝ) ≤ (z.b : ℝ) := by exact_mod_cast hb
    exact ⟨fun _ => by positivity, fun _ => rfl⟩
  · simp only [decide_eq_true_eq]
    have haR : (0 : ℝ) ≤ (z.a : ℝ) := by exact_mod_cast ha
    have hbR : (z.b : ℝ) < 0 := by exact_mod_cast Int.not_le.mp hb
    constructor
    · intro hle
      have hR : 2 * (z.b : ℝ) * (z.b : ℝ) ≤ (z.a : ℝ) * (z.a : ℝ) := by exact_mod_cast hle
      have hsq : (-(z.b : ℝ) * Real.sqrt 2) ^ 2 ≤ (z.a : ℝ) ^ 2 := by
        calc
          (-(z.b : ℝ) * Real.sqrt 2) ^ 2 = (z.b : ℝ) ^ 2 * Real.sqrt 2 ^ 2 := by ring
          _ = 2 * (z.b : ℝ) * (z.b : ℝ) := by rw [h2]; ring
          _ ≤ (z.a : ℝ) ^ 2 := by nlinarith
      have hnb : 0 ≤ -(z.b : ℝ) * Real.sqrt 2 := by nlinarith
      have : -(z.b : ℝ) * Real.sqrt 2 ≤ (z.a : ℝ) := by nlinarith
      linarith
    · intro hge
      have hle : -(z.b : ℝ) * Real.sqrt 2 ≤ (z.a : ℝ) := by linarith
      have hnb : 0 ≤ -(z.b : ℝ) * Real.sqrt 2 := by nlinarith
      have hsq : (-(z.b : ℝ) * Real.sqrt 2) ^ 2 ≤ (z.a : ℝ) ^ 2 := by nlinarith
      have hR : 2 * (z.b : ℝ) * (z.b : ℝ) ≤ (z.a : ℝ) * (z.a : ℝ) := by
        have : (-(z.b : ℝ) * Real.sqrt 2) ^ 2 = 2 * (z.b : ℝ) * (z.b : ℝ) := by
          calc
            (-(z.b : ℝ) * Real.sqrt 2) ^ 2 = (z.b : ℝ) ^ 2 * Real.sqrt 2 ^ 2 := by ring
            _ = 2 * (z.b : ℝ) * (z.b : ℝ) := by rw [h2]; ring
        nlinarith
      exact_mod_cast hR
  · simp only [decide_eq_true_eq]
    have haR : (z.a : ℝ) < 0 := by exact_mod_cast Int.not_le.mp ha
    have hbR : (0 : ℝ) ≤ (z.b : ℝ) := by exact_mod_cast hb2
    constructor
    · intro hle
      have hR : (z.a : ℝ) * (z.a : ℝ) ≤ 2 * (z.b : ℝ) * (z.b : ℝ) := by exact_mod_cast hle
      have hsq : (-(z.a : ℝ)) ^ 2 ≤ ((z.b : ℝ) * Real.sqrt 2) ^ 2 := by
        calc
          (-(z.a : ℝ)) ^ 2 = (z.a : ℝ) * (z.a : ℝ) := by ring
          _ ≤ 2 * (z.b : ℝ) * (z.b : ℝ) := hR
          _ = (z.b : ℝ) ^ 2 * Real.sqrt 2 ^ 2 := by rw [h2]; ring
          _ = ((z.b : ℝ) * Real.sqrt 2) ^ 2 := by ring
      have hnb : 0 ≤ (z.b : ℝ) * Real.sqrt 2 := by positivity
      have : -(z.a : ℝ) ≤ (z.b : ℝ) * Real.sqrt 2 := by nlinarith
      linarith
    · intro hge
      have hle : -(z.a : ℝ) ≤ (z.b : ℝ) * Real.sqrt 2 := by linarith
      have hsq : (-(z.a : ℝ)) ^ 2 ≤ ((z.b : ℝ) * Real.sqrt 2) ^ 2 := by nlinarith
      have hR : (z.a : ℝ) * (z.a : ℝ) ≤ 2 * (z.b : ℝ) * (z.b : ℝ) := by
        have : ((z.b : ℝ) * Real.sqrt 2) ^ 2 = 2 * (z.b : ℝ) * (z.b : ℝ) := by
          calc
            ((z.b : ℝ) * Real.sqrt 2) ^ 2 = (z.b : ℝ) ^ 2 * Real.sqrt 2 ^ 2 := by ring
            _ = 2 * (z.b : ℝ) * (z.b : ℝ) := by rw [h2]; ring
        nlinarith
      exact_mod_cast hR
  · have haR : (z.a : ℝ) < 0 := by exact_mod_cast Int.not_le.mp ha
    have hbR : (z.b : ℝ) < 0 := by exact_mod_cast Int.not_le.mp hb2
    constructor
    · intro h; cases h
    · intro h; nlinarith

/-- A unit square with quarter-integer `ℤ[√2]` center `((xa + xb√2)/4, (ya + yb√2)/4)`
and angle `0°` (`rot = false`) or `45°` (`rot = true`). -/
structure Sqrt2Square where
  xa : Int
  xb : Int
  ya : Int
  yb : Int
  rot : Bool
  deriving DecidableEq, Repr

/-- Center x-coordinate scaled by 4. -/
def Sqrt2Square.x (sq : Sqrt2Square) : ZSqrt2 := ⟨sq.xa, sq.xb⟩

/-- Center y-coordinate scaled by 4. -/
def Sqrt2Square.y (sq : Sqrt2Square) : ZSqrt2 := ⟨sq.ya, sq.yb⟩

/-- Half-width along `(1, 0)` and `(0, 1)` scaled by 4: `2` for `0°`, `2√2` for `45°`. -/
def Sqrt2Square.hAxis (rot : Bool) : ZSqrt2 :=
  if rot then ⟨0, 2⟩ else ⟨2, 0⟩

/-- Half-width along `(1, ±1)` scaled by 4: `4` for `0°`, `2√2` for `45°`. -/
def Sqrt2Square.hDiag (rot : Bool) : ZSqrt2 :=
  if rot then ⟨0, 2⟩ else ⟨4, 0⟩

/-- Left x-edge scaled by 4. -/
def Sqrt2Square.xLo (sq : Sqrt2Square) : ZSqrt2 :=
  sq.x.sub (Sqrt2Square.hAxis sq.rot)

/-- Right x-edge scaled by 4. -/
def Sqrt2Square.xHi (sq : Sqrt2Square) : ZSqrt2 :=
  sq.x.add (Sqrt2Square.hAxis sq.rot)

/-- Check containment of a `Sqrt2Square` in `[0, (La + Lb√2) / 4]²`. -/
def checkSqrt2Square (La Lb : Int) (sq : Sqrt2Square) : Bool :=
  let L : ZSqrt2 := ⟨La, Lb⟩
  let h := Sqrt2Square.hAxis sq.rot
  (sq.x.sub h).nonneg &&
  (L.sub (sq.x.add h)).nonneg &&
  (sq.y.sub h).nonneg &&
  (L.sub (sq.y.add h)).nonneg

/-- Sort order on left x-edge. -/
def sqrt2Le (a b : Sqrt2Square) : Bool :=
  (b.xLo.sub a.xLo).nonneg

/-- Early-stop predicate: `a`'s right x-edge ≤ `b`'s left x-edge. -/
def sqrt2Stop (a b : Sqrt2Square) : Bool :=
  (b.xLo.sub a.xHi).nonneg

/-- Exact 4-axis SAT check along `(1, 0)`, `(0, 1)`, `(1, 1)`, `(1, -1)`. -/
def sqrt2PairCheck (a b : Sqrt2Square) : Bool :=
  let dx := b.x.sub a.x
  let dy := b.y.sub a.y
  let sumA := (Sqrt2Square.hAxis a.rot).add (Sqrt2Square.hAxis b.rot)
  let sumD := (Sqrt2Square.hDiag a.rot).add (Sqrt2Square.hDiag b.rot)
  let dPlus := dx.add dy
  let dMinus := dx.sub dy
  (dx.sub sumA).nonneg || (dx.neg.sub sumA).nonneg ||
  (dy.sub sumA).nonneg || (dy.neg.sub sumA).nonneg ||
  (dPlus.sub sumD).nonneg || (dPlus.neg.sub sumD).nonneg ||
  (dMinus.sub sumD).nonneg || (dMinus.neg.sub sumD).nonneg

/-- Full decidable verifier for `{0°, 45°}` packings in `(1/4) ℤ[√2]`. -/
def checkSqrt2Packing (La Lb : Int) (squares : List Sqrt2Square) : Bool :=
  squares.all (checkSqrt2Square La Lb) &&
  isSortedBy sqrt2Le squares &&
  sweepPairs sqrt2Stop sqrt2PairCheck squares

/-- Real unit square realizing a `Sqrt2Square`. -/
noncomputable def Sqrt2Square.toUnitSquare (sq : Sqrt2Square) : UnitSquare :=
  ⟨sq.x.toReal / 4, sq.y.toReal / 4, if sq.rot then Real.pi / 4 else 0⟩

private lemma sqrt2_cos_sin (sq : Sqrt2Square) :
    (sq.rot = false → sq.toUnitSquare.cos = 1 ∧ sq.toUnitSquare.sin = 0) ∧
    (sq.rot = true → sq.toUnitSquare.cos = Real.sqrt 2 / 2 ∧
      sq.toUnitSquare.sin = Real.sqrt 2 / 2) := by
  constructor
  · intro h
    simp only [Sqrt2Square.toUnitSquare, UnitSquare.cos, UnitSquare.sin, h, Bool.false_eq_true,
      ↓reduceIte, Real.cos_zero, Real.sin_zero, and_self]
  · intro h
    simp only [Sqrt2Square.toUnitSquare, UnitSquare.cos, UnitSquare.sin, h, ↓reduceIte,
      Real.cos_pi_div_four, Real.sin_pi_div_four, and_self]

private lemma sqrt2_proj_x (sq : Sqrt2Square) :
    sq.toUnitSquare.projHalfWidth 1 0 = (Sqrt2Square.hAxis sq.rot).toReal / 4 := by
  have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  cases h : sq.rot
  · obtain ⟨hc, hs⟩ := (sqrt2_cos_sin sq).1 h
    simp only [UnitSquare.projHalfWidth, Sqrt2Square.hAxis, ZSqrt2.toReal, hc, hs,
      Bool.false_eq_true, ↓reduceIte]
    norm_num
  · obtain ⟨hc, hs⟩ := (sqrt2_cos_sin sq).2 h
    simp only [UnitSquare.projHalfWidth, Sqrt2Square.hAxis, ZSqrt2.toReal, hc, hs, ↓reduceIte]
    push_cast
    rw [show 1 * (Real.sqrt 2 / 2) + 0 * (Real.sqrt 2 / 2) = Real.sqrt 2 / 2 by ring,
      show -(1 : ℝ) * (Real.sqrt 2 / 2) + 0 * (Real.sqrt 2 / 2) = -(Real.sqrt 2 / 2) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
    ring

private lemma sqrt2_proj_y (sq : Sqrt2Square) :
    sq.toUnitSquare.projHalfWidth 0 1 = (Sqrt2Square.hAxis sq.rot).toReal / 4 := by
  have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  cases h : sq.rot
  · obtain ⟨hc, hs⟩ := (sqrt2_cos_sin sq).1 h
    simp only [UnitSquare.projHalfWidth, Sqrt2Square.hAxis, ZSqrt2.toReal, hc, hs,
      Bool.false_eq_true, ↓reduceIte]
    norm_num
  · obtain ⟨hc, hs⟩ := (sqrt2_cos_sin sq).2 h
    simp only [UnitSquare.projHalfWidth, Sqrt2Square.hAxis, ZSqrt2.toReal, hc, hs, ↓reduceIte]
    push_cast
    rw [show 0 * (Real.sqrt 2 / 2) + 1 * (Real.sqrt 2 / 2) = Real.sqrt 2 / 2 by ring,
      show -(0 : ℝ) * (Real.sqrt 2 / 2) + 1 * (Real.sqrt 2 / 2) = Real.sqrt 2 / 2 by ring,
      abs_of_nonneg (by positivity)]
    ring

private lemma sqrt2_proj_diag_pos (sq : Sqrt2Square) :
    sq.toUnitSquare.projHalfWidth 1 1 = (Sqrt2Square.hDiag sq.rot).toReal / 4 := by
  have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  cases h : sq.rot
  · obtain ⟨hc, hs⟩ := (sqrt2_cos_sin sq).1 h
    simp only [UnitSquare.projHalfWidth, Sqrt2Square.hDiag, ZSqrt2.toReal, hc, hs,
      Bool.false_eq_true, ↓reduceIte]
    norm_num
  · obtain ⟨hc, hs⟩ := (sqrt2_cos_sin sq).2 h
    simp only [UnitSquare.projHalfWidth, Sqrt2Square.hDiag, ZSqrt2.toReal, hc, hs, ↓reduceIte]
    push_cast
    rw [show 1 * (Real.sqrt 2 / 2) + 1 * (Real.sqrt 2 / 2) = Real.sqrt 2 by ring,
      show -(1 : ℝ) * (Real.sqrt 2 / 2) + 1 * (Real.sqrt 2 / 2) = 0 by ring,
      abs_zero, abs_of_nonneg hsq2]
    ring

private lemma sqrt2_proj_diag_neg (sq : Sqrt2Square) :
    sq.toUnitSquare.projHalfWidth 1 (-1) = (Sqrt2Square.hDiag sq.rot).toReal / 4 := by
  have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  cases h : sq.rot
  · obtain ⟨hc, hs⟩ := (sqrt2_cos_sin sq).1 h
    simp only [UnitSquare.projHalfWidth, Sqrt2Square.hDiag, ZSqrt2.toReal, hc, hs,
      Bool.false_eq_true, ↓reduceIte]
    norm_num
  · obtain ⟨hc, hs⟩ := (sqrt2_cos_sin sq).2 h
    simp only [UnitSquare.projHalfWidth, Sqrt2Square.hDiag, ZSqrt2.toReal, hc, hs, ↓reduceIte]
    push_cast
    rw [show 1 * (Real.sqrt 2 / 2) + -1 * (Real.sqrt 2 / 2) = 0 by ring,
      show -(1 : ℝ) * (Real.sqrt 2 / 2) + -1 * (Real.sqrt 2 / 2) = -Real.sqrt 2 by ring,
      abs_zero, abs_neg, abs_of_nonneg hsq2]
    ring

private lemma checkSqrt2Square_sound {La Lb : Int} {sq : Sqrt2Square}
    (h : checkSqrt2Square La Lb sq = true) :
    ContainedIn sq.toUnitSquare (((La : ℝ) + (Lb : ℝ) * Real.sqrt 2) / 4) := by
  simp only [checkSqrt2Square, Bool.and_eq_true, ZSqrt2.nonneg_iff, ZSqrt2.toReal_sub,
    ZSqrt2.toReal_add] at h
  rcases h with ⟨⟨⟨hxLo, hxHi⟩, hyLo⟩, hyHi⟩
  have hhalf : (|sq.toUnitSquare.cos| + |sq.toUnitSquare.sin|) / 2 =
      (Sqrt2Square.hAxis sq.rot).toReal / 4 := by
    have hpx := sqrt2_proj_x sq
    simp only [UnitSquare.projHalfWidth, one_mul, zero_mul, add_zero, neg_mul, abs_neg] at hpx
    exact hpx
  rw [containedIn_iff_center, hhalf]
  change (Sqrt2Square.hAxis sq.rot).toReal / 4 ≤ sq.x.toReal / 4 ∧
    sq.x.toReal / 4 ≤ ((La : ℝ) + (Lb : ℝ) * Real.sqrt 2) / 4 -
      (Sqrt2Square.hAxis sq.rot).toReal / 4 ∧
    (Sqrt2Square.hAxis sq.rot).toReal / 4 ≤ sq.y.toReal / 4 ∧
    sq.y.toReal / 4 ≤ ((La : ℝ) + (Lb : ℝ) * Real.sqrt 2) / 4 -
      (Sqrt2Square.hAxis sq.rot).toReal / 4
  have hL : (ZSqrt2.mk La Lb).toReal = (La : ℝ) + (Lb : ℝ) * Real.sqrt 2 := rfl
  rw [hL] at hxHi hyHi
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma sqrt2Stop_sound {a b : Sqrt2Square} (h : sqrt2Stop a b = true) :
    InteriorDisjoint a.toUnitSquare b.toUnitSquare := by
  simp only [sqrt2Stop, Sqrt2Square.xLo, Sqrt2Square.xHi, ZSqrt2.nonneg_iff,
    ZSqrt2.toReal_sub, ZSqrt2.toReal_add] at h
  apply interiorDisjoint_of_sat a.toUnitSquare b.toUnitSquare 1 0 (Or.inl one_ne_zero)
  rw [sqrt2_proj_x, sqrt2_proj_x]
  have hdx : (b.toUnitSquare.cx - a.toUnitSquare.cx) * 1 +
      (b.toUnitSquare.cy - a.toUnitSquare.cy) * 0 = (b.x.toReal - a.x.toReal) / 4 := by
    simp only [Sqrt2Square.toUnitSquare]; ring
  rw [hdx]
  exact le_trans (by linarith) (le_abs_self _)

private lemma sqrt2PairCheck_sound {a b : Sqrt2Square} (h : sqrt2PairCheck a b = true) :
    InteriorDisjoint a.toUnitSquare b.toUnitSquare := by
  simp only [sqrt2PairCheck, Bool.or_eq_true, ZSqrt2.nonneg_iff, ZSqrt2.toReal_sub,
    ZSqrt2.toReal_add, ZSqrt2.toReal_neg] at h
  have hcx : b.toUnitSquare.cx - a.toUnitSquare.cx = (b.x.toReal - a.x.toReal) / 4 := by
    simp only [Sqrt2Square.toUnitSquare]; ring
  have hcy : b.toUnitSquare.cy - a.toUnitSquare.cy = (b.y.toReal - a.y.toReal) / 4 := by
    simp only [Sqrt2Square.toUnitSquare]; ring
  rcases h with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
  · apply interiorDisjoint_of_sat _ _ 1 0 (Or.inl one_ne_zero)
    rw [sqrt2_proj_x, sqrt2_proj_x, hcx, hcy]
    exact le_trans (by linarith) (le_abs_self _)
  · apply interiorDisjoint_of_sat _ _ 1 0 (Or.inl one_ne_zero)
    rw [sqrt2_proj_x, sqrt2_proj_x, hcx, hcy]
    exact le_trans (by linarith) (neg_le_abs _)
  · apply interiorDisjoint_of_sat _ _ 0 1 (Or.inr one_ne_zero)
    rw [sqrt2_proj_y, sqrt2_proj_y, hcx, hcy]
    exact le_trans (by linarith) (le_abs_self _)
  · apply interiorDisjoint_of_sat _ _ 0 1 (Or.inr one_ne_zero)
    rw [sqrt2_proj_y, sqrt2_proj_y, hcx, hcy]
    exact le_trans (by linarith) (neg_le_abs _)
  · apply interiorDisjoint_of_sat _ _ 1 1 (Or.inl one_ne_zero)
    rw [sqrt2_proj_diag_pos, sqrt2_proj_diag_pos, hcx, hcy]
    exact le_trans (by linarith) (le_abs_self _)
  · apply interiorDisjoint_of_sat _ _ 1 1 (Or.inl one_ne_zero)
    rw [sqrt2_proj_diag_pos, sqrt2_proj_diag_pos, hcx, hcy]
    exact le_trans (by linarith) (neg_le_abs _)
  · apply interiorDisjoint_of_sat _ _ 1 (-1) (Or.inl one_ne_zero)
    rw [sqrt2_proj_diag_neg, sqrt2_proj_diag_neg, hcx, hcy]
    exact le_trans (by linarith) (le_abs_self _)
  · apply interiorDisjoint_of_sat _ _ 1 (-1) (Or.inl one_ne_zero)
    rw [sqrt2_proj_diag_neg, sqrt2_proj_diag_neg, hcx, hcy]
    exact le_trans (by linarith) (neg_le_abs _)

/-- Soundness of `checkSqrt2Packing`: if the decidable check returns `true`, there exists a valid
packing of `squares.length` unit squares in `[0, (La + Lb√2) / 4]²`. -/
theorem checkSqrt2Packing_sound (La Lb : Int) (squares : List Sqrt2Square)
    (h : checkSqrt2Packing La Lb squares = true) :
    ValidPacking squares.length (((La : ℝ) + (Lb : ℝ) * Real.sqrt 2) / 4) := by
  simp only [checkSqrt2Packing, Bool.and_eq_true] at h
  rcases h with ⟨⟨hall, hsort⟩, hsweep⟩
  rw [List.all_eq_true] at hall
  have hpair : ∀ i j : Nat, (hij : i < j) → (hj : j < squares.length) →
      InteriorDisjoint squares[i].toUnitSquare squares[j].toUnitSquare := by
    apply sweepPairs_sound
      (le := sqrt2Le) (stop := sqrt2Stop) (pairCheck := sqrt2PairCheck)
      (pairProp := fun a b => InteriorDisjoint a.toUnitSquare b.toUnitSquare)
    · intro a b c hab hbc
      simp only [sqrt2Le, ZSqrt2.nonneg_iff, ZSqrt2.toReal_sub] at hab hbc ⊢
      linarith
    · intro a b c hstop hle
      simp only [sqrt2Stop, sqrt2Le, ZSqrt2.nonneg_iff, ZSqrt2.toReal_sub] at hstop hle ⊢
      linarith
    · intro a b hstop
      exact sqrt2Stop_sound hstop
    · intro a b hchk
      exact sqrt2PairCheck_sound hchk
    · exact hsort
    · exact hsweep
  refine ⟨fun i => squares[i].toUnitSquare, ?_, ?_⟩
  · intro i
    exact checkSqrt2Square_sound (hall squares[i] (List.getElem_mem i.isLt))
  · intro i j hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hpair i.val j.val hlt j.isLt
    · exact interiorDisjoint_symm (hpair j.val i.val hgt i.isLt)

end Squares.Upper
