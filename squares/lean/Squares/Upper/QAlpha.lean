import Squares.Geometry
import Squares.Upper.Sweep
import Squares.Upper.Sqrt2

/-!
# Exact `ℤ[√2, √(1 + √2)]` Quarter-Integer Packing Checker (`{0°, θ₀}`)

Verifies zero-padding packings of unit squares at angles `0°` and `θ₀`, where
`α = √(1 + √2)` and
* `2 cos θ₀ = 1 - √2 + α`
* `2 sin θ₀ = 1 - α + √2·α`
satisfy `(2 cos θ₀)² + (2 sin θ₀)² = 4` by exact ring computation (`rfl`).

All centers, half-widths, and separating-axis projections lie in `(1/4) ℤ[√2, α]` (or `(1/8)`
for the rotated axes), verified by exact sign decisions reducing to `ZSqrt2.nonneg` and a
sorted-X sweep-line (`Squares.Upper.Sweep`).
-/

namespace Squares.Upper

/-- The algebraic constant `α = √(1 + √2)`. -/
noncomputable def alpha : ℝ := Real.sqrt (1 + Real.sqrt 2)

lemma alpha_nonneg : 0 ≤ alpha := Real.sqrt_nonneg _

lemma alpha_sq : alpha ^ 2 = 1 + Real.sqrt 2 :=
  Real.sq_sqrt (by positivity)

lemma alpha_mul_self : alpha * alpha = 1 + Real.sqrt 2 :=
  Real.mul_self_sqrt (by positivity)

/-- An element `a + b√2 + cα + d√2·α` of `ℤ[√2, α]`. -/
structure QAlphaElem where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

/-- Real value `a + b√2 + cα + d√2·α`. -/
noncomputable def QAlphaElem.toReal (x : QAlphaElem) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2 + ((x.c : ℝ) + (x.d : ℝ) * Real.sqrt 2) * alpha

/-- Addition in `ℤ[√2, α]`. -/
def QAlphaElem.add (x y : QAlphaElem) : QAlphaElem :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

/-- Subtraction in `ℤ[√2, α]`. -/
def QAlphaElem.sub (x y : QAlphaElem) : QAlphaElem :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩

/-- Negation in `ℤ[√2, α]`. -/
def QAlphaElem.neg (x : QAlphaElem) : QAlphaElem :=
  ⟨-x.a, -x.b, -x.c, -x.d⟩

/-- Multiplication in `ℤ[√2, α]`, using `α² = 1 + √2`. -/
def QAlphaElem.mul (x y : QAlphaElem) : QAlphaElem :=
  let p1 : ZSqrt2 := ⟨x.a, x.b⟩
  let q1 : ZSqrt2 := ⟨x.c, x.d⟩
  let p2 : ZSqrt2 := ⟨y.a, y.b⟩
  let q2 : ZSqrt2 := ⟨y.c, y.d⟩
  let realPart := (p1.mul p2).add ((q1.mul q2).mul ⟨1, 1⟩)
  let alphaPart := (p1.mul q2).add (q1.mul p2)
  ⟨realPart.a, realPart.b, alphaPart.a, alphaPart.b⟩

/-- Exact sign decision for `P + Q·α ≥ 0` reducing to `ZSqrt2.nonneg` via `α² = 1 + √2`. -/
def QAlphaElem.nonneg (x : QAlphaElem) : Bool :=
  let p : ZSqrt2 := ⟨x.a, x.b⟩
  let q : ZSqrt2 := ⟨x.c, x.d⟩
  let p2 := p.mul p
  let q2 := (q.mul q).mul ⟨1, 1⟩
  if p.nonneg then
    if q.nonneg then true else (p2.sub q2).nonneg
  else
    if q.nonneg then (q2.sub p2).nonneg else false

lemma QAlphaElem.toReal_add (x y : QAlphaElem) :
    (x.add y).toReal = x.toReal + y.toReal := by
  simp only [toReal, add]; push_cast; ring

lemma QAlphaElem.toReal_sub (x y : QAlphaElem) :
    (x.sub y).toReal = x.toReal - y.toReal := by
  simp only [toReal, sub]; push_cast; ring

lemma QAlphaElem.toReal_neg (x : QAlphaElem) :
    x.neg.toReal = -x.toReal := by
  simp only [toReal, neg]; push_cast; ring

lemma QAlphaElem.toReal_mul (x y : QAlphaElem) :
    (x.mul y).toReal = x.toReal * y.toReal := by
  let p1 : ZSqrt2 := ⟨x.a, x.b⟩
  let q1 : ZSqrt2 := ⟨x.c, x.d⟩
  let p2 : ZSqrt2 := ⟨y.a, y.b⟩
  let q2 : ZSqrt2 := ⟨y.c, y.d⟩
  have h1 : x.toReal = p1.toReal + q1.toReal * alpha := by
    simp only [toReal, ZSqrt2.toReal, p1, q1]
  have h2 : y.toReal = p2.toReal + q2.toReal * alpha := by
    simp only [toReal, ZSqrt2.toReal, p2, q2]
  have hmul : (x.mul y).toReal =
      ((p1.mul p2).add ((q1.mul q2).mul ⟨1, 1⟩)).toReal +
      ((p1.mul q2).add (q1.mul p2)).toReal * alpha := by
    simp only [toReal, mul, ZSqrt2.toReal, p1, q1, p2, q2]
  rw [hmul, h1, h2, ZSqrt2.toReal_add, ZSqrt2.toReal_add,
    ZSqrt2.toReal_mul, ZSqrt2.toReal_mul, ZSqrt2.toReal_mul,
    ZSqrt2.toReal_mul, ZSqrt2.toReal_mul]
  have h11 : (ZSqrt2.mk 1 1).toReal = alpha * alpha := by
    rw [alpha_mul_self]
    simp only [ZSqrt2.toReal]
    push_cast; ring
  rw [h11]
  ring

/-- Exact correctness of `QAlphaElem.nonneg`: `x.nonneg = true ↔ 0 ≤ x.toReal`. -/
theorem QAlphaElem.nonneg_iff (x : QAlphaElem) : x.nonneg = true ↔ 0 ≤ x.toReal := by
  let p : ZSqrt2 := ⟨x.a, x.b⟩
  let q : ZSqrt2 := ⟨x.c, x.d⟩
  have hx : x.toReal = p.toReal + q.toReal * alpha := by
    simp only [toReal, ZSqrt2.toReal, p, q]
  have h11 : (ZSqrt2.mk 1 1).toReal = alpha ^ 2 := by
    rw [alpha_sq]
    simp only [ZSqrt2.toReal]
    push_cast; ring
  have hα : 0 ≤ alpha := alpha_nonneg
  rw [hx]
  unfold nonneg
  change (if p.nonneg = true then
      if q.nonneg = true then true else ((p.mul p).sub ((q.mul q).mul ⟨1, 1⟩)).nonneg
    else
      if q.nonneg = true then (((q.mul q).mul ⟨1, 1⟩).sub (p.mul p)).nonneg else false) = true ↔
    0 ≤ p.toReal + q.toReal * alpha
  split_ifs with hp hq hq2
  · have hpR : 0 ≤ p.toReal := p.nonneg_iff.mp hp
    have hqR : 0 ≤ q.toReal := q.nonneg_iff.mp hq
    exact ⟨fun _ => by positivity, fun _ => rfl⟩
  · have hpR : 0 ≤ p.toReal := p.nonneg_iff.mp hp
    have hqR : q.toReal < 0 := lt_of_not_ge (fun h => hq (q.nonneg_iff.mpr h))
    rw [ZSqrt2.nonneg_iff, ZSqrt2.toReal_sub, ZSqrt2.toReal_mul, ZSqrt2.toReal_mul,
      ZSqrt2.toReal_mul, h11]
    constructor
    · intro hle
      have hsq : (-q.toReal * alpha) ^ 2 ≤ p.toReal ^ 2 := by nlinarith
      have hnq : 0 ≤ -q.toReal * alpha := by nlinarith
      have : -q.toReal * alpha ≤ p.toReal := by nlinarith
      linarith
    · intro hge
      have : -q.toReal * alpha ≤ p.toReal := by linarith
      have hnq : 0 ≤ -q.toReal * alpha := by nlinarith
      nlinarith
  · have hpR : p.toReal < 0 := lt_of_not_ge (fun h => hp (p.nonneg_iff.mpr h))
    have hqR : 0 ≤ q.toReal := q.nonneg_iff.mp hq2
    rw [ZSqrt2.nonneg_iff, ZSqrt2.toReal_sub, ZSqrt2.toReal_mul, ZSqrt2.toReal_mul,
      ZSqrt2.toReal_mul, h11]
    constructor
    · intro hle
      have hsq : (-p.toReal) ^ 2 ≤ (q.toReal * alpha) ^ 2 := by nlinarith
      have hqa : 0 ≤ q.toReal * alpha := by positivity
      have : -p.toReal ≤ q.toReal * alpha := by nlinarith
      linarith
    · intro hge
      have : -p.toReal ≤ q.toReal * alpha := by linarith
      nlinarith
  · have hpR : p.toReal < 0 := lt_of_not_ge (fun h => hp (p.nonneg_iff.mpr h))
    have hqR : q.toReal < 0 := lt_of_not_ge (fun h => hq2 (q.nonneg_iff.mpr h))
    constructor
    · intro h; cases h
    · intro h; nlinarith

/-- `2 cos θ₀ = 1 - √2 + α`. -/
def qAlphaC0 : QAlphaElem := ⟨1, -1, 1, 0⟩

/-- `2 sin θ₀ = 1 - α + √2·α`. -/
def qAlphaS0 : QAlphaElem := ⟨1, 0, -1, 1⟩

/-- Exact algebraic unit-circle identity `(2 cos θ₀)² + (2 sin θ₀)² = 4` by `rfl`. -/
theorem qAlpha_unit_circle_exact :
    (qAlphaC0.mul qAlphaC0).add (qAlphaS0.mul qAlphaS0) = ⟨4, 0, 0, 0⟩ := rfl

lemma qAlphaC0_nonneg : 0 ≤ qAlphaC0.toReal :=
  qAlphaC0.nonneg_iff.mp (by decide)

lemma qAlphaS0_nonneg : 0 ≤ qAlphaS0.toReal :=
  qAlphaS0.nonneg_iff.mp (by decide)

lemma qAlpha_cos_sin_sq :
    (qAlphaC0.toReal / 2) ^ 2 + (qAlphaS0.toReal / 2) ^ 2 = 1 := by
  have h : ((qAlphaC0.mul qAlphaC0).add (qAlphaS0.mul qAlphaS0)).toReal =
      (QAlphaElem.mk 4 0 0 0).toReal :=
    congrArg QAlphaElem.toReal qAlpha_unit_circle_exact
  rw [QAlphaElem.toReal_add, QAlphaElem.toReal_mul, QAlphaElem.toReal_mul] at h
  have h4 : (QAlphaElem.mk 4 0 0 0).toReal = 4 := by
    simp only [QAlphaElem.toReal]; norm_num
  rw [h4] at h
  nlinarith

/-- The exact rotation angle `θ₀ = arccos((1 - √2 + α) / 2)`. -/
noncomputable def theta0 : ℝ := Real.arccos (qAlphaC0.toReal / 2)

lemma cos_theta0 : Real.cos theta0 = qAlphaC0.toReal / 2 := by
  have hsq := qAlpha_cos_sin_sq
  have hlo : -1 ≤ qAlphaC0.toReal / 2 := by nlinarith [sq_nonneg (qAlphaC0.toReal / 2 + 1), sq_nonneg (qAlphaS0.toReal / 2)]
  have hhi : qAlphaC0.toReal / 2 ≤ 1 := by nlinarith [sq_nonneg (qAlphaC0.toReal / 2 - 1), sq_nonneg (qAlphaS0.toReal / 2)]
  exact Real.cos_arccos hlo hhi

lemma sin_theta0 : Real.sin theta0 = qAlphaS0.toReal / 2 := by
  have hsq := qAlpha_cos_sin_sq
  have hs0 : 0 ≤ qAlphaS0.toReal / 2 := by linarith [qAlphaS0_nonneg]
  unfold theta0
  rw [Real.sin_arccos, show 1 - (qAlphaC0.toReal / 2) ^ 2 = (qAlphaS0.toReal / 2) ^ 2 by linarith,
    Real.sqrt_sq hs0]

/-- A unit square with quarter-integer `ℤ[√2, α]` center `(x / 4, y / 4)`
and angle `0°` (`rot = false`) or `θ₀` (`rot = true`). -/
structure QAlphaSquare where
  x : QAlphaElem
  y : QAlphaElem
  rot : Bool
  deriving DecidableEq, Repr

/-- Half-width along `(1, 0)` and `(0, 1)` scaled by 4: `2` for `0°`, `c0 + s0 = 2 - √2 + √2·α` for `θ₀`. -/
def QAlphaSquare.hAxis (rot : Bool) : QAlphaElem :=
  if rot then ⟨2, -1, 0, 1⟩ else ⟨2, 0, 0, 0⟩

/-- Half-width along `(cos θ₀, sin θ₀)` and `(-sin θ₀, cos θ₀)` scaled by 8:
`2(c0 + s0) = 4 - 2√2 + 2√2·α` for `0°`, `4` for `θ₀`. -/
def QAlphaSquare.hRot (rot : Bool) : QAlphaElem :=
  if rot then ⟨4, 0, 0, 0⟩ else ⟨4, -2, 0, 2⟩

/-- Left x-edge scaled by 4. -/
def QAlphaSquare.xLo (sq : QAlphaSquare) : QAlphaElem :=
  sq.x.sub (QAlphaSquare.hAxis sq.rot)

/-- Right x-edge scaled by 4. -/
def QAlphaSquare.xHi (sq : QAlphaSquare) : QAlphaElem :=
  sq.x.add (QAlphaSquare.hAxis sq.rot)

/-- Check containment of a `QAlphaSquare` in `[0, L4 / 4]²`. -/
def checkQAlphaSquare (L4 : QAlphaElem) (sq : QAlphaSquare) : Bool :=
  let h := QAlphaSquare.hAxis sq.rot
  (sq.x.sub h).nonneg &&
  (L4.sub (sq.x.add h)).nonneg &&
  (sq.y.sub h).nonneg &&
  (L4.sub (sq.y.add h)).nonneg

/-- Sort order on left x-edge. -/
def qAlphaLe (a b : QAlphaSquare) : Bool :=
  (b.xLo.sub a.xLo).nonneg

/-- Early-stop predicate: `a`'s right x-edge ≤ `b`'s left x-edge. -/
def qAlphaStop (a b : QAlphaSquare) : Bool :=
  (b.xLo.sub a.xHi).nonneg

/-- Exact 4-axis SAT check along `(1, 0)`, `(0, 1)`, `(cos θ₀, sin θ₀)`, and `(-sin θ₀, cos θ₀)`. -/
def qAlphaPairCheck (a b : QAlphaSquare) : Bool :=
  let dx := b.x.sub a.x
  let dy := b.y.sub a.y
  let sumA := (QAlphaSquare.hAxis a.rot).add (QAlphaSquare.hAxis b.rot)
  let sumR := (QAlphaSquare.hRot a.rot).add (QAlphaSquare.hRot b.rot)
  let pRot1 := (dx.mul qAlphaC0).add (dy.mul qAlphaS0)
  let pRot2 := (dy.mul qAlphaC0).sub (dx.mul qAlphaS0)
  (dx.sub sumA).nonneg || (dx.neg.sub sumA).nonneg ||
  (dy.sub sumA).nonneg || (dy.neg.sub sumA).nonneg ||
  (pRot1.sub sumR).nonneg || (pRot1.neg.sub sumR).nonneg ||
  (pRot2.sub sumR).nonneg || (pRot2.neg.sub sumR).nonneg

/-- Full decidable verifier for `{0°, θ₀}` packings in `(1/4) ℤ[√2, α]`. -/
def checkQAlphaPacking (L4 : QAlphaElem) (squares : List QAlphaSquare) : Bool :=
  squares.all (checkQAlphaSquare L4) &&
  isSortedBy qAlphaLe squares &&
  sweepPairs qAlphaStop qAlphaPairCheck squares

/-- Real unit square realizing a `QAlphaSquare`. -/
noncomputable def QAlphaSquare.toUnitSquare (sq : QAlphaSquare) : UnitSquare :=
  ⟨sq.x.toReal / 4, sq.y.toReal / 4, if sq.rot then theta0 else 0⟩

private lemma qAlpha_hAxis_eq : (QAlphaElem.mk 2 (-1) 0 1).toReal =
    qAlphaC0.toReal + qAlphaS0.toReal := by
  simp only [QAlphaElem.toReal, qAlphaC0, qAlphaS0]
  push_cast; ring

private lemma qAlpha_hRot_eq : (QAlphaElem.mk 4 (-2) 0 2).toReal =
    2 * (qAlphaC0.toReal + qAlphaS0.toReal) := by
  simp only [QAlphaElem.toReal, qAlphaC0, qAlphaS0]
  push_cast; ring

private lemma qAlpha_proj_x (sq : QAlphaSquare) :
    sq.toUnitSquare.projHalfWidth 1 0 = (QAlphaSquare.hAxis sq.rot).toReal / 4 := by
  have hc0 : 0 ≤ qAlphaC0.toReal / 2 := by linarith [qAlphaC0_nonneg]
  have hs0 : 0 ≤ qAlphaS0.toReal / 2 := by linarith [qAlphaS0_nonneg]
  cases h : sq.rot
  · simp only [UnitSquare.projHalfWidth, QAlphaSquare.toUnitSquare, UnitSquare.cos,
      UnitSquare.sin, QAlphaSquare.hAxis, QAlphaElem.toReal, h, Bool.false_eq_true, ↓reduceIte,
      Real.cos_zero, Real.sin_zero]
    norm_num
  · simp only [UnitSquare.projHalfWidth, QAlphaSquare.toUnitSquare, UnitSquare.cos,
      UnitSquare.sin, QAlphaSquare.hAxis, h, ↓reduceIte, cos_theta0, sin_theta0, qAlpha_hAxis_eq]
    rw [show 1 * (qAlphaC0.toReal / 2) + 0 * (qAlphaS0.toReal / 2) = qAlphaC0.toReal / 2 by ring,
      show -(1 : ℝ) * (qAlphaS0.toReal / 2) + 0 * (qAlphaC0.toReal / 2) =
        -(qAlphaS0.toReal / 2) by ring,
      abs_neg, abs_of_nonneg hc0, abs_of_nonneg hs0]
    ring

private lemma qAlpha_proj_y (sq : QAlphaSquare) :
    sq.toUnitSquare.projHalfWidth 0 1 = (QAlphaSquare.hAxis sq.rot).toReal / 4 := by
  have hc0 : 0 ≤ qAlphaC0.toReal / 2 := by linarith [qAlphaC0_nonneg]
  have hs0 : 0 ≤ qAlphaS0.toReal / 2 := by linarith [qAlphaS0_nonneg]
  cases h : sq.rot
  · simp only [UnitSquare.projHalfWidth, QAlphaSquare.toUnitSquare, UnitSquare.cos,
      UnitSquare.sin, QAlphaSquare.hAxis, QAlphaElem.toReal, h, Bool.false_eq_true, ↓reduceIte,
      Real.cos_zero, Real.sin_zero]
    norm_num
  · simp only [UnitSquare.projHalfWidth, QAlphaSquare.toUnitSquare, UnitSquare.cos,
      UnitSquare.sin, QAlphaSquare.hAxis, h, ↓reduceIte, cos_theta0, sin_theta0, qAlpha_hAxis_eq]
    rw [show 0 * (qAlphaC0.toReal / 2) + 1 * (qAlphaS0.toReal / 2) = qAlphaS0.toReal / 2 by ring,
      show -(0 : ℝ) * (qAlphaS0.toReal / 2) + 1 * (qAlphaC0.toReal / 2) =
        qAlphaC0.toReal / 2 by ring,
      abs_of_nonneg hc0, abs_of_nonneg hs0]
    ring

private lemma qAlpha_proj_rot1 (sq : QAlphaSquare) :
    sq.toUnitSquare.projHalfWidth (qAlphaC0.toReal / 2) (qAlphaS0.toReal / 2) =
      (QAlphaSquare.hRot sq.rot).toReal / 8 := by
  have hc0 : 0 ≤ qAlphaC0.toReal / 2 := by linarith [qAlphaC0_nonneg]
  have hs0 : 0 ≤ qAlphaS0.toReal / 2 := by linarith [qAlphaS0_nonneg]
  cases h : sq.rot
  · simp only [UnitSquare.projHalfWidth, QAlphaSquare.toUnitSquare, UnitSquare.cos,
      UnitSquare.sin, QAlphaSquare.hRot, h, Bool.false_eq_true, ↓reduceIte,
      Real.cos_zero, Real.sin_zero, qAlpha_hRot_eq]
    rw [show qAlphaC0.toReal / 2 * 1 + qAlphaS0.toReal / 2 * 0 = qAlphaC0.toReal / 2 by ring,
      show -(qAlphaC0.toReal / 2) * 0 + qAlphaS0.toReal / 2 * 1 = qAlphaS0.toReal / 2 by ring,
      abs_of_nonneg hc0, abs_of_nonneg hs0]
    ring
  · simp only [UnitSquare.projHalfWidth, QAlphaSquare.toUnitSquare, UnitSquare.cos,
      UnitSquare.sin, QAlphaSquare.hRot, h, ↓reduceIte, cos_theta0, sin_theta0]
    have h1 : qAlphaC0.toReal / 2 * (qAlphaC0.toReal / 2) +
        qAlphaS0.toReal / 2 * (qAlphaS0.toReal / 2) = 1 := by
      have := qAlpha_cos_sin_sq; linarith
    have h2 : -(qAlphaC0.toReal / 2) * (qAlphaS0.toReal / 2) +
        qAlphaS0.toReal / 2 * (qAlphaC0.toReal / 2) = 0 := by ring
    rw [h1, h2]
    simp only [QAlphaElem.toReal]
    norm_num

private lemma qAlpha_proj_rot2 (sq : QAlphaSquare) :
    sq.toUnitSquare.projHalfWidth (-(qAlphaS0.toReal / 2)) (qAlphaC0.toReal / 2) =
      (QAlphaSquare.hRot sq.rot).toReal / 8 := by
  have hc0 : 0 ≤ qAlphaC0.toReal / 2 := by linarith [qAlphaC0_nonneg]
  have hs0 : 0 ≤ qAlphaS0.toReal / 2 := by linarith [qAlphaS0_nonneg]
  cases h : sq.rot
  · simp only [UnitSquare.projHalfWidth, QAlphaSquare.toUnitSquare, UnitSquare.cos,
      UnitSquare.sin, QAlphaSquare.hRot, h, Bool.false_eq_true, ↓reduceIte,
      Real.cos_zero, Real.sin_zero, qAlpha_hRot_eq]
    rw [show -(qAlphaS0.toReal / 2) * 1 + qAlphaC0.toReal / 2 * 0 = -(qAlphaS0.toReal / 2) by ring,
      show -(-(qAlphaS0.toReal / 2)) * 0 + qAlphaC0.toReal / 2 * 1 = qAlphaC0.toReal / 2 by ring,
      abs_neg, abs_of_nonneg hc0, abs_of_nonneg hs0]
    ring
  · simp only [UnitSquare.projHalfWidth, QAlphaSquare.toUnitSquare, UnitSquare.cos,
      UnitSquare.sin, QAlphaSquare.hRot, h, ↓reduceIte, cos_theta0, sin_theta0]
    have h1 : -(qAlphaS0.toReal / 2) * (qAlphaC0.toReal / 2) +
        qAlphaC0.toReal / 2 * (qAlphaS0.toReal / 2) = 0 := by ring
    have h2 : -(-(qAlphaS0.toReal / 2)) * (qAlphaS0.toReal / 2) +
        qAlphaC0.toReal / 2 * (qAlphaC0.toReal / 2) = 1 := by
      have := qAlpha_cos_sin_sq; linarith
    rw [h1, h2]
    simp only [QAlphaElem.toReal]
    norm_num

private lemma qAlpha_dir1 : qAlphaC0.toReal / 2 ≠ 0 ∨ qAlphaS0.toReal / 2 ≠ 0 := by
  by_contra h
  push Not at h
  have hsq := qAlpha_cos_sin_sq
  rw [h.1, h.2] at hsq
  norm_num at hsq

private lemma qAlpha_dir2 : -(qAlphaS0.toReal / 2) ≠ 0 ∨ qAlphaC0.toReal / 2 ≠ 0 := by
  rcases qAlpha_dir1 with h | h
  · exact Or.inr h
  · exact Or.inl (neg_ne_zero.mpr h)

private lemma checkQAlphaSquare_sound {L4 : QAlphaElem} {sq : QAlphaSquare}
    (h : checkQAlphaSquare L4 sq = true) :
    ContainedIn sq.toUnitSquare (L4.toReal / 4) := by
  simp only [checkQAlphaSquare, Bool.and_eq_true, QAlphaElem.nonneg_iff,
    QAlphaElem.toReal_sub, QAlphaElem.toReal_add] at h
  rcases h with ⟨⟨⟨hxLo, hxHi⟩, hyLo⟩, hyHi⟩
  have hhalf : (|sq.toUnitSquare.cos| + |sq.toUnitSquare.sin|) / 2 =
      (QAlphaSquare.hAxis sq.rot).toReal / 4 := by
    have hpx := qAlpha_proj_x sq
    simp only [UnitSquare.projHalfWidth, one_mul, zero_mul, add_zero, neg_mul, abs_neg] at hpx
    exact hpx
  rw [containedIn_iff_center, hhalf]
  change (QAlphaSquare.hAxis sq.rot).toReal / 4 ≤ sq.x.toReal / 4 ∧
    sq.x.toReal / 4 ≤ L4.toReal / 4 - (QAlphaSquare.hAxis sq.rot).toReal / 4 ∧
    (QAlphaSquare.hAxis sq.rot).toReal / 4 ≤ sq.y.toReal / 4 ∧
    sq.y.toReal / 4 ≤ L4.toReal / 4 - (QAlphaSquare.hAxis sq.rot).toReal / 4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma qAlphaStop_sound {a b : QAlphaSquare} (h : qAlphaStop a b = true) :
    InteriorDisjoint a.toUnitSquare b.toUnitSquare := by
  simp only [qAlphaStop, QAlphaSquare.xLo, QAlphaSquare.xHi, QAlphaElem.nonneg_iff,
    QAlphaElem.toReal_sub, QAlphaElem.toReal_add] at h
  apply interiorDisjoint_of_sat a.toUnitSquare b.toUnitSquare 1 0 (Or.inl one_ne_zero)
  rw [qAlpha_proj_x, qAlpha_proj_x]
  have hdx : (b.toUnitSquare.cx - a.toUnitSquare.cx) * 1 +
      (b.toUnitSquare.cy - a.toUnitSquare.cy) * 0 = (b.x.toReal - a.x.toReal) / 4 := by
    simp only [QAlphaSquare.toUnitSquare]; ring
  rw [hdx]
  exact le_trans (by linarith) (le_abs_self _)

private lemma qAlphaPairCheck_sound {a b : QAlphaSquare} (h : qAlphaPairCheck a b = true) :
    InteriorDisjoint a.toUnitSquare b.toUnitSquare := by
  simp only [qAlphaPairCheck, Bool.or_eq_true, QAlphaElem.nonneg_iff,
    QAlphaElem.toReal_sub, QAlphaElem.toReal_add, QAlphaElem.toReal_neg,
    QAlphaElem.toReal_mul] at h
  have hcx : b.toUnitSquare.cx - a.toUnitSquare.cx = (b.x.toReal - a.x.toReal) / 4 := by
    simp only [QAlphaSquare.toUnitSquare]; ring
  have hcy : b.toUnitSquare.cy - a.toUnitSquare.cy = (b.y.toReal - a.y.toReal) / 4 := by
    simp only [QAlphaSquare.toUnitSquare]; ring
  rcases h with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
  · apply interiorDisjoint_of_sat _ _ 1 0 (Or.inl one_ne_zero)
    rw [qAlpha_proj_x, qAlpha_proj_x, hcx, hcy]
    exact le_trans (by linarith) (le_abs_self _)
  · apply interiorDisjoint_of_sat _ _ 1 0 (Or.inl one_ne_zero)
    rw [qAlpha_proj_x, qAlpha_proj_x, hcx, hcy]
    exact le_trans (by linarith) (neg_le_abs _)
  · apply interiorDisjoint_of_sat _ _ 0 1 (Or.inr one_ne_zero)
    rw [qAlpha_proj_y, qAlpha_proj_y, hcx, hcy]
    exact le_trans (by linarith) (le_abs_self _)
  · apply interiorDisjoint_of_sat _ _ 0 1 (Or.inr one_ne_zero)
    rw [qAlpha_proj_y, qAlpha_proj_y, hcx, hcy]
    exact le_trans (by linarith) (neg_le_abs _)
  · apply interiorDisjoint_of_sat _ _ (qAlphaC0.toReal / 2) (qAlphaS0.toReal / 2) qAlpha_dir1
    rw [qAlpha_proj_rot1, qAlpha_proj_rot1, hcx, hcy]
    have hp : (b.x.toReal - a.x.toReal) / 4 * (qAlphaC0.toReal / 2) +
        (b.y.toReal - a.y.toReal) / 4 * (qAlphaS0.toReal / 2) =
        ((b.x.toReal - a.x.toReal) * qAlphaC0.toReal +
          (b.y.toReal - a.y.toReal) * qAlphaS0.toReal) / 8 := by ring
    rw [hp]
    exact le_trans (by linarith) (le_abs_self _)
  · apply interiorDisjoint_of_sat _ _ (qAlphaC0.toReal / 2) (qAlphaS0.toReal / 2) qAlpha_dir1
    rw [qAlpha_proj_rot1, qAlpha_proj_rot1, hcx, hcy]
    have hp : (b.x.toReal - a.x.toReal) / 4 * (qAlphaC0.toReal / 2) +
        (b.y.toReal - a.y.toReal) / 4 * (qAlphaS0.toReal / 2) =
        ((b.x.toReal - a.x.toReal) * qAlphaC0.toReal +
          (b.y.toReal - a.y.toReal) * qAlphaS0.toReal) / 8 := by ring
    rw [hp]
    exact le_trans (by linarith) (neg_le_abs _)
  · apply interiorDisjoint_of_sat _ _ (-(qAlphaS0.toReal / 2)) (qAlphaC0.toReal / 2) qAlpha_dir2
    rw [qAlpha_proj_rot2, qAlpha_proj_rot2, hcx, hcy]
    have hp : (b.x.toReal - a.x.toReal) / 4 * -(qAlphaS0.toReal / 2) +
        (b.y.toReal - a.y.toReal) / 4 * (qAlphaC0.toReal / 2) =
        ((b.y.toReal - a.y.toReal) * qAlphaC0.toReal -
          (b.x.toReal - a.x.toReal) * qAlphaS0.toReal) / 8 := by ring
    rw [hp]
    exact le_trans (by linarith) (le_abs_self _)
  · apply interiorDisjoint_of_sat _ _ (-(qAlphaS0.toReal / 2)) (qAlphaC0.toReal / 2) qAlpha_dir2
    rw [qAlpha_proj_rot2, qAlpha_proj_rot2, hcx, hcy]
    have hp : (b.x.toReal - a.x.toReal) / 4 * -(qAlphaS0.toReal / 2) +
        (b.y.toReal - a.y.toReal) / 4 * (qAlphaC0.toReal / 2) =
        ((b.y.toReal - a.y.toReal) * qAlphaC0.toReal -
          (b.x.toReal - a.x.toReal) * qAlphaS0.toReal) / 8 := by ring
    rw [hp]
    exact le_trans (by linarith) (neg_le_abs _)

/-- Soundness of `checkQAlphaPacking`: if the decidable check returns `true`, there exists a valid
packing of `squares.length` unit squares in `[0, L4.toReal / 4]²`. -/
theorem checkQAlphaPacking_sound (L4 : QAlphaElem) (squares : List QAlphaSquare)
    (h : checkQAlphaPacking L4 squares = true) :
    ValidPacking squares.length (L4.toReal / 4) := by
  simp only [checkQAlphaPacking, Bool.and_eq_true] at h
  rcases h with ⟨⟨hall, hsort⟩, hsweep⟩
  rw [List.all_eq_true] at hall
  have hpair : ∀ i j : Nat, (hij : i < j) → (hj : j < squares.length) →
      InteriorDisjoint squares[i].toUnitSquare squares[j].toUnitSquare := by
    apply sweepPairs_sound
      (le := qAlphaLe) (stop := qAlphaStop) (pairCheck := qAlphaPairCheck)
      (pairProp := fun a b => InteriorDisjoint a.toUnitSquare b.toUnitSquare)
    · intro a b c hab hbc
      simp only [qAlphaLe, QAlphaElem.nonneg_iff, QAlphaElem.toReal_sub] at hab hbc ⊢
      linarith
    · intro a b c hstop hle
      simp only [qAlphaStop, qAlphaLe, QAlphaElem.nonneg_iff, QAlphaElem.toReal_sub] at hstop hle ⊢
      linarith
    · intro a b hstop
      exact qAlphaStop_sound hstop
    · intro a b hchk
      exact qAlphaPairCheck_sound hchk
    · exact hsort
    · exact hsweep
  refine ⟨fun i => squares[i].toUnitSquare, ?_, ?_⟩
  · intro i
    exact checkQAlphaSquare_sound (hall squares[i] (List.getElem_mem i.isLt))
  · intro i j hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hpair i.val j.val hlt j.isLt
    · exact interiorDisjoint_symm (hpair j.val i.val hgt i.isLt)

end Squares.Upper
