import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Geometry of Unit Square Packings

Core definitions and geometric lemmas for packing congruent unit squares into an
axis-aligned square container `[0, L]²`:

* `UnitSquare`: a unit square specified by center `(cx, cy)` and rotation angle `theta`.
* `closedSquare`, `openSquare`, `container`: point-set semantics in `ℝ × ℝ`.
* `ContainedIn`, `InteriorDisjoint`, `ValidPacking`, `NoPacking`.
* `containedIn_iff_center`: containment iff the center lies within `[h, L - h]²`.
* `unitSquare_of_unit_vec`: lifting any unit vector `(c, s)` with `c² + s² = 1` to a `UnitSquare`.
* `interiorDisjoint_of_sat`: non-strict Separating Axis Theorem for open unit squares.
-/

namespace Squares

/-- A unit square in `ℝ²` specified by its center `(cx, cy)` and rotation angle `theta` (radians). -/
structure UnitSquare where
  cx : ℝ
  cy : ℝ
  theta : ℝ

/-- Cosine of the square's rotation angle. -/
noncomputable def UnitSquare.cos (s : UnitSquare) : ℝ := Real.cos s.theta

/-- Sine of the square's rotation angle. -/
noncomputable def UnitSquare.sin (s : UnitSquare) : ℝ := Real.sin s.theta

/-- First local coordinate of `p` in the rotated frame of `s`. -/
noncomputable def UnitSquare.localX (s : UnitSquare) (p : ℝ × ℝ) : ℝ :=
  (p.1 - s.cx) * s.cos + (p.2 - s.cy) * s.sin

/-- Second local coordinate of `p` in the rotated frame of `s`. -/
noncomputable def UnitSquare.localY (s : UnitSquare) (p : ℝ × ℝ) : ℝ :=
  -(p.1 - s.cx) * s.sin + (p.2 - s.cy) * s.cos

/-- Half-width of the axis-aligned bounding box of `s`. -/
noncomputable def UnitSquare.halfExtent (s : UnitSquare) : ℝ :=
  (|s.cos| + |s.sin|) / 2

/-- Half-width of the orthogonal projection of `s` onto direction `(ux, uy)`. -/
noncomputable def UnitSquare.projHalfWidth (s : UnitSquare) (ux uy : ℝ) : ℝ :=
  (|ux * s.cos + uy * s.sin| + |-ux * s.sin + uy * s.cos|) / 2

/-- Closed unit square `[-1/2, 1/2]²` rotated by `s.theta` and translated to `(s.cx, s.cy)`. -/
def closedSquare (s : UnitSquare) : Set (ℝ × ℝ) :=
  {p | |s.localX p| ≤ 1 / 2 ∧ |s.localY p| ≤ 1 / 2}

/-- Open interior `(-1/2, 1/2)²` rotated by `s.theta` and translated to `(s.cx, s.cy)`. -/
def openSquare (s : UnitSquare) : Set (ℝ × ℝ) :=
  {p | |s.localX p| < 1 / 2 ∧ |s.localY p| < 1 / 2}

/-- The closed square container `[0, L] × [0, L]`. -/
def container (L : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2 ∧ p.2 ≤ L}

/-- A unit square is contained in `[0, L]²` if its closed region is a subset of `container L`. -/
def ContainedIn (s : UnitSquare) (L : ℝ) : Prop :=
  closedSquare s ⊆ container L

/-- Two unit squares are interior-disjoint if their open interiors are disjoint. -/
def InteriorDisjoint (s₁ s₂ : UnitSquare) : Prop :=
  Disjoint (openSquare s₁) (openSquare s₂)

/-- There exists a valid packing of `n` interior-disjoint unit squares in `[0, L]²`. -/
def ValidPacking (n : ℕ) (L : ℝ) : Prop :=
  ∃ f : Fin n → UnitSquare,
    (∀ i, ContainedIn (f i) L) ∧
    (∀ i j, i ≠ j → InteriorDisjoint (f i) (f j))

/-- No valid packing of `n` unit squares fits in `[0, L]²`. -/
def NoPacking (n : ℕ) (L : ℝ) : Prop :=
  ¬ ValidPacking n L

lemma UnitSquare.cos_sq_add_sin_sq (s : UnitSquare) : s.cos ^ 2 + s.sin ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq s.theta

/-- Map local coordinates `(u, v)` back into world coordinates of `s`. -/
noncomputable def UnitSquare.worldPoint (s : UnitSquare) (u v : ℝ) : ℝ × ℝ :=
  (s.cx + u * s.cos - v * s.sin, s.cy + u * s.sin + v * s.cos)

lemma UnitSquare.localX_worldPoint (s : UnitSquare) (u v : ℝ) :
    s.localX (s.worldPoint u v) = u := by
  unfold localX worldPoint
  have h := s.cos_sq_add_sin_sq
  calc
    (s.cx + u * s.cos - v * s.sin - s.cx) * s.cos +
        (s.cy + u * s.sin + v * s.cos - s.cy) * s.sin
      = u * (s.cos ^ 2 + s.sin ^ 2) := by ring
    _ = u := by rw [h, mul_one]

lemma UnitSquare.localY_worldPoint (s : UnitSquare) (u v : ℝ) :
    s.localY (s.worldPoint u v) = v := by
  unfold localY worldPoint
  have h := s.cos_sq_add_sin_sq
  calc
    -(s.cx + u * s.cos - v * s.sin - s.cx) * s.sin +
        (s.cy + u * s.sin + v * s.cos - s.cy) * s.cos
      = v * (s.cos ^ 2 + s.sin ^ 2) := by ring
    _ = v := by rw [h, mul_one]

lemma UnitSquare.world_sub_cx (s : UnitSquare) (p : ℝ × ℝ) :
    p.1 - s.cx = s.localX p * s.cos - s.localY p * s.sin := by
  unfold localX localY
  have h := s.cos_sq_add_sin_sq
  calc
    p.1 - s.cx = (p.1 - s.cx) * (s.cos ^ 2 + s.sin ^ 2) := by rw [h, mul_one]
    _ = ((p.1 - s.cx) * s.cos + (p.2 - s.cy) * s.sin) * s.cos -
        (-(p.1 - s.cx) * s.sin + (p.2 - s.cy) * s.cos) * s.sin := by ring

lemma UnitSquare.world_sub_cy (s : UnitSquare) (p : ℝ × ℝ) :
    p.2 - s.cy = s.localX p * s.sin + s.localY p * s.cos := by
  unfold localX localY
  have h := s.cos_sq_add_sin_sq
  calc
    p.2 - s.cy = (p.2 - s.cy) * (s.cos ^ 2 + s.sin ^ 2) := by rw [h, mul_one]
    _ = ((p.1 - s.cx) * s.cos + (p.2 - s.cy) * s.sin) * s.sin +
        (-(p.1 - s.cx) * s.sin + (p.2 - s.cy) * s.cos) * s.cos := by ring

private lemma sign_half_mul (x : ℝ) :
    (if 0 ≤ x then (1 / 2 : ℝ) else -(1 / 2)) * x = |x| / 2 := by
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (not_le.mp h)]; ring

private lemma abs_sign_half (x : ℝ) :
    |if 0 ≤ x then (1 / 2 : ℝ) else -(1 / 2)| = 1 / 2 := by
  split_ifs <;> norm_num

/-- A unit square is contained in `[0, L]²` if and only if its center lies in `[h, L - h]²`,
where `h = (|cos θ| + |sin θ|) / 2`. -/
theorem containedIn_iff_center (s : UnitSquare) (L : ℝ) :
    ContainedIn s L ↔
      (|s.cos| + |s.sin|) / 2 ≤ s.cx ∧
      s.cx ≤ L - (|s.cos| + |s.sin|) / 2 ∧
      (|s.cos| + |s.sin|) / 2 ≤ s.cy ∧
      s.cy ≤ L - (|s.cos| + |s.sin|) / 2 := by
  constructor
  · intro hsub
    let u₁ : ℝ := if 0 ≤ s.cos then (1 / 2 : ℝ) else -(1 / 2)
    let v₁ : ℝ := if 0 ≤ s.sin then (1 / 2 : ℝ) else -(1 / 2)
    have hu₁ : |u₁| = 1 / 2 := abs_sign_half s.cos
    have hv₁ : |v₁| = 1 / 2 := abs_sign_half s.sin
    have hu₁_mul : u₁ * s.cos = |s.cos| / 2 := sign_half_mul s.cos
    have hv₁_mul : v₁ * s.sin = |s.sin| / 2 := sign_half_mul s.sin
    have hu₂_mul : v₁ * s.cos = if 0 ≤ s.sin then s.cos / 2 else -(s.cos / 2) := by
      dsimp only [v₁]; split_ifs <;> ring
    -- Leftmost corner: (-u₁, v₁) gives x = cx - (|cos| + |sin|)/2
    have hLeftMem : s.worldPoint (-u₁) v₁ ∈ closedSquare s := by
      simp only [closedSquare, Set.mem_ofPred_eq, s.localX_worldPoint, s.localY_worldPoint,
        abs_neg, hu₁, hv₁, le_refl, and_self]
    have hLeft := (hsub hLeftMem).1
    simp only [UnitSquare.worldPoint] at hLeft
    have hxLo : (|s.cos| + |s.sin|) / 2 ≤ s.cx := by linarith
    -- Rightmost corner: (u₁, -v₁) gives x = cx + (|cos| + |sin|)/2
    have hRightMem : s.worldPoint u₁ (-v₁) ∈ closedSquare s := by
      simp only [closedSquare, Set.mem_ofPred_eq, s.localX_worldPoint, s.localY_worldPoint,
        abs_neg, hu₁, hv₁, le_refl, and_self]
    have hRight := (hsub hRightMem).2.1
    simp only [UnitSquare.worldPoint] at hRight
    have hxHi : s.cx ≤ L - (|s.cos| + |s.sin|) / 2 := by linarith
    -- Bottommost corner: (-v₁, -u₁) gives y = cy - (|sin| + |cos|)/2
    have hBotMem : s.worldPoint (-v₁) (-u₁) ∈ closedSquare s := by
      simp only [closedSquare, Set.mem_ofPred_eq, s.localX_worldPoint, s.localY_worldPoint,
        abs_neg, hu₁, hv₁, le_refl, and_self]
    have hBot := (hsub hBotMem).2.2.1
    simp only [UnitSquare.worldPoint] at hBot
    have hyLo : (|s.cos| + |s.sin|) / 2 ≤ s.cy := by linarith
    -- Topmost corner: (v₁, u₁) gives y = cy + (|sin| + |cos|)/2
    have hTopMem : s.worldPoint v₁ u₁ ∈ closedSquare s := by
      simp only [closedSquare, Set.mem_ofPred_eq, s.localX_worldPoint, s.localY_worldPoint,
        hu₁, hv₁, le_refl, and_self]
    have hTop := (hsub hTopMem).2.2.2
    simp only [UnitSquare.worldPoint] at hTop
    have hyHi : s.cy ≤ L - (|s.cos| + |s.sin|) / 2 := by linarith
    exact ⟨hxLo, hxHi, hyLo, hyHi⟩
  · rintro ⟨hxLo, hxHi, hyLo, hyHi⟩ p ⟨hu, hv⟩
    have hdx : |p.1 - s.cx| ≤ (|s.cos| + |s.sin|) / 2 := by
      rw [s.world_sub_cx p]
      calc
        |s.localX p * s.cos - s.localY p * s.sin|
          ≤ |s.localX p * s.cos| + |s.localY p * s.sin| := abs_sub _ _
        _ = |s.localX p| * |s.cos| + |s.localY p| * |s.sin| := by rw [abs_mul, abs_mul]
        _ ≤ (1 / 2) * |s.cos| + (1 / 2) * |s.sin| := by
            gcongr
        _ = (|s.cos| + |s.sin|) / 2 := by ring
    have hdy : |p.2 - s.cy| ≤ (|s.cos| + |s.sin|) / 2 := by
      rw [s.world_sub_cy p]
      calc
        |s.localX p * s.sin + s.localY p * s.cos|
          ≤ |s.localX p * s.sin| + |s.localY p * s.cos| := abs_add_le _ _
        _ = |s.localX p| * |s.sin| + |s.localY p| * |s.cos| := by rw [abs_mul, abs_mul]
        _ ≤ (1 / 2) * |s.sin| + (1 / 2) * |s.cos| := by
            gcongr
        _ = (|s.cos| + |s.sin|) / 2 := by ring
    rw [abs_le] at hdx hdy
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Any unit vector `(c, s)` with `c² + s² = 1` lifts to a `UnitSquare` at center `(cx, cy)`
with `cos = c` and `sin = s`. -/
theorem unitSquare_of_unit_vec (cx cy c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ sq : UnitSquare, sq.cx = cx ∧ sq.cy = cy ∧ sq.cos = c ∧ sq.sin = s := by
  have hc_sq : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have hc_lo : -1 ≤ c := by nlinarith [sq_nonneg (c + 1)]
  have hc_hi : c ≤ 1 := by nlinarith [sq_nonneg (c - 1)]
  have hs_sq : 1 - c ^ 2 = s ^ 2 := by linarith
  by_cases hs : 0 ≤ s
  · refine ⟨⟨cx, cy, Real.arccos c⟩, rfl, rfl, ?_, ?_⟩
    · exact Real.cos_arccos hc_lo hc_hi
    · change Real.sin (Real.arccos c) = s
      rw [Real.sin_arccos, hs_sq, Real.sqrt_sq hs]
  · refine ⟨⟨cx, cy, -Real.arccos c⟩, rfl, rfl, ?_, ?_⟩
    · change Real.cos (-Real.arccos c) = c
      rw [Real.cos_neg, Real.cos_arccos hc_lo hc_hi]
    · change Real.sin (-Real.arccos c) = s
      have hs_neg : 0 ≤ -s := by linarith
      rw [Real.sin_neg, Real.sin_arccos, hs_sq, show s ^ 2 = (-s) ^ 2 by ring,
        Real.sqrt_sq hs_neg]
      ring

lemma interiorDisjoint_symm {s₁ s₂ : UnitSquare} (h : InteriorDisjoint s₁ s₂) :
    InteriorDisjoint s₂ s₁ :=
  h.symm

private lemma openSquare_proj_lt (s : UnitSquare) {ux uy : ℝ} (hdir : ux ≠ 0 ∨ uy ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ openSquare s) :
    |(p.1 - s.cx) * ux + (p.2 - s.cy) * uy| < s.projHalfWidth ux uy := by
  set a : ℝ := ux * s.cos + uy * s.sin
  set b : ℝ := -ux * s.sin + uy * s.cos
  have hproj : (p.1 - s.cx) * ux + (p.2 - s.cy) * uy = s.localX p * a + s.localY p * b := by
    rw [s.world_sub_cx p, s.world_sub_cy p]
    dsimp only [a, b]
    ring
  have hab_sq : a ^ 2 + b ^ 2 = ux ^ 2 + uy ^ 2 := by
    have hcs := s.cos_sq_add_sin_sq
    dsimp only [a, b]
    calc
      (ux * s.cos + uy * s.sin) ^ 2 + (-ux * s.sin + uy * s.cos) ^ 2
        = (ux ^ 2 + uy ^ 2) * (s.cos ^ 2 + s.sin ^ 2) := by ring
      _ = ux ^ 2 + uy ^ 2 := by rw [hcs, mul_one]
  have hpos : 0 < ux ^ 2 + uy ^ 2 := by
    rcases hdir with hx | hy
    · positivity
    · positivity
  have hab_pos : 0 < |a| ∨ 0 < |b| := by
    by_contra h
    push Not at h
    have ha0 : a = 0 := abs_eq_zero.mp (le_antisymm h.1 (abs_nonneg a))
    have hb0 : b = 0 := abs_eq_zero.mp (le_antisymm h.2 (abs_nonneg b))
    rw [ha0, hb0] at hab_sq
    linarith
  have htri : |s.localX p * a + s.localY p * b| ≤ |s.localX p| * |a| + |s.localY p| * |b| := by
    calc
      |s.localX p * a + s.localY p * b|
        ≤ |s.localX p * a| + |s.localY p * b| := abs_add_le _ _
      _ = |s.localX p| * |a| + |s.localY p| * |b| := by rw [abs_mul, abs_mul]
  have hstrict : |s.localX p| * |a| + |s.localY p| * |b| < (|a| + |b|) / 2 := by
    rcases hp with ⟨hu, hv⟩
    rcases hab_pos with ha | hb
    · have h1 : |s.localX p| * |a| < (1 / 2) * |a| := mul_lt_mul_of_pos_right hu ha
      have h2 : |s.localY p| * |b| ≤ (1 / 2) * |b| :=
        mul_le_mul_of_nonneg_right (le_of_lt hv) (abs_nonneg b)
      linarith
    · have h1 : |s.localX p| * |a| ≤ (1 / 2) * |a| :=
        mul_le_mul_of_nonneg_right (le_of_lt hu) (abs_nonneg a)
      have h2 : |s.localY p| * |b| < (1 / 2) * |b| := mul_lt_mul_of_pos_right hv hb
      linarith
  rw [hproj]
  exact lt_of_le_of_lt htri hstrict

/-- Non-strict Separating Axis Theorem: if `(ux, uy) ≠ (0, 0)` and the sum of projected
half-widths of `s₁` and `s₂` along `(ux, uy)` is at most the projected center distance,
then `s₁` and `s₂` are interior-disjoint. -/
theorem interiorDisjoint_of_sat (s₁ s₂ : UnitSquare) (ux uy : ℝ)
    (hdir : ux ≠ 0 ∨ uy ≠ 0)
    (hsep : s₁.projHalfWidth ux uy + s₂.projHalfWidth ux uy ≤
      |(s₂.cx - s₁.cx) * ux + (s₂.cy - s₁.cy) * uy|) :
    InteriorDisjoint s₁ s₂ := by
  rw [InteriorDisjoint, Set.disjoint_left]
  intro p hp₁ hp₂
  have h₁ := openSquare_proj_lt s₁ hdir hp₁
  have h₂ := openSquare_proj_lt s₂ hdir hp₂
  have hdiff : (s₂.cx - s₁.cx) * ux + (s₂.cy - s₁.cy) * uy =
      ((p.1 - s₁.cx) * ux + (p.2 - s₁.cy) * uy) -
      ((p.1 - s₂.cx) * ux + (p.2 - s₂.cy) * uy) := by ring
  have htri : |(s₂.cx - s₁.cx) * ux + (s₂.cy - s₁.cy) * uy| ≤
      |(p.1 - s₁.cx) * ux + (p.2 - s₁.cy) * uy| +
      |(p.1 - s₂.cx) * ux + (p.2 - s₂.cy) * uy| := by
    rw [hdiff]
    exact abs_sub _ _
  linarith

/-- Construct a `ValidPacking` from a list of unit squares that are each contained in `[0, L]²`
and pairwise interior-disjoint for all ordered index pairs `i < j`. -/
theorem validPacking_of_list (xs : List UnitSquare) (L : ℝ)
    (hcont : ∀ i : Fin xs.length, ContainedIn xs[i] L)
    (hdisj : ∀ i j : ℕ, (hij : i < j) → (hj : j < xs.length) →
      InteriorDisjoint xs[i] xs[j]) :
    ValidPacking xs.length L := by
  refine ⟨fun i => xs[i], hcont, ?_⟩
  intro i j hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hdisj i.val j.val hlt j.isLt
  · exact interiorDisjoint_symm (hdisj j.val i.val hgt i.isLt)

end Squares
