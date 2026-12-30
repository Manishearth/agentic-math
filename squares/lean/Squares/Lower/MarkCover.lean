import Squares.Geometry
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Mark-Cover C4-Voronoi Lower-Bound Reduction

Lean 4 formalization of the mark-cover C4-Voronoi reduction used to
certify square-packing lower bounds (such as `s(42) ≥ 6.90`):

* `sqLinfDist`, `mem_openSquare_of_linfDist_lt`, `exists_first_quadrant_linf`:
  rotated `L∞` distance from a `UnitSquare` to a point and quarter-turn reduction to `[0, π/2]`.
* `ValidCorePackingC4`: existence of a C4-Voronoi minimal core packing for a required
  mark bitmask inside `[0, 2H/U]²`.
* `BinTree`: balanced binary tree for `O(log N)` kernel-reducible lookups under `decide`.
* Part 1 (`StripInterval`, `XStrip`, `StripSlice`, `checkStripCoverRange`,
  `RangeStripCovered`, `checkStripCoverRange_sound`, `RangeStripCovered.trans`,
  `RangeStripCovered.full_cover`): pure-`Int` strip-cover verifier with fixed tangent
  denominator `qT` and exact integer midpoint `(tmA, tmB)` Cauchy–Schwarz arithmetic.
* Part 2 (`SymPerm`, `checkSymPerm`, `checkSymPerm_sound`, `checkSubsetsRange`,
  `SubsetsCovered`, `checkSubsetsRange_sound`, `SubsetsCovered.trans`): `D₄` symmetry
  permutation checker and packed core bitmask / lexicographic witness-stream subset
  subsumption checker.
* `markCover_no_packing_of_cores`: master reduction theorem concluding
  `NoPacking n ((2 * H : ℝ) / (U : ℝ))`.
-/

namespace Squares.Lower

/-! ## Rotated `L∞` distance and first-quadrant reduction -/

/-- Rotated `L∞` distance from the center of `sq` to `(px, py)` in the local frame of `sq`. -/
noncomputable def sqLinfDist (sq : UnitSquare) (px py : ℝ) : ℝ :=
  max |sq.cos * (px - sq.cx) + sq.sin * (py - sq.cy)|
      |-sq.sin * (px - sq.cx) + sq.cos * (py - sq.cy)|

lemma sqLinfDist_nonneg (sq : UnitSquare) (px py : ℝ) : 0 ≤ sqLinfDist sq px py :=
  le_trans (abs_nonneg _) (le_max_left _ _)

/-- A point strictly within rotated `L∞` distance `1/2` of `sq` lies in `openSquare sq`. -/
theorem mem_openSquare_of_linfDist_lt {sq : UnitSquare} {px py : ℝ}
    (h : sqLinfDist sq px py < 1 / 2) : (px, py) ∈ openSquare sq := by
  unfold sqLinfDist at h
  rw [max_lt_iff] at h
  refine ⟨?_, ?_⟩
  · change |(px - sq.cx) * sq.cos + (py - sq.cy) * sq.sin| < 1 / 2
    convert h.1 using 2; ring
  · change |-(px - sq.cx) * sq.sin + (py - sq.cy) * sq.cos| < 1 / 2
    convert h.2 using 2; ring

private lemma shift_pi_div_two_equiv (sq : UnitSquare) :
    let sq' : UnitSquare := ⟨sq.cx, sq.cy, sq.theta + Real.pi / 2⟩
    closedSquare sq' = closedSquare sq ∧
    openSquare sq' = openSquare sq ∧
    (∀ px py, sqLinfDist sq' px py = sqLinfDist sq px py) := by
  dsimp only
  have hloc : ∀ p : ℝ × ℝ,
      |(UnitSquare.mk sq.cx sq.cy (sq.theta + Real.pi / 2)).localX p| = |sq.localY p| ∧
      |(UnitSquare.mk sq.cx sq.cy (sq.theta + Real.pi / 2)).localY p| = |sq.localX p| := by
    intro p
    simp only [UnitSquare.localX, UnitSquare.localY, UnitSquare.cos, UnitSquare.sin,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    constructor
    · congr 1; ring
    · rw [← abs_neg]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · ext p
    simp only [closedSquare, Set.mem_ofPred_eq, (hloc p).1, (hloc p).2, and_comm]
  · ext p
    simp only [openSquare, Set.mem_ofPred_eq, (hloc p).1, (hloc p).2, and_comm]
  · intro px py
    unfold sqLinfDist
    have h1 : |UnitSquare.cos ⟨sq.cx, sq.cy, sq.theta + Real.pi / 2⟩ * (px - sq.cx) +
        UnitSquare.sin ⟨sq.cx, sq.cy, sq.theta + Real.pi / 2⟩ * (py - sq.cy)| =
        |-sq.sin * (px - sq.cx) + sq.cos * (py - sq.cy)| := by
      simp only [UnitSquare.cos, UnitSquare.sin, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    have h2 : |-UnitSquare.sin ⟨sq.cx, sq.cy, sq.theta + Real.pi / 2⟩ * (px - sq.cx) +
        UnitSquare.cos ⟨sq.cx, sq.cy, sq.theta + Real.pi / 2⟩ * (py - sq.cy)| =
        |sq.cos * (px - sq.cx) + sq.sin * (py - sq.cy)| := by
      simp only [UnitSquare.cos, UnitSquare.sin, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
      rw [← abs_neg]; congr 1; ring
    rw [h1, h2, max_comm]

private lemma shift_int_mul_pi_div_two_equiv (sq : UnitSquare) (k : ℤ) :
    let sq' : UnitSquare := ⟨sq.cx, sq.cy, sq.theta + (k : ℝ) * (Real.pi / 2)⟩
    closedSquare sq' = closedSquare sq ∧
    openSquare sq' = openSquare sq ∧
    (∀ px py, sqLinfDist sq' px py = sqLinfDist sq px py) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : sq.theta + (((n : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 2) =
        (sq.theta + ((n : ℤ) : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by push_cast; ring
    have h1 := shift_pi_div_two_equiv ⟨sq.cx, sq.cy, sq.theta + ((n : ℤ) : ℝ) * (Real.pi / 2)⟩
    dsimp only at h1 ih ⊢
    rw [hstep]
    exact ⟨h1.1.trans ih.1, h1.2.1.trans ih.2.1, fun px py => (h1.2.2 px py).trans (ih.2.2 px py)⟩
  | pred n ih =>
    have hstep : sq.theta + ((-(n : ℤ) : ℤ) : ℝ) * (Real.pi / 2) =
        (sq.theta + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by
      push_cast; ring
    have h1 := shift_pi_div_two_equiv
      ⟨sq.cx, sq.cy, sq.theta + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (Real.pi / 2)⟩
    dsimp only at h1 ih ⊢
    rw [← hstep] at h1
    exact ⟨h1.1.symm.trans ih.1, h1.2.1.symm.trans ih.2.1,
      fun px py => (h1.2.2 px py).symm.trans (ih.2.2 px py)⟩

/-- Every `UnitSquare` has an equivalent representative with the same `cx`, `cy`,
`closedSquare`, `openSquare`, and `sqLinfDist`, whose rotation angle lies in `[0, π/2]`. -/
theorem exists_first_quadrant_linf (sq : UnitSquare) :
    ∃ sq' : UnitSquare,
      sq'.cx = sq.cx ∧ sq'.cy = sq.cy ∧
      0 ≤ sq'.theta ∧ sq'.theta ≤ Real.pi / 2 ∧
      closedSquare sq' = closedSquare sq ∧
      openSquare sq' = openSquare sq ∧
      (∀ px py, sqLinfDist sq' px py = sqLinfDist sq px py) := by
  let q : ℤ := ⌊sq.theta / (Real.pi / 2)⌋
  let sq' : UnitSquare := ⟨sq.cx, sq.cy, sq.theta + ((-q : ℤ) : ℝ) * (Real.pi / 2)⟩
  have hpi2 : 0 < Real.pi / 2 := by positivity
  have hlo : (q : ℝ) ≤ sq.theta / (Real.pi / 2) := Int.floor_le _
  have hhi : sq.theta / (Real.pi / 2) < (q : ℝ) + 1 := Int.lt_floor_add_one _
  have hθ_lo : 0 ≤ sq'.theta := by
    have hmul : (q : ℝ) * (Real.pi / 2) ≤ sq.theta := (le_div_iff₀ hpi2).mp hlo
    dsimp only [sq']
    push_cast
    linarith
  have hθ_hi : sq'.theta ≤ Real.pi / 2 := by
    have hmul : sq.theta < ((q : ℝ) + 1) * (Real.pi / 2) := (div_lt_iff₀ hpi2).mp hhi
    dsimp only [sq']
    push_cast
    linarith
  have heq := shift_int_mul_pi_div_two_equiv sq (-q)
  exact ⟨sq', rfl, rfl, hθ_lo, hθ_hi, heq.1, heq.2.1, heq.2.2⟩

/-! ## Centered marks and C4-Voronoi core packings -/

/-- World `x`-coordinate of a centered integer mark `m` shifted by `+H/U` into `[0, 2H/U]²`. -/
noncomputable def markWorldX (H U : Nat) (m : Int × Int) : ℝ :=
  ((H : ℝ) + (m.1 : ℝ)) / (U : ℝ)

/-- World `y`-coordinate of a centered integer mark `m` shifted by `+H/U` into `[0, 2H/U]²`. -/
noncomputable def markWorldY (H U : Nat) (m : Int × Int) : ℝ :=
  ((H : ℝ) + (m.2 : ℝ)) / (U : ℝ)

/-- Existence of a valid C4-Voronoi core packing inside `[0, 2H/U]²` for the subset of marks
whose indices have their bit set in `reqMask`: each square is contained in `[0, 2H/U]²`,
pairwise interior-disjoint, within rotated `L∞` distance `ownRad / U` of its assigned mark,
and globally C4-Voronoi minimal against all marks in `marks`. -/
def ValidCorePackingC4 (H U ownRad : Nat) (marks : List (Int × Int)) (reqMask : Nat) : Prop :=
  ∃ (sq : {i : Fin marks.length // Nat.testBit reqMask i.val = true} → UnitSquare),
    (∀ i, ContainedIn (sq i) ((2 * H : ℝ) / (U : ℝ))) ∧
    (∀ i j, i ≠ j → InteriorDisjoint (sq i) (sq j)) ∧
    (∀ i, sqLinfDist (sq i) (markWorldX H U marks[i.1]) (markWorldY H U marks[i.1]) ≤
      (ownRad : ℝ) / (U : ℝ)) ∧
    (∀ i (j : Fin marks.length),
      sqLinfDist (sq i) (markWorldX H U marks[i.1]) (markWorldY H U marks[i.1]) ≤
      sqLinfDist (sq i) (markWorldX H U marks[j]) (markWorldY H U marks[j]))

/-! ## Balanced `BinTree α` for `O(log N)` kernel lookups -/

/-- Balanced binary tree storing elements of `α` indexed by `0, 1, ..., n - 1` for
`O(log n)` lookup during kernel reduction. -/
inductive BinTree (α : Type) where
  | empty : BinTree α
  | leaf : α → BinTree α
  | node : Nat → BinTree α → BinTree α → BinTree α
  deriving DecidableEq, Repr

/-- Indexed lookup in a `BinTree α`. -/
def BinTree.get? {α : Type} : BinTree α → Nat → Option α
  | .empty, _ => none
  | .leaf a, 0 => some a
  | .leaf _, _ + 1 => none
  | .node sz l r, i => if i < sz then l.get? i else r.get? (i - sz)

/-- Auxiliary balanced constructor recursing structurally on `fuel` for kernel reducibility
under `decide`. -/
def BinTree.ofListFuel {α : Type} : Nat → Nat → List α → BinTree α
  | 0, _, _ => .empty
  | _ + 1, 0, _ => .empty
  | _ + 1, 1, a :: _ => .leaf a
  | _ + 1, 1, [] => .empty
  | fuel + 1, n + 2, xs =>
    let half := (n + 2) / 2
    .node half (ofListFuel fuel half (xs.take half))
               (ofListFuel fuel (n + 2 - half) (xs.drop half))

/-- Build a balanced `BinTree α` from a list (purely structurally recursive). -/
def BinTree.ofList {α : Type} (xs : List α) : BinTree α :=
  BinTree.ofListFuel xs.length xs.length xs

lemma BinTree.get?_ofListFuel {α : Type} :
    ∀ (fuel n : Nat) (xs : List α), n ≤ fuel → xs.length = n → ∀ (i : Nat),
      (BinTree.ofListFuel fuel n xs).get? i = xs[i]? := by
  intro fuel
  induction fuel with
  | zero =>
    intro n xs hle hlen i
    have hn : n = 0 := Nat.eq_zero_of_le_zero hle
    subst hn
    cases xs with
    | nil => simp [BinTree.ofListFuel, BinTree.get?]
    | cons _ _ => simp at hlen
  | succ fuel ih =>
    intro n xs hle hlen i
    match n with
    | 0 =>
      cases xs with
      | nil => simp [BinTree.ofListFuel, BinTree.get?]
      | cons _ _ => simp at hlen
    | 1 =>
      cases xs with
      | nil => simp at hlen
      | cons a rest =>
        cases rest with
        | nil =>
          cases i <;> simp [BinTree.ofListFuel, BinTree.get?]
        | cons _ _ => simp at hlen
    | m + 2 =>
      simp only [BinTree.ofListFuel, BinTree.get?]
      set half := (m + 2) / 2
      have hhalf_le : half ≤ fuel := by omega
      have hrem_le : m + 2 - half ≤ fuel := by omega
      have htake_len : (xs.take half).length = half := by
        rw [List.length_take, hlen]; omega
      have hdrop_len : (xs.drop half).length = m + 2 - half := by
        rw [List.length_drop, hlen]
      split_ifs with hi
      · rw [ih half (xs.take half) hhalf_le htake_len i]
        exact List.getElem?_take_of_lt hi
      · rw [ih (m + 2 - half) (xs.drop half) hrem_le hdrop_len (i - half)]
        rw [List.getElem?_drop]
        congr 1; omega

lemma BinTree.get?_ofList {α : Type} (xs : List α) (i : Nat) :
    (BinTree.ofList xs).get? i = xs[i]? :=
  BinTree.get?_ofListFuel xs.length xs.length xs (le_refl _) rfl i

/-! ## Part 1: Pure-`Int` strip-cover verifier with midpoint `(tmA, tmB)` arithmetic -/

/-- A single `y`-interval `[yLo, yHi]` (in units of `1/U`) inside an `x`-strip,
assigned to mark index `markIdx`. -/
structure StripInterval where
  yLo : Int
  yHi : Int
  markIdx : Nat
  deriving DecidableEq, Repr

/-- A vertical strip `[xLo, xHi]` whose `y`-range `[-bound, bound]` is covered by `intervals`. -/
structure XStrip where
  xLo : Int
  xHi : Int
  intervals : List StripInterval
  deriving DecidableEq, Repr

/-- A tangent slice `[tLo / qT, tHi / qT]` with verified center bound `bound` and `x`-strips
covering `[-bound, bound]²`. -/
structure StripSlice where
  tLo : Nat
  tHi : Nat
  bound : Int
  strips : List XStrip
  deriving DecidableEq, Repr

/-- Exact integer check that `bound` is an upper bound on
`H - U * (1 + tLo / qT) / (2 * √(1 + (tLo / qT)²))`, hence an upper bound on centered
coordinates `|U·cx - H|` and `|U·cy - H|` for all `t ∈ [tLo / qT, 1]`. -/
def checkCenterBound (H U qT tLo : Nat) (bound : Int) : Bool :=
  if (H : Int) < bound then
    true
  else
    let d : Int := (H : Int) - bound
    let q : Int := (qT : Int)
    let a : Int := (tLo : Int)
    let u : Int := (U : Int)
    decide (4 * d * d * (q * q + a * a) ≤ u * u * (q + a) * (q + a))

/-- Exact pure-`Int` midpoint `(tmA, tmB)` Cauchy–Schwarz check that every center `(X, Y)` in
`[xLo, xHi] × [yLo, yHi]` (in centered `1/U` units) is within rotated `L∞` distance `ownRad / U`
of mark `(mx, my)` for all tangents `t ∈ [tLo / qT, tHi / qT]`. -/
def checkBoxCover (qT ownRad tLo tHi : Nat) (xLo xHi yLo yHi mx my : Int) : Bool :=
  let q : Int := (qT : Int)
  let a : Int := (tLo : Int)
  let b : Int := (tHi : Int)
  let tmNum : Int := a + b
  let normTmSq : Int := 4 * q * q + tmNum * tmNum
  let tmA : Int := 2 * q * q + a * tmNum
  let tmB : Int := 2 * q * q + b * tmNum
  let rSq : Int := (ownRad : Int) * (ownRad : Int)
  let rhsA : Int := rSq * tmA * tmA
  let rhsB : Int := rSq * tmB * tmB
  let dxLo : Int := mx - xHi
  let dxHi : Int := mx - xLo
  let dyLo : Int := my - yHi
  let dyHi : Int := my - yLo
  let uLoA : Int := q * dxLo + a * dyLo
  let uLoB : Int := q * dxLo + b * dyLo
  let uHiA : Int := q * dxHi + a * dyHi
  let uHiB : Int := q * dxHi + b * dyHi
  let vLoA : Int := -a * dxHi + q * dyLo
  let vLoB : Int := -b * dxHi + q * dyLo
  let vHiA : Int := -a * dxLo + q * dyHi
  let vHiB : Int := -b * dxLo + q * dyHi
  decide (normTmSq * uLoA * uLoA ≤ rhsA) &&
  decide (normTmSq * uLoB * uLoB ≤ rhsB) &&
  decide (normTmSq * uHiA * uHiA ≤ rhsA) &&
  decide (normTmSq * uHiB * uHiB ≤ rhsB) &&
  decide (normTmSq * vLoA * vLoA ≤ rhsA) &&
  decide (normTmSq * vLoB * vLoB ≤ rhsB) &&
  decide (normTmSq * vHiA * vHiA ≤ rhsA) &&
  decide (normTmSq * vHiB * vHiB ≤ rhsB)

/-- Continuation sweep for `y`-intervals after at least one interval has covered up to `cur`. -/
def checkYIntervalsCont (markTree : BinTree (Int × Int)) (qT ownRad tLo tHi : Nat)
    (xLo xHi : Int) (cur target : Int) : List StripInterval → Bool
  | [] => decide (target ≤ cur)
  | iv :: rest =>
    decide (iv.yLo ≤ cur) &&
    decide (iv.yLo ≤ iv.yHi) &&
    (match markTree.get? iv.markIdx with
     | some m => checkBoxCover qT ownRad tLo tHi xLo xHi iv.yLo iv.yHi m.1 m.2
     | none => false) &&
    checkYIntervalsCont markTree qT ownRad tLo tHi xLo xHi (max cur iv.yHi) target rest

/-- Check that a non-empty list of `StripInterval`s contiguously covers `[lo, target]` in `y`. -/
def checkYIntervals (markTree : BinTree (Int × Int)) (qT ownRad tLo tHi : Nat)
    (xLo xHi lo target : Int) : List StripInterval → Bool
  | [] => false
  | iv :: rest =>
    decide (iv.yLo ≤ lo) &&
    decide (iv.yLo ≤ iv.yHi) &&
    (match markTree.get? iv.markIdx with
     | some m => checkBoxCover qT ownRad tLo tHi xLo xHi iv.yLo iv.yHi m.1 m.2
     | none => false) &&
    checkYIntervalsCont markTree qT ownRad tLo tHi xLo xHi iv.yHi target rest

/-- Continuation sweep for `x`-strips after at least one strip has covered up to `cur`. -/
def checkXStripsCont (markTree : BinTree (Int × Int)) (qT ownRad tLo tHi : Nat)
    (bound cur target : Int) : List XStrip → Bool
  | [] => decide (target ≤ cur)
  | xs :: rest =>
    decide (xs.xLo ≤ cur) &&
    decide (xs.xLo ≤ xs.xHi) &&
    checkYIntervals markTree qT ownRad tLo tHi xs.xLo xs.xHi (-bound) bound xs.intervals &&
    checkXStripsCont markTree qT ownRad tLo tHi bound (max cur xs.xHi) target rest

/-- Check that a non-empty list of `XStrip`s contiguously covers `[lo, target]` in `x`
and that each strip covers `[-bound, bound]` in `y`. -/
def checkXStrips (markTree : BinTree (Int × Int)) (qT ownRad tLo tHi : Nat)
    (bound lo target : Int) : List XStrip → Bool
  | [] => false
  | xs :: rest =>
    decide (xs.xLo ≤ lo) &&
    decide (xs.xLo ≤ xs.xHi) &&
    checkYIntervals markTree qT ownRad tLo tHi xs.xLo xs.xHi (-bound) bound xs.intervals &&
    checkXStripsCont markTree qT ownRad tLo tHi bound xs.xHi target rest

/-- Continuation sweep for tangent slices after at least one slice has covered up to `cur`. -/
def checkSlicesCont (markTree : BinTree (Int × Int)) (H U ownRad qT : Nat)
    (cur hi : Nat) : List StripSlice → Bool
  | [] => decide (hi ≤ cur)
  | sl :: rest =>
    decide (sl.tLo ≤ cur) &&
    decide (sl.tLo ≤ sl.tHi) &&
    decide (sl.tHi ≤ qT) &&
    checkCenterBound H U qT sl.tLo sl.bound &&
    checkXStrips markTree qT ownRad sl.tLo sl.tHi sl.bound (-sl.bound) sl.bound sl.strips &&
    checkSlicesCont markTree H U ownRad qT (max cur sl.tHi) hi rest

/-- Check that a non-empty list of `StripSlice`s contiguously covers `[lo, hi]`. -/
def checkSlicesAux (markTree : BinTree (Int × Int)) (H U ownRad qT : Nat)
    (lo hi : Nat) : List StripSlice → Bool
  | [] => false
  | sl :: rest =>
    decide (sl.tLo ≤ lo) &&
    decide (sl.tLo ≤ sl.tHi) &&
    decide (sl.tHi ≤ qT) &&
    checkCenterBound H U qT sl.tLo sl.bound &&
    checkXStrips markTree qT ownRad sl.tLo sl.tHi sl.bound (-sl.bound) sl.bound sl.strips &&
    checkSlicesCont markTree H U ownRad qT sl.tHi hi rest

/-- Pure-`Int` kernel-reducible strip-cover verifier for tangent range `[lo / qT, hi / qT]`. -/
def checkStripCoverRange (H U ownRad qT : Nat) (marks : List (Int × Int))
    (lo hi : Nat) (slices : List StripSlice) : Bool :=
  let markTree := BinTree.ofList marks
  checkSlicesAux markTree H U ownRad qT lo hi slices

/-- Semantic proposition: every unit square contained in `[0, 2H/U]²` with `0 < cos θ`,
`0 ≤ sin θ ≤ cos θ`, and tangent `sin θ / cos θ ∈ [lo / qT, hi / qT]` lies within rotated
`L∞` distance `ownRad / U` of some mark in `marks`. -/
def RangeStripCovered (H U ownRad qT : Nat) (marks : List (Int × Int)) (lo hi : Nat) : Prop :=
  ∀ s : UnitSquare,
    ContainedIn s ((2 * H : ℝ) / (U : ℝ)) →
    0 < s.cos → 0 ≤ s.sin → s.sin ≤ s.cos →
    (lo : ℝ) * s.cos ≤ (qT : ℝ) * s.sin →
    (qT : ℝ) * s.sin ≤ (hi : ℝ) * s.cos →
    ∃ k : Fin marks.length,
      sqLinfDist s (markWorldX H U marks[k]) (markWorldY H U marks[k]) ≤ (ownRad : ℝ) / (U : ℝ)

/-- Transitivity for gluing adjacent verified tangent ranges `[lo, mid]` and `[mid, hi]`. -/
theorem RangeStripCovered.trans {H U ownRad qT : Nat} {marks : List (Int × Int)}
    {lo mid hi : Nat}
    (h₁ : RangeStripCovered H U ownRad qT marks lo mid)
    (h₂ : RangeStripCovered H U ownRad qT marks mid hi) :
    RangeStripCovered H U ownRad qT marks lo hi := by
  intro s hcont hc hs hsc hlo hhi
  by_cases hmid : (qT : ℝ) * s.sin ≤ (mid : ℝ) * s.cos
  · exact h₁ s hcont hc hs hsc hlo hmid
  · exact h₂ s hcont hc hs hsc (le_of_not_ge hmid) hhi

/-- Exact midpoint Cauchy–Schwarz lemma for a single affine expression `dx + t * dy` on
`t ∈ [a / q, b / q]`. -/
private lemma affine_midpoint_cs_bound {q a b R dx dy t : ℝ}
    (hq : 0 < q) (ha : 0 ≤ a) (hab : a ≤ b) (hR : 0 ≤ R)
    (htlo : a / q ≤ t) (hthi : t ≤ b / q)
    (hA : (4 * q * q + (a + b) * (a + b)) * (q * dx + a * dy) ^ 2 ≤
          R ^ 2 * (2 * q * q + a * (a + b)) ^ 2)
    (hB : (4 * q * q + (a + b) * (a + b)) * (q * dx + b * dy) ^ 2 ≤
          R ^ 2 * (2 * q * q + b * (a + b)) ^ 2) :
    |dx + t * dy| ≤ R * Real.sqrt (1 + t ^ 2) := by
  set tm : ℝ := (a + b) / (2 * q)
  set tA : ℝ := a / q
  set tB : ℝ := b / q
  have htm_nn : 0 ≤ tm := div_nonneg (by linarith) (by linarith)
  have htA_nn : 0 ≤ tA := by positivity
  have htB_nn : 0 ≤ tB := by have : 0 ≤ b := le_trans ha hab; positivity
  have h1tm_pos : 0 < 1 + tm ^ 2 := by nlinarith [sq_nonneg tm]
  have h1t_pos : 0 < 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hsqrt_tm_pos : 0 < Real.sqrt (1 + tm ^ 2) := Real.sqrt_pos.mpr h1tm_pos
  have hden_pos : (0 : ℝ) < 4 * q ^ 4 := by positivity
  have h1A_nn : 0 ≤ 1 + tA * tm := by positivity
  have h1B_nn : 0 ≤ 1 + tB * tm := by positivity
  have h1t_nn : 0 ≤ 1 + t * tm := by
    have ht_nn : 0 ≤ t := le_trans htA_nn htlo
    positivity
  have hA_real : (1 + tm ^ 2) * (dx + tA * dy) ^ 2 ≤ R ^ 2 * (1 + tA * tm) ^ 2 := by
    have hEqL : (1 + tm ^ 2) * (dx + tA * dy) ^ 2 =
        ((4 * q * q + (a + b) * (a + b)) * (q * dx + a * dy) ^ 2) / (4 * q ^ 4) := by
      dsimp only [tm, tA]; field_simp; ring
    have hEqR : R ^ 2 * (1 + tA * tm) ^ 2 =
        (R ^ 2 * (2 * q * q + a * (a + b)) ^ 2) / (4 * q ^ 4) := by
      dsimp only [tm, tA]; field_simp; ring
    rw [hEqL, hEqR]
    exact div_le_div_of_nonneg_right hA (le_of_lt hden_pos)
  have hB_real : (1 + tm ^ 2) * (dx + tB * dy) ^ 2 ≤ R ^ 2 * (1 + tB * tm) ^ 2 := by
    have hEqL : (1 + tm ^ 2) * (dx + tB * dy) ^ 2 =
        ((4 * q * q + (a + b) * (a + b)) * (q * dx + b * dy) ^ 2) / (4 * q ^ 4) := by
      dsimp only [tm, tB]; field_simp; ring
    have hEqR : R ^ 2 * (1 + tB * tm) ^ 2 =
        (R ^ 2 * (2 * q * q + b * (a + b)) ^ 2) / (4 * q ^ 4) := by
      dsimp only [tm, tB]; field_simp; ring
    rw [hEqL, hEqR]
    exact div_le_div_of_nonneg_right hB (le_of_lt hden_pos)
  have hA_lin : Real.sqrt (1 + tm ^ 2) * |dx + tA * dy| ≤ R * (1 + tA * tm) := by
    have hsq : (Real.sqrt (1 + tm ^ 2) * |dx + tA * dy|) ^ 2 ≤ (R * (1 + tA * tm)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt h1tm_pos), sq_abs, mul_pow]
      exact hA_real
    nlinarith [mul_nonneg (le_of_lt hsqrt_tm_pos) (abs_nonneg (dx + tA * dy)),
               mul_nonneg hR h1A_nn]
  have hB_lin : Real.sqrt (1 + tm ^ 2) * |dx + tB * dy| ≤ R * (1 + tB * tm) := by
    have hsq : (Real.sqrt (1 + tm ^ 2) * |dx + tB * dy|) ^ 2 ≤ (R * (1 + tB * tm)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt h1tm_pos), sq_abs, mul_pow]
      exact hB_real
    nlinarith [mul_nonneg (le_of_lt hsqrt_tm_pos) (abs_nonneg (dx + tB * dy)),
               mul_nonneg hR h1B_nn]
  have ht_lin : Real.sqrt (1 + tm ^ 2) * |dx + t * dy| ≤ R * (1 + t * tm) := by
    rcases eq_or_lt_of_le (show tA ≤ tB by dsimp only [tA, tB]; exact div_le_div_of_nonneg_right hab (le_of_lt hq)) with heq | hlt
    · have ht_eq : t = tA := le_antisymm (heq ▸ hthi) htlo
      rwa [ht_eq]
    · set α : ℝ := (t - tA) / (tB - tA)
      have hdiff_pos : 0 < tB - tA := sub_pos.mpr hlt
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr htlo) (le_of_lt hdiff_pos)
      have hα1 : α ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
      have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
      have ht_comb : t = (1 - α) * tA + α * tB := by
        dsimp only [α]; field_simp; ring
      have hlin_val : dx + t * dy = (1 - α) * (dx + tA * dy) + α * (dx + tB * dy) := by
        rw [ht_comb]; ring
      have hrhs_val : 1 + t * tm = (1 - α) * (1 + tA * tm) + α * (1 + tB * tm) := by
        rw [ht_comb]; ring
      have htri : |dx + t * dy| ≤ (1 - α) * |dx + tA * dy| + α * |dx + tB * dy| := by
        rw [hlin_val]
        calc
          |(1 - α) * (dx + tA * dy) + α * (dx + tB * dy)|
            ≤ |(1 - α) * (dx + tA * dy)| + |α * (dx + tB * dy)| := abs_add_le _ _
          _ = (1 - α) * |dx + tA * dy| + α * |dx + tB * dy| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1α, abs_of_nonneg hα0]
      calc
        Real.sqrt (1 + tm ^ 2) * |dx + t * dy|
          ≤ Real.sqrt (1 + tm ^ 2) * ((1 - α) * |dx + tA * dy| + α * |dx + tB * dy|) :=
            mul_le_mul_of_nonneg_left htri (le_of_lt hsqrt_tm_pos)
        _ = (1 - α) * (Real.sqrt (1 + tm ^ 2) * |dx + tA * dy|) +
            α * (Real.sqrt (1 + tm ^ 2) * |dx + tB * dy|) := by ring
        _ ≤ (1 - α) * (R * (1 + tA * tm)) + α * (R * (1 + tB * tm)) := by gcongr
        _ = R * (1 + t * tm) := by rw [hrhs_val]; ring
  have hcs : 1 + t * tm ≤ Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + tm ^ 2) := by
    have hcs_sq : (1 + t * tm) ^ 2 ≤ (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + tm ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt h1t_pos), Real.sq_sqrt (le_of_lt h1tm_pos)]
      nlinarith [sq_nonneg (t - tm)]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (1 + t ^ 2)) (Real.sqrt_nonneg (1 + tm ^ 2))]
  have hprod : Real.sqrt (1 + tm ^ 2) * |dx + t * dy| ≤
      Real.sqrt (1 + tm ^ 2) * (R * Real.sqrt (1 + t ^ 2)) := by
    calc
      Real.sqrt (1 + tm ^ 2) * |dx + t * dy|
        ≤ R * (1 + t * tm) := ht_lin
      _ ≤ R * (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + tm ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs hR
      _ = Real.sqrt (1 + tm ^ 2) * (R * Real.sqrt (1 + t ^ 2)) := by ring
  exact le_of_mul_le_mul_left hprod hsqrt_tm_pos

private lemma int_affine_cs_bound {qT ownRad tLo tHi : Nat} {dx dy : Int} {t : ℝ}
    (hqT : 0 < qT) (htab : tLo ≤ tHi)
    (htlo : (tLo : ℝ) / (qT : ℝ) ≤ t) (hthi : t ≤ (tHi : ℝ) / (qT : ℝ))
    (hA : (4 * (qT : Int) * (qT : Int) + ((tLo : Int) + (tHi : Int)) * ((tLo : Int) + (tHi : Int))) *
            ((qT : Int) * dx + (tLo : Int) * dy) * ((qT : Int) * dx + (tLo : Int) * dy) ≤
          (ownRad : Int) * (ownRad : Int) *
            (2 * (qT : Int) * (qT : Int) + (tLo : Int) * ((tLo : Int) + (tHi : Int))) *
            (2 * (qT : Int) * (qT : Int) + (tLo : Int) * ((tLo : Int) + (tHi : Int))))
    (hB : (4 * (qT : Int) * (qT : Int) + ((tLo : Int) + (tHi : Int)) * ((tLo : Int) + (tHi : Int))) *
            ((qT : Int) * dx + (tHi : Int) * dy) * ((qT : Int) * dx + (tHi : Int) * dy) ≤
          (ownRad : Int) * (ownRad : Int) *
            (2 * (qT : Int) * (qT : Int) + (tHi : Int) * ((tLo : Int) + (tHi : Int))) *
            (2 * (qT : Int) * (qT : Int) + (tHi : Int) * ((tLo : Int) + (tHi : Int)))) :
    |(dx : ℝ) + t * (dy : ℝ)| ≤ (ownRad : ℝ) * Real.sqrt (1 + t ^ 2) := by
  have hAr : ((4 * (qT : Int) * (qT : Int) + ((tLo : Int) + (tHi : Int)) * ((tLo : Int) + (tHi : Int))) *
      ((qT : Int) * dx + (tLo : Int) * dy) * ((qT : Int) * dx + (tLo : Int) * dy) : ℝ) ≤
      ((ownRad : Int) * (ownRad : Int) *
      (2 * (qT : Int) * (qT : Int) + (tLo : Int) * ((tLo : Int) + (tHi : Int))) *
      (2 * (qT : Int) * (qT : Int) + (tLo : Int) * ((tLo : Int) + (tHi : Int))) : ℝ) := by
    exact_mod_cast hA
  have hBr : ((4 * (qT : Int) * (qT : Int) + ((tLo : Int) + (tHi : Int)) * ((tLo : Int) + (tHi : Int))) *
      ((qT : Int) * dx + (tHi : Int) * dy) * ((qT : Int) * dx + (tHi : Int) * dy) : ℝ) ≤
      ((ownRad : Int) * (ownRad : Int) *
      (2 * (qT : Int) * (qT : Int) + (tHi : Int) * ((tLo : Int) + (tHi : Int))) *
      (2 * (qT : Int) * (qT : Int) + (tHi : Int) * ((tLo : Int) + (tHi : Int))) : ℝ) := by
    exact_mod_cast hB
  refine affine_midpoint_cs_bound (Nat.cast_pos.mpr hqT) (Nat.cast_nonneg tLo)
    (Nat.cast_le.mpr htab) (Nat.cast_nonneg ownRad) htlo hthi ?_ ?_
  · convert hAr using 1 <;> push_cast <;> ring
  · convert hBr using 1 <;> push_cast <;> ring

private lemma checkBoxCover_sound {H U qT ownRad tLo tHi : Nat}
    {xLo xHi yLo yHi mx my : Int} {s : UnitSquare}
    (hU : 0 < U) (hqT : 0 < qT) (htab : tLo ≤ tHi)
    (hchk : checkBoxCover qT ownRad tLo tHi xLo xHi yLo yHi mx my = true)
    (hc : 0 < s.cos) (hs : 0 ≤ s.sin)
    (hlo : (tLo : ℝ) * s.cos ≤ (qT : ℝ) * s.sin)
    (hhi : (qT : ℝ) * s.sin ≤ (tHi : ℝ) * s.cos)
    (hxlo : (xLo : ℝ) ≤ (U : ℝ) * s.cx - (H : ℝ))
    (hxhi : (U : ℝ) * s.cx - (H : ℝ) ≤ (xHi : ℝ))
    (hylo : (yLo : ℝ) ≤ (U : ℝ) * s.cy - (H : ℝ))
    (hyhi : (U : ℝ) * s.cy - (H : ℝ) ≤ (yHi : ℝ)) :
    sqLinfDist s (markWorldX H U (mx, my)) (markWorldY H U (mx, my)) ≤ (ownRad : ℝ) / (U : ℝ) := by
  unfold checkBoxCover at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨huLoA, huLoB⟩, huHiA⟩, huHiB⟩, hvLoA⟩, hvLoB⟩, hvHiA⟩, hvHiB⟩
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU
  have hq_pos : (0 : ℝ) < (qT : ℝ) := Nat.cast_pos.mpr hqT
  set t : ℝ := s.sin / s.cos
  have ht_nn : 0 ≤ t := div_nonneg hs (le_of_lt hc)
  have htlo_r : (tLo : ℝ) / (qT : ℝ) ≤ t := by
    rw [div_le_div_iff₀ hq_pos hc]; linarith
  have hthi_r : t ≤ (tHi : ℝ) / (qT : ℝ) := by
    rw [div_le_div_iff₀ hc hq_pos]; linarith
  have hcs_sq : 1 + t ^ 2 = 1 / s.cos ^ 2 := by
    have h1 := s.cos_sq_add_sin_sq
    dsimp only [t]
    have hc_ne : s.cos ≠ 0 := ne_of_gt hc
    field_simp; linarith
  have hsqrt_t : Real.sqrt (1 + t ^ 2) = 1 / s.cos := by
    rw [hcs_sq, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq (le_of_lt hc)]
  set dx : ℝ := (mx : ℝ) - ((U : ℝ) * s.cx - (H : ℝ))
  set dy : ℝ := (my : ℝ) - ((U : ℝ) * s.cy - (H : ℝ))
  have hdx_lo : ((mx - xHi : Int) : ℝ) ≤ dx := by push_cast; dsimp only [dx]; linarith
  have hdx_hi : dx ≤ ((mx - xLo : Int) : ℝ) := by push_cast; dsimp only [dx]; linarith
  have hdy_lo : ((my - yHi : Int) : ℝ) ≤ dy := by push_cast; dsimp only [dy]; linarith
  have hdy_hi : dy ≤ ((my - yLo : Int) : ℝ) := by push_cast; dsimp only [dy]; linarith
  have huLo_bd : |((mx - xHi : Int) : ℝ) + t * ((my - yHi : Int) : ℝ)| ≤
      (ownRad : ℝ) * Real.sqrt (1 + t ^ 2) :=
    int_affine_cs_bound hqT htab htlo_r hthi_r huLoA huLoB
  have huHi_bd : |((mx - xLo : Int) : ℝ) + t * ((my - yLo : Int) : ℝ)| ≤
      (ownRad : ℝ) * Real.sqrt (1 + t ^ 2) :=
    int_affine_cs_bound hqT htab htlo_r hthi_r huHiA huHiB
  have hvLo_bd : |((my - yHi : Int) : ℝ) + t * ((-(mx - xLo) : Int) : ℝ)| ≤
      (ownRad : ℝ) * Real.sqrt (1 + t ^ 2) :=
    int_affine_cs_bound hqT htab htlo_r hthi_r
      (by convert hvLoA using 1; ring) (by convert hvLoB using 1; ring)
  have hvHi_bd : |((my - yLo : Int) : ℝ) + t * ((-(mx - xHi) : Int) : ℝ)| ≤
      (ownRad : ℝ) * Real.sqrt (1 + t ^ 2) :=
    int_affine_cs_bound hqT htab htlo_r hthi_r
      (by convert hvHiA using 1; ring) (by convert hvHiB using 1; ring)
  have hu_bd : |dx + t * dy| ≤ (ownRad : ℝ) * Real.sqrt (1 + t ^ 2) := by
    have h1 : ((mx - xHi : Int) : ℝ) + t * ((my - yHi : Int) : ℝ) ≤ dx + t * dy :=
      add_le_add hdx_lo (mul_le_mul_of_nonneg_left hdy_lo ht_nn)
    have h2 : dx + t * dy ≤ ((mx - xLo : Int) : ℝ) + t * ((my - yLo : Int) : ℝ) :=
      add_le_add hdx_hi (mul_le_mul_of_nonneg_left hdy_hi ht_nn)
    rw [abs_le] at huLo_bd huHi_bd ⊢
    exact ⟨le_trans huLo_bd.1 h1, le_trans h2 huHi_bd.2⟩
  have hv_bd : |-t * dx + dy| ≤ (ownRad : ℝ) * Real.sqrt (1 + t ^ 2) := by
    have h1 : ((my - yHi : Int) : ℝ) + t * ((-(mx - xLo) : Int) : ℝ) ≤ -t * dx + dy := by
      have hm := mul_le_mul_of_nonneg_left hdx_hi ht_nn
      push_cast at hm hdy_lo ⊢; linarith
    have h2 : -t * dx + dy ≤ ((my - yLo : Int) : ℝ) + t * ((-(mx - xHi) : Int) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hdx_lo ht_nn
      push_cast at hm hdy_hi ⊢; linarith
    rw [abs_le] at hvLo_bd hvHi_bd ⊢
    exact ⟨le_trans hvLo_bd.1 h1, le_trans h2 hvHi_bd.2⟩
  have hdx_world : markWorldX H U (mx, my) - s.cx = dx / (U : ℝ) := by
    unfold markWorldX; dsimp only [dx]; field_simp; ring
  have hdy_world : markWorldY H U (mx, my) - s.cy = dy / (U : ℝ) := by
    unfold markWorldY; dsimp only [dy]; field_simp; ring
  unfold sqLinfDist
  rw [max_le_iff, hdx_world, hdy_world]
  have hcos_u : s.cos * (dx / (U : ℝ)) + s.sin * (dy / (U : ℝ)) =
      (s.cos / (U : ℝ)) * (dx + t * dy) := by
    dsimp only [t]; field_simp
  have hcos_v : -s.sin * (dx / (U : ℝ)) + s.cos * (dy / (U : ℝ)) =
      (s.cos / (U : ℝ)) * (-t * dx + dy) := by
    dsimp only [t]; field_simp
  rw [hcos_u, hcos_v, abs_mul, abs_mul, abs_of_pos (div_pos hc hU_pos)]
  rw [hsqrt_t] at hu_bd hv_bd
  constructor
  · calc
      s.cos / (U : ℝ) * |dx + t * dy|
        ≤ s.cos / (U : ℝ) * ((ownRad : ℝ) * (1 / s.cos)) :=
          mul_le_mul_of_nonneg_left hu_bd (le_of_lt (div_pos hc hU_pos))
      _ = (ownRad : ℝ) / (U : ℝ) := by field_simp
  · calc
      s.cos / (U : ℝ) * |-t * dx + dy|
        ≤ s.cos / (U : ℝ) * ((ownRad : ℝ) * (1 / s.cos)) :=
          mul_le_mul_of_nonneg_left hv_bd (le_of_lt (div_pos hc hU_pos))
      _ = (ownRad : ℝ) / (U : ℝ) := by field_simp

private lemma checkCenterBound_sound {H U qT tLo : Nat} {bound : Int} {s : UnitSquare}
    (hU : 0 < U) (hqT : 0 < qT)
    (hchk : checkCenterBound H U qT tLo bound = true)
    (hcont : ContainedIn s ((2 * H : ℝ) / (U : ℝ)))
    (hc : 0 < s.cos) (hs : 0 ≤ s.sin) (hsc : s.sin ≤ s.cos)
    (hlo : (tLo : ℝ) * s.cos ≤ (qT : ℝ) * s.sin) :
    |(U : ℝ) * s.cx - (H : ℝ)| ≤ (bound : ℝ) ∧ |(U : ℝ) * s.cy - (H : ℝ)| ≤ (bound : ℝ) := by
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU
  have hq_pos : (0 : ℝ) < (qT : ℝ) := Nat.cast_pos.mpr hqT
  have hctr := (containedIn_iff_center s ((2 * H : ℝ) / (U : ℝ))).mp hcont
  rw [abs_of_pos hc, abs_of_nonneg hs] at hctr
  have hbound_exact : |(U : ℝ) * s.cx - (H : ℝ)| ≤ (H : ℝ) - (U : ℝ) * (s.cos + s.sin) / 2 ∧
      |(U : ℝ) * s.cy - (H : ℝ)| ≤ (H : ℝ) - (U : ℝ) * (s.cos + s.sin) / 2 := by
    have hmul : ∀ x : ℝ, (s.cos + s.sin) / 2 ≤ x →
        x ≤ (2 * H : ℝ) / (U : ℝ) - (s.cos + s.sin) / 2 →
        |(U : ℝ) * x - (H : ℝ)| ≤ (H : ℝ) - (U : ℝ) * (s.cos + s.sin) / 2 := by
      intro x hx1 hx2
      have h1 : (U : ℝ) * ((s.cos + s.sin) / 2) ≤ (U : ℝ) * x :=
        mul_le_mul_of_nonneg_left hx1 (le_of_lt hU_pos)
      have h2 : (U : ℝ) * x ≤ (U : ℝ) * ((2 * H : ℝ) / (U : ℝ) - (s.cos + s.sin) / 2) :=
        mul_le_mul_of_nonneg_left hx2 (le_of_lt hU_pos)
      have hsimp : (U : ℝ) * ((2 * H : ℝ) / (U : ℝ) - (s.cos + s.sin) / 2) =
          2 * (H : ℝ) - (U : ℝ) * (s.cos + s.sin) / 2 := by
        field_simp
      rw [hsimp] at h2
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    exact ⟨hmul s.cx hctr.1 hctr.2.1, hmul s.cy hctr.2.2.1 hctr.2.2.2⟩
  have hkey : (H : ℝ) - (U : ℝ) * (s.cos + s.sin) / 2 ≤ (bound : ℝ) := by
    unfold checkCenterBound at hchk
    split_ifs at hchk with hlt
    · have hlt_r : (H : ℝ) < (bound : ℝ) := by exact_mod_cast hlt
      have hnn : 0 ≤ (U : ℝ) * (s.cos + s.sin) / 2 := by positivity
      linarith
    · rw [decide_eq_true_eq] at hchk
      have hle_r : (bound : ℝ) ≤ (H : ℝ) := by
        have : bound ≤ (H : Int) := not_lt.mp hlt
        exact_mod_cast this
      have hchk_r : 4 * ((H : ℝ) - (bound : ℝ)) ^ 2 * ((qT : ℝ) ^ 2 + (tLo : ℝ) ^ 2) ≤
          (U : ℝ) ^ 2 * ((qT : ℝ) + (tLo : ℝ)) ^ 2 := by
        have hcast : ((4 * ((H : Int) - bound) * ((H : Int) - bound) *
            ((qT : Int) * (qT : Int) + (tLo : Int) * (tLo : Int)) : Int) : ℝ) ≤
            (((U : Int) * (U : Int) * ((qT : Int) + (tLo : Int)) * ((qT : Int) + (tLo : Int)) : Int) : ℝ) := by
          exact_mod_cast hchk
        push_cast at hcast
        linarith
      set t : ℝ := s.sin / s.cos
      set tA : ℝ := (tLo : ℝ) / (qT : ℝ)
      have htA_nn : 0 ≤ tA := by positivity
      have htA_le_t : tA ≤ t := by
        dsimp only [tA, t]; rw [div_le_div_iff₀ hq_pos hc]; linarith
      have ht_le_1 : t ≤ 1 := (div_le_one hc).mpr hsc
      have hmono : (1 + tA) ^ 2 * (1 + t ^ 2) ≤ (1 + t) ^ 2 * (1 + tA ^ 2) := by
        have hid : (1 + t) ^ 2 * (1 + tA ^ 2) - (1 + tA) ^ 2 * (1 + t ^ 2) =
            2 * (t - tA) * (1 - t * tA) := by ring
        have h1 : 0 ≤ t - tA := sub_nonneg.mpr htA_le_t
        have h2 : 0 ≤ 1 - t * tA := by nlinarith
        linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1) h2]
      have hchk_tA : 4 * ((H : ℝ) - (bound : ℝ)) ^ 2 * (1 + tA ^ 2) ≤
          (U : ℝ) ^ 2 * (1 + tA) ^ 2 := by
        have hq2 : (0 : ℝ) < (qT : ℝ) ^ 2 := sq_pos_of_pos hq_pos
        have hEqL : 4 * ((H : ℝ) - (bound : ℝ)) ^ 2 * (1 + tA ^ 2) =
            (4 * ((H : ℝ) - (bound : ℝ)) ^ 2 * ((qT : ℝ) ^ 2 + (tLo : ℝ) ^ 2)) / (qT : ℝ) ^ 2 := by
          dsimp only [tA]; field_simp
        have hEqR : (U : ℝ) ^ 2 * (1 + tA) ^ 2 =
            ((U : ℝ) ^ 2 * ((qT : ℝ) + (tLo : ℝ)) ^ 2) / (qT : ℝ) ^ 2 := by
          dsimp only [tA]; field_simp
        rw [hEqL, hEqR]
        exact div_le_div_of_nonneg_right hchk_r (le_of_lt hq2)
      have h1tA_pos : 0 < 1 + tA ^ 2 := by positivity
      have h1t_pos : 0 < 1 + t ^ 2 := by positivity
      have hchk_t : 4 * ((H : ℝ) - (bound : ℝ)) ^ 2 * (1 + t ^ 2) ≤ (U : ℝ) ^ 2 * (1 + t) ^ 2 := by
        have hmul : (1 + tA ^ 2) * (4 * ((H : ℝ) - (bound : ℝ)) ^ 2 * (1 + t ^ 2)) ≤
            (1 + tA ^ 2) * ((U : ℝ) ^ 2 * (1 + t) ^ 2) := by
          calc
            (1 + tA ^ 2) * (4 * ((H : ℝ) - (bound : ℝ)) ^ 2 * (1 + t ^ 2))
              = (4 * ((H : ℝ) - (bound : ℝ)) ^ 2 * (1 + tA ^ 2)) * (1 + t ^ 2) := by ring
            _ ≤ ((U : ℝ) ^ 2 * (1 + tA) ^ 2) * (1 + t ^ 2) :=
                mul_le_mul_of_nonneg_right hchk_tA (le_of_lt h1t_pos)
            _ = (U : ℝ) ^ 2 * ((1 + tA) ^ 2 * (1 + t ^ 2)) := by ring
            _ ≤ (U : ℝ) ^ 2 * ((1 + t) ^ 2 * (1 + tA ^ 2)) :=
                mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
            _ = (1 + tA ^ 2) * ((U : ℝ) ^ 2 * (1 + t) ^ 2) := by ring
        exact le_of_mul_le_mul_left hmul h1tA_pos
      have hcs_sq : 1 + t ^ 2 = 1 / s.cos ^ 2 := by
        have h1 := s.cos_sq_add_sin_sq
        dsimp only [t]
        have hc_ne : s.cos ≠ 0 := ne_of_gt hc
        field_simp; linarith
      have hsq_final : (2 * ((H : ℝ) - (bound : ℝ))) ^ 2 ≤ ((U : ℝ) * (s.cos + s.sin)) ^ 2 := by
        have hc2 : 0 < s.cos ^ 2 := sq_pos_of_pos hc
        have hmul := mul_le_mul_of_nonneg_right hchk_t (le_of_lt hc2)
        rw [hcs_sq] at hmul
        have hL : 4 * ((H : ℝ) - (bound : ℝ)) ^ 2 * (1 / s.cos ^ 2) * s.cos ^ 2 =
            (2 * ((H : ℝ) - (bound : ℝ))) ^ 2 := by field_simp; ring
        have hR : (U : ℝ) ^ 2 * (1 + t) ^ 2 * s.cos ^ 2 =
            ((U : ℝ) * (s.cos + s.sin)) ^ 2 := by
          dsimp only [t]; field_simp
        rwa [hL, hR] at hmul
      have hlin_final : 2 * ((H : ℝ) - (bound : ℝ)) ≤ (U : ℝ) * (s.cos + s.sin) := by
        nlinarith [sub_nonneg.mpr hle_r, mul_nonneg (le_of_lt hU_pos) (add_nonneg (le_of_lt hc) hs)]
      linarith
  exact ⟨le_trans hbound_exact.1 hkey, le_trans hbound_exact.2 hkey⟩

private lemma checkYIntervalsCont_sound {H U qT ownRad tLo tHi : Nat}
    {marks : List (Int × Int)} {xLo xHi cur target : Int} {ivs : List StripInterval}
    {s : UnitSquare}
    (hU : 0 < U) (hqT : 0 < qT) (htab : tLo ≤ tHi)
    (hchk : checkYIntervalsCont (BinTree.ofList marks) qT ownRad tLo tHi xLo xHi cur target ivs = true)
    (hc : 0 < s.cos) (hs : 0 ≤ s.sin)
    (hlo : (tLo : ℝ) * s.cos ≤ (qT : ℝ) * s.sin)
    (hhi : (qT : ℝ) * s.sin ≤ (tHi : ℝ) * s.cos)
    (hxlo : (xLo : ℝ) ≤ (U : ℝ) * s.cx - (H : ℝ))
    (hxhi : (U : ℝ) * s.cx - (H : ℝ) ≤ (xHi : ℝ))
    (hcur : (cur : ℝ) < (U : ℝ) * s.cy - (H : ℝ))
    (htgt : (U : ℝ) * s.cy - (H : ℝ) ≤ (target : ℝ)) :
    ∃ k : Fin marks.length,
      sqLinfDist s (markWorldX H U marks[k]) (markWorldY H U marks[k]) ≤ (ownRad : ℝ) / (U : ℝ) := by
  induction ivs generalizing cur with
  | nil =>
    simp only [checkYIntervalsCont, decide_eq_true_eq] at hchk
    have hle_r : (target : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hchk
    linarith
  | cons iv rest ih =>
    simp only [checkYIntervalsCont, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hyLo_le, _⟩, hbox⟩, hrest⟩
    by_cases hY : (U : ℝ) * s.cy - (H : ℝ) ≤ (iv.yHi : ℝ)
    · rw [BinTree.get?_ofList] at hbox
      cases hget : marks[iv.markIdx]? with
      | none => simp [hget] at hbox
      | some m =>
        simp only [hget] at hbox
        have hlt : iv.markIdx < marks.length := by
          by_contra hge
          rw [List.getElem?_eq_none (not_lt.mp hge)] at hget
          cases hget
        have hm_eq : marks[iv.markIdx] = m := by
          rw [List.getElem?_eq_getElem hlt] at hget
          exact Option.some.inj hget
        refine ⟨⟨iv.markIdx, hlt⟩, ?_⟩
        change sqLinfDist s (markWorldX H U marks[iv.markIdx]) (markWorldY H U marks[iv.markIdx]) ≤
          (ownRad : ℝ) / (U : ℝ)
        rw [hm_eq]
        have hyLo_r : (iv.yLo : ℝ) ≤ (U : ℝ) * s.cy - (H : ℝ) :=
          le_trans (by exact_mod_cast hyLo_le) (le_of_lt hcur)
        exact checkBoxCover_sound hU hqT htab hbox hc hs hlo hhi hxlo hxhi hyLo_r hY
    · push Not at hY
      have hmax_lt : ((max cur iv.yHi : Int) : ℝ) < (U : ℝ) * s.cy - (H : ℝ) := by
        rw [Int.cast_max]
        exact max_lt hcur hY
      exact ih hrest hmax_lt

private lemma checkYIntervals_sound {H U qT ownRad tLo tHi : Nat}
    {marks : List (Int × Int)} {xLo xHi lo target : Int} {ivs : List StripInterval}
    {s : UnitSquare}
    (hU : 0 < U) (hqT : 0 < qT) (htab : tLo ≤ tHi)
    (hchk : checkYIntervals (BinTree.ofList marks) qT ownRad tLo tHi xLo xHi lo target ivs = true)
    (hc : 0 < s.cos) (hs : 0 ≤ s.sin)
    (hlo : (tLo : ℝ) * s.cos ≤ (qT : ℝ) * s.sin)
    (hhi : (qT : ℝ) * s.sin ≤ (tHi : ℝ) * s.cos)
    (hxlo : (xLo : ℝ) ≤ (U : ℝ) * s.cx - (H : ℝ))
    (hxhi : (U : ℝ) * s.cx - (H : ℝ) ≤ (xHi : ℝ))
    (hylo : (lo : ℝ) ≤ (U : ℝ) * s.cy - (H : ℝ))
    (htgt : (U : ℝ) * s.cy - (H : ℝ) ≤ (target : ℝ)) :
    ∃ k : Fin marks.length,
      sqLinfDist s (markWorldX H U marks[k]) (markWorldY H U marks[k]) ≤ (ownRad : ℝ) / (U : ℝ) := by
  cases ivs with
  | nil => simp [checkYIntervals] at hchk
  | cons iv rest =>
    simp only [checkYIntervals, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hyLo_le, _⟩, hbox⟩, hrest⟩
    by_cases hY : (U : ℝ) * s.cy - (H : ℝ) ≤ (iv.yHi : ℝ)
    · rw [BinTree.get?_ofList] at hbox
      cases hget : marks[iv.markIdx]? with
      | none => simp [hget] at hbox
      | some m =>
        simp only [hget] at hbox
        have hlt : iv.markIdx < marks.length := by
          by_contra hge
          rw [List.getElem?_eq_none (not_lt.mp hge)] at hget
          cases hget
        have hm_eq : marks[iv.markIdx] = m := by
          rw [List.getElem?_eq_getElem hlt] at hget
          exact Option.some.inj hget
        refine ⟨⟨iv.markIdx, hlt⟩, ?_⟩
        change sqLinfDist s (markWorldX H U marks[iv.markIdx]) (markWorldY H U marks[iv.markIdx]) ≤
          (ownRad : ℝ) / (U : ℝ)
        rw [hm_eq]
        have hyLo_r : (iv.yLo : ℝ) ≤ (U : ℝ) * s.cy - (H : ℝ) :=
          le_trans (by exact_mod_cast hyLo_le) hylo
        exact checkBoxCover_sound hU hqT htab hbox hc hs hlo hhi hxlo hxhi hyLo_r hY
    · push Not at hY
      exact checkYIntervalsCont_sound hU hqT htab hrest hc hs hlo hhi hxlo hxhi hY htgt

private lemma checkXStripsCont_sound {H U qT ownRad tLo tHi : Nat}
    {marks : List (Int × Int)} {bound cur target : Int} {strips : List XStrip}
    {s : UnitSquare}
    (hU : 0 < U) (hqT : 0 < qT) (htab : tLo ≤ tHi)
    (hchk : checkXStripsCont (BinTree.ofList marks) qT ownRad tLo tHi bound cur target strips = true)
    (hc : 0 < s.cos) (hs : 0 ≤ s.sin)
    (hlo : (tLo : ℝ) * s.cos ≤ (qT : ℝ) * s.sin)
    (hhi : (qT : ℝ) * s.sin ≤ (tHi : ℝ) * s.cos)
    (hcur : (cur : ℝ) < (U : ℝ) * s.cx - (H : ℝ))
    (htgt : (U : ℝ) * s.cx - (H : ℝ) ≤ (target : ℝ))
    (hy_lo : ((-bound : Int) : ℝ) ≤ (U : ℝ) * s.cy - (H : ℝ))
    (hy_hi : (U : ℝ) * s.cy - (H : ℝ) ≤ (bound : ℝ)) :
    ∃ k : Fin marks.length,
      sqLinfDist s (markWorldX H U marks[k]) (markWorldY H U marks[k]) ≤ (ownRad : ℝ) / (U : ℝ) := by
  induction strips generalizing cur with
  | nil =>
    simp only [checkXStripsCont, decide_eq_true_eq] at hchk
    have hle_r : (target : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hchk
    linarith
  | cons xs rest ih =>
    simp only [checkXStripsCont, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hxLo_le, _⟩, hyivs⟩, hrest⟩
    by_cases hX : (U : ℝ) * s.cx - (H : ℝ) ≤ (xs.xHi : ℝ)
    · have hxLo_r : (xs.xLo : ℝ) ≤ (U : ℝ) * s.cx - (H : ℝ) :=
        le_trans (by exact_mod_cast hxLo_le) (le_of_lt hcur)
      exact checkYIntervals_sound hU hqT htab hyivs hc hs hlo hhi hxLo_r hX hy_lo hy_hi
    · push Not at hX
      have hmax_lt : ((max cur xs.xHi : Int) : ℝ) < (U : ℝ) * s.cx - (H : ℝ) := by
        rw [Int.cast_max]
        exact max_lt hcur hX
      exact ih hrest hmax_lt

private lemma checkXStrips_sound {H U qT ownRad tLo tHi : Nat}
    {marks : List (Int × Int)} {bound lo target : Int} {strips : List XStrip}
    {s : UnitSquare}
    (hU : 0 < U) (hqT : 0 < qT) (htab : tLo ≤ tHi)
    (hchk : checkXStrips (BinTree.ofList marks) qT ownRad tLo tHi bound lo target strips = true)
    (hc : 0 < s.cos) (hs : 0 ≤ s.sin)
    (hlo : (tLo : ℝ) * s.cos ≤ (qT : ℝ) * s.sin)
    (hhi : (qT : ℝ) * s.sin ≤ (tHi : ℝ) * s.cos)
    (hxlo : (lo : ℝ) ≤ (U : ℝ) * s.cx - (H : ℝ))
    (htgt : (U : ℝ) * s.cx - (H : ℝ) ≤ (target : ℝ))
    (hy_lo : ((-bound : Int) : ℝ) ≤ (U : ℝ) * s.cy - (H : ℝ))
    (hy_hi : (U : ℝ) * s.cy - (H : ℝ) ≤ (bound : ℝ)) :
    ∃ k : Fin marks.length,
      sqLinfDist s (markWorldX H U marks[k]) (markWorldY H U marks[k]) ≤ (ownRad : ℝ) / (U : ℝ) := by
  cases strips with
  | nil => simp [checkXStrips] at hchk
  | cons xs rest =>
    simp only [checkXStrips, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hxLo_le, _⟩, hyivs⟩, hrest⟩
    by_cases hX : (U : ℝ) * s.cx - (H : ℝ) ≤ (xs.xHi : ℝ)
    · have hxLo_r : (xs.xLo : ℝ) ≤ (U : ℝ) * s.cx - (H : ℝ) :=
        le_trans (by exact_mod_cast hxLo_le) hxlo
      exact checkYIntervals_sound hU hqT htab hyivs hc hs hlo hhi hxLo_r hX hy_lo hy_hi
    · push Not at hX
      exact checkXStripsCont_sound hU hqT htab hrest hc hs hlo hhi hX htgt hy_lo hy_hi

private lemma checkSlicesCont_sound {H U ownRad qT cur hi : Nat}
    {marks : List (Int × Int)} {slices : List StripSlice} {s : UnitSquare}
    (hU : 0 < U) (hqT : 0 < qT)
    (hchk : checkSlicesCont (BinTree.ofList marks) H U ownRad qT cur hi slices = true)
    (hcont : ContainedIn s ((2 * H : ℝ) / (U : ℝ)))
    (hc : 0 < s.cos) (hs : 0 ≤ s.sin) (hsc : s.sin ≤ s.cos)
    (hcur : (cur : ℝ) * s.cos < (qT : ℝ) * s.sin)
    (hhi : (qT : ℝ) * s.sin ≤ (hi : ℝ) * s.cos) :
    ∃ k : Fin marks.length,
      sqLinfDist s (markWorldX H U marks[k]) (markWorldY H U marks[k]) ≤ (ownRad : ℝ) / (U : ℝ) := by
  induction slices generalizing cur with
  | nil =>
    simp only [checkSlicesCont, decide_eq_true_eq] at hchk
    have hle_r : (hi : ℝ) ≤ (cur : ℝ) := Nat.cast_le.mpr hchk
    have hmul : (hi : ℝ) * s.cos ≤ (cur : ℝ) * s.cos :=
      mul_le_mul_of_nonneg_right hle_r (le_of_lt hc)
    linarith
  | cons sl rest ih =>
    simp only [checkSlicesCont, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨htLo_le, ht_ord⟩, _⟩, hbd⟩, hxs⟩, hrest⟩
    by_cases hT : (qT : ℝ) * s.sin ≤ (sl.tHi : ℝ) * s.cos
    · have htLo_r : (sl.tLo : ℝ) * s.cos ≤ (qT : ℝ) * s.sin := by
        have h1 : (sl.tLo : ℝ) * s.cos ≤ (cur : ℝ) * s.cos :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr htLo_le) (le_of_lt hc)
        linarith
      have hctr := checkCenterBound_sound hU hqT hbd hcont hc hs hsc htLo_r
      have hx := abs_le.mp hctr.1
      have hy := abs_le.mp hctr.2
      exact checkXStrips_sound hU hqT ht_ord hxs hc hs htLo_r hT
        (by push_cast; exact hx.1) hx.2 (by push_cast; exact hy.1) hy.2
    · push Not at hT
      have hmax_lt : ((max cur sl.tHi : Nat) : ℝ) * s.cos < (qT : ℝ) * s.sin := by
        rw [Nat.cast_max]
        rcases le_total (cur : ℝ) (sl.tHi : ℝ) with h | h
        · rw [max_eq_right h]; exact hT
        · rw [max_eq_left h]; exact hcur
      exact ih hrest hmax_lt

/-- **Soundness of Part 1 (`checkStripCoverRange_sound`)**: if the pure-`Int` verifier accepts
a list of `StripSlice`s for `[lo, hi]`, then `RangeStripCovered H U ownRad qT marks lo hi` holds. -/
theorem checkStripCoverRange_sound {H U ownRad qT lo hi : Nat}
    {marks : List (Int × Int)} {slices : List StripSlice}
    (hU : 0 < U) (hqT : 0 < qT)
    (hchk : checkStripCoverRange H U ownRad qT marks lo hi slices = true) :
    RangeStripCovered H U ownRad qT marks lo hi := by
  intro s hcont hc hs hsc hlo hhi
  unfold checkStripCoverRange at hchk
  cases slices with
  | nil => simp [checkSlicesAux] at hchk
  | cons sl rest =>
    simp only [checkSlicesAux, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨htLo_le, ht_ord⟩, _⟩, hbd⟩, hxs⟩, hrest⟩
    by_cases hT : (qT : ℝ) * s.sin ≤ (sl.tHi : ℝ) * s.cos
    · have htLo_r : (sl.tLo : ℝ) * s.cos ≤ (qT : ℝ) * s.sin := by
        have h1 : (sl.tLo : ℝ) * s.cos ≤ (lo : ℝ) * s.cos :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr htLo_le) (le_of_lt hc)
        linarith
      have hctr := checkCenterBound_sound hU hqT hbd hcont hc hs hsc htLo_r
      have hx := abs_le.mp hctr.1
      have hy := abs_le.mp hctr.2
      exact checkXStrips_sound hU hqT ht_ord hxs hc hs htLo_r hT
        (by push_cast; exact hx.1) hx.2 (by push_cast; exact hy.1) hy.2
    · push Not at hT
      exact checkSlicesCont_sound hU hqT hrest hcont hc hs hsc hT hhi

/-- Check that `marks` is closed under swapping coordinates `(mx, my) ↦ (my, mx)`. -/
def checkMarksSwapClosed (marks : List (Int × Int)) : Bool :=
  marks.all (fun m => marks.contains (m.2, m.1))

private lemma swap_unitSquare_props (L : ℝ) (s : UnitSquare) :
    let s' : UnitSquare := ⟨s.cy, s.cx, Real.pi / 2 - s.theta⟩
    (ContainedIn s L → ContainedIn s' L) ∧
    (∀ px py, sqLinfDist s' py px = sqLinfDist s px py) := by
  dsimp only
  have hloc : ∀ p : ℝ × ℝ,
      |(UnitSquare.mk s.cy s.cx (Real.pi / 2 - s.theta)).localX (p.2, p.1)| = |s.localX p| ∧
      |(UnitSquare.mk s.cy s.cx (Real.pi / 2 - s.theta)).localY (p.2, p.1)| = |s.localY p| := by
    intro p
    simp only [UnitSquare.localX, UnitSquare.localY, UnitSquare.cos, UnitSquare.sin,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    constructor
    · congr 1; ring
    · rw [← abs_neg]; congr 1; ring
  constructor
  · intro hcont q hq
    have hmem : (q.2, q.1) ∈ closedSquare s := by
      have hq' := hloc (q.2, q.1)
      exact ⟨hq'.1 ▸ hq.1, hq'.2 ▸ hq.2⟩
    have hc := hcont hmem
    exact ⟨hc.2.2.1, hc.2.2.2, hc.1, hc.2.1⟩
  · intro px py
    unfold sqLinfDist
    simp only [UnitSquare.cos, UnitSquare.sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    have h1 : |Real.sin s.theta * (py - s.cy) + Real.cos s.theta * (px - s.cx)| =
        |Real.cos s.theta * (px - s.cx) + Real.sin s.theta * (py - s.cy)| := by
      congr 1; ring
    have h2 : |-Real.cos s.theta * (py - s.cy) + Real.sin s.theta * (px - s.cx)| =
        |-Real.sin s.theta * (px - s.cx) + Real.cos s.theta * (py - s.cy)| := by
      rw [← abs_neg]; congr 1; ring
    rw [h1, h2]

/-- **Full-angle coverage (`RangeStripCovered.full_cover`)**: if the tangent range `[0, qT]`
(angles `[0, π/4]`) is covered and `marks` is swap-invariant, then EVERY unit square contained
in `[0, 2H/U]²` lies within rotated `L∞` distance `ownRad / U` of some mark in `marks`. -/
theorem RangeStripCovered.full_cover {H U ownRad qT : Nat} {marks : List (Int × Int)}
    (_hqT : 0 < qT)
    (hswap : checkMarksSwapClosed marks = true)
    (hrange : RangeStripCovered H U ownRad qT marks 0 qT) :
    ∀ s : UnitSquare, ContainedIn s ((2 * H : ℝ) / (U : ℝ)) →
      ∃ k : Fin marks.length,
        sqLinfDist s (markWorldX H U marks[k]) (markWorldY H U marks[k]) ≤
          (ownRad : ℝ) / (U : ℝ) := by
  intro s hcont
  obtain ⟨s₁, _, _, hθ0, hθpi, hcl, _, hlinf⟩ := exists_first_quadrant_linf s
  have hs₁_cont : ContainedIn s₁ ((2 * H : ℝ) / (U : ℝ)) := by
    unfold ContainedIn; rw [hcl]; exact hcont
  have hc_nn : 0 ≤ s₁.cos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi⟩
  have hs_nn : 0 ≤ s₁.sin := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hqT_nn : (0 : ℝ) ≤ (qT : ℝ) := Nat.cast_nonneg qT
  by_cases hsc : s₁.sin ≤ s₁.cos
  · have hc_pos : 0 < s₁.cos := by
      rcases eq_or_lt_of_le hc_nn with h0 | hpos
      · exfalso
        have hsq := s₁.cos_sq_add_sin_sq
        have hs0 : s₁.sin = 0 := le_antisymm (by linarith) hs_nn
        rw [← h0, hs0] at hsq
        norm_num at hsq
      · exact hpos
    obtain ⟨k, hk⟩ := hrange s₁ hs₁_cont hc_pos hs_nn hsc
      (by simp only [Nat.cast_zero, zero_mul]; exact mul_nonneg hqT_nn hs_nn)
      (mul_le_mul_of_nonneg_left hsc hqT_nn)
    exact ⟨k, by rw [← hlinf]; exact hk⟩
  · push Not at hsc
    have hs_pos : 0 < s₁.sin := lt_of_le_of_lt hc_nn hsc
    let s₂ : UnitSquare := ⟨s₁.cy, s₁.cx, Real.pi / 2 - s₁.theta⟩
    have hsw := swap_unitSquare_props ((2 * H : ℝ) / (U : ℝ)) s₁
    have hs₂_cont : ContainedIn s₂ ((2 * H : ℝ) / (U : ℝ)) := hsw.1 hs₁_cont
    have hs₂_cos : s₂.cos = s₁.sin := by
      simp only [s₂, UnitSquare.cos, UnitSquare.sin, Real.cos_pi_div_two_sub]
    have hs₂_sin : s₂.sin = s₁.cos := by
      simp only [s₂, UnitSquare.cos, UnitSquare.sin, Real.sin_pi_div_two_sub]
    obtain ⟨k, hk⟩ := hrange s₂ hs₂_cont (by rw [hs₂_cos]; exact hs_pos)
      (by rw [hs₂_sin]; exact hc_nn) (by rw [hs₂_cos, hs₂_sin]; exact le_of_lt hsc)
      (by simp only [Nat.cast_zero, zero_mul]; rw [hs₂_sin]; exact mul_nonneg hqT_nn hc_nn)
      (by rw [hs₂_cos, hs₂_sin]; exact mul_le_mul_of_nonneg_left (le_of_lt hsc) hqT_nn)
    have hmem_k : marks[k] ∈ marks := List.getElem_mem k.isLt
    have hsw_mem : (marks[k].2, marks[k].1) ∈ marks := by
      unfold checkMarksSwapClosed at hswap
      rw [List.all_eq_true] at hswap
      have hc := hswap marks[k] hmem_k
      simpa [List.contains_iff_mem] using hc
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hsw_mem
    refine ⟨⟨j, hj_lt⟩, ?_⟩
    change sqLinfDist s (markWorldX H U marks[j]) (markWorldY H U marks[j]) ≤
      (ownRad : ℝ) / (U : ℝ)
    have hwx : markWorldX H U marks[j] = markWorldY H U marks[k] := by
      rw [hj_eq]; rfl
    have hwy : markWorldY H U marks[j] = markWorldX H U marks[k] := by
      rw [hj_eq]; rfl
    rw [← hlinf, hwx, hwy, ← hsw.2]
    exact hk

/-! ## Part 2: `D₄` symmetry permutation checker -/

/-- A `D₄` symmetry of the centered mark grid `[-H, H]²` together with the induced
permutation `perm` of `0, ..., marks.length - 1`. -/
structure SymPerm where
  swap : Bool
  flipX : Bool
  flipY : Bool
  perm : List Nat
  deriving DecidableEq, Repr

/-- Action of `sp` on centered integer coordinates `(mx, my)`. -/
def SymPerm.applyInt (sp : SymPerm) (m : Int × Int) : Int × Int :=
  let (x0, y0) := if sp.swap then (m.2, m.1) else (m.1, m.2)
  (if sp.flipX then -x0 else x0, if sp.flipY then -y0 else y0)

/-- Action of `sp` on world coordinates in `[0, L]²`. -/
def SymPerm.applyPoint (sp : SymPerm) (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let (x0, y0) := if sp.swap then (p.2, p.1) else (p.1, p.2)
  (if sp.flipX then L - x0 else x0, if sp.flipY then L - y0 else y0)

/-- Inverse action of `sp` on a `UnitSquare` in `[0, L]²` (`swap ∘ flipX ∘ flipY`). -/
noncomputable def SymPerm.applySquareInv (sp : SymPerm) (L : ℝ) (s : UnitSquare) : UnitSquare :=
  let s1 : UnitSquare := if sp.flipY then ⟨s.cx, L - s.cy, -s.theta⟩ else s
  let s2 : UnitSquare := if sp.flipX then ⟨L - s1.cx, s1.cy, -s1.theta⟩ else s1
  if sp.swap then ⟨s2.cy, s2.cx, Real.pi / 2 - s2.theta⟩ else s2

private lemma flipX_unitSquare_props (L : ℝ) (s : UnitSquare) :
    let s' : UnitSquare := ⟨L - s.cx, s.cy, -s.theta⟩
    (ContainedIn s L → ContainedIn s' L) ∧
    (∀ p : ℝ × ℝ, (L - p.1, p.2) ∈ openSquare s' ↔ p ∈ openSquare s) ∧
    (∀ px py, sqLinfDist s' px py = sqLinfDist s (L - px) py) := by
  dsimp only
  have hloc : ∀ p : ℝ × ℝ,
      |(UnitSquare.mk (L - s.cx) s.cy (-s.theta)).localX p| = |s.localX (L - p.1, p.2)| ∧
      |(UnitSquare.mk (L - s.cx) s.cy (-s.theta)).localY p| = |s.localY (L - p.1, p.2)| := by
    intro p
    simp only [UnitSquare.localX, UnitSquare.localY, UnitSquare.cos, UnitSquare.sin,
      Real.cos_neg, Real.sin_neg]
    constructor
    · rw [← abs_neg]; congr 1; ring
    · congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hcont q hq
    have hmem : (L - q.1, q.2) ∈ closedSquare s :=
      ⟨(hloc q).1 ▸ hq.1, (hloc q).2 ▸ hq.2⟩
    have hc := hcont hmem
    exact ⟨by linarith [hc.2.1], by linarith [hc.1], hc.2.2.1, hc.2.2.2⟩
  · intro p
    have h := hloc (L - p.1, p.2)
    have hsub : L - (L - p.1) = p.1 := by ring
    simp only [openSquare, Set.mem_ofPred_eq, h.1, h.2, hsub]
  · intro px py
    unfold sqLinfDist
    simp only [UnitSquare.cos, UnitSquare.sin, Real.cos_neg, Real.sin_neg]
    have h1 : |Real.cos s.theta * (px - (L - s.cx)) + -Real.sin s.theta * (py - s.cy)| =
        |Real.cos s.theta * (L - px - s.cx) + Real.sin s.theta * (py - s.cy)| := by
      rw [← abs_neg]; congr 1; ring
    have h2 : |- -Real.sin s.theta * (px - (L - s.cx)) + Real.cos s.theta * (py - s.cy)| =
        |-Real.sin s.theta * (L - px - s.cx) + Real.cos s.theta * (py - s.cy)| := by
      congr 1; ring
    rw [h1, h2]

private lemma flipY_unitSquare_props (L : ℝ) (s : UnitSquare) :
    let s' : UnitSquare := ⟨s.cx, L - s.cy, -s.theta⟩
    (ContainedIn s L → ContainedIn s' L) ∧
    (∀ p : ℝ × ℝ, (p.1, L - p.2) ∈ openSquare s' ↔ p ∈ openSquare s) ∧
    (∀ px py, sqLinfDist s' px py = sqLinfDist s px (L - py)) := by
  dsimp only
  have hloc : ∀ p : ℝ × ℝ,
      |(UnitSquare.mk s.cx (L - s.cy) (-s.theta)).localX p| = |s.localX (p.1, L - p.2)| ∧
      |(UnitSquare.mk s.cx (L - s.cy) (-s.theta)).localY p| = |s.localY (p.1, L - p.2)| := by
    intro p
    simp only [UnitSquare.localX, UnitSquare.localY, UnitSquare.cos, UnitSquare.sin,
      Real.cos_neg, Real.sin_neg]
    constructor
    · congr 1; ring
    · rw [← abs_neg]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hcont q hq
    have hmem : (q.1, L - q.2) ∈ closedSquare s :=
      ⟨(hloc q).1 ▸ hq.1, (hloc q).2 ▸ hq.2⟩
    have hc := hcont hmem
    exact ⟨hc.1, hc.2.1, by linarith [hc.2.2.2], by linarith [hc.2.2.1]⟩
  · intro p
    have h := hloc (p.1, L - p.2)
    have hsub : L - (L - p.2) = p.2 := by ring
    simp only [openSquare, Set.mem_ofPred_eq, h.1, h.2, hsub]
  · intro px py
    unfold sqLinfDist
    simp only [UnitSquare.cos, UnitSquare.sin, Real.cos_neg, Real.sin_neg]
    have h1 : |Real.cos s.theta * (px - s.cx) + -Real.sin s.theta * (py - (L - s.cy))| =
        |Real.cos s.theta * (px - s.cx) + Real.sin s.theta * (L - py - s.cy)| := by
      congr 1; ring
    have h2 : |- -Real.sin s.theta * (px - s.cx) + Real.cos s.theta * (py - (L - s.cy))| =
        |-Real.sin s.theta * (px - s.cx) + Real.cos s.theta * (L - py - s.cy)| := by
      rw [← abs_neg]; congr 1; ring
    rw [h1, h2]

private lemma swap_openSquare_iff (s : UnitSquare) (p : ℝ × ℝ) :
    (p.2, p.1) ∈ openSquare ⟨s.cy, s.cx, Real.pi / 2 - s.theta⟩ ↔ p ∈ openSquare s := by
  simp only [openSquare, Set.mem_ofPred_eq, UnitSquare.localX, UnitSquare.localY,
    UnitSquare.cos, UnitSquare.sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have h1 : |(p.2 - s.cy) * Real.sin s.theta + (p.1 - s.cx) * Real.cos s.theta| =
      |(p.1 - s.cx) * Real.cos s.theta + (p.2 - s.cy) * Real.sin s.theta| := by
    congr 1; ring
  have h2 : |-(p.2 - s.cy) * Real.cos s.theta + (p.1 - s.cx) * Real.sin s.theta| =
      |-(p.1 - s.cx) * Real.sin s.theta + (p.2 - s.cy) * Real.cos s.theta| := by
    rw [← abs_neg]; congr 1; ring
  rw [h1, h2]

lemma SymPerm.applySquareInv_containedIn (sp : SymPerm) (L : ℝ) {s : UnitSquare}
    (hs : ContainedIn s L) : ContainedIn (sp.applySquareInv L s) L := by
  unfold SymPerm.applySquareInv
  have h1 : ContainedIn (if sp.flipY then ⟨s.cx, L - s.cy, -s.theta⟩ else s) L := by
    cases sp.flipY
    · exact hs
    · exact (flipY_unitSquare_props L s).1 hs
  set s1 : UnitSquare := if sp.flipY then ⟨s.cx, L - s.cy, -s.theta⟩ else s
  have h2 : ContainedIn (if sp.flipX then ⟨L - s1.cx, s1.cy, -s1.theta⟩ else s1) L := by
    cases sp.flipX
    · exact h1
    · exact (flipX_unitSquare_props L s1).1 h1
  set s2 : UnitSquare := if sp.flipX then ⟨L - s1.cx, s1.cy, -s1.theta⟩ else s1
  cases sp.swap
  · exact h2
  · exact (swap_unitSquare_props L s2).1 h2

lemma SymPerm.mem_openSquare_applySquareInv (sp : SymPerm) (L : ℝ) (s : UnitSquare) (p : ℝ × ℝ) :
    p ∈ openSquare (sp.applySquareInv L s) ↔ sp.applyPoint L p ∈ openSquare s := by
  unfold SymPerm.applySquareInv SymPerm.applyPoint
  set s1 : UnitSquare := if sp.flipY then ⟨s.cx, L - s.cy, -s.theta⟩ else s
  set s2 : UnitSquare := if sp.flipX then ⟨L - s1.cx, s1.cy, -s1.theta⟩ else s1
  have hsw : p ∈ openSquare (if sp.swap then ⟨s2.cy, s2.cx, Real.pi / 2 - s2.theta⟩ else s2) ↔
      (if sp.swap then (p.2, p.1) else (p.1, p.2)) ∈ openSquare s2 := by
    cases sp.swap
    · simp
    · simp only [↓reduceIte]
      have := swap_openSquare_iff s2 (p.2, p.1)
      simpa using this
  rw [hsw]
  set q0 : ℝ × ℝ := if sp.swap then (p.2, p.1) else (p.1, p.2)
  have hfx : q0 ∈ openSquare s2 ↔ (if sp.flipX then L - q0.1 else q0.1, q0.2) ∈ openSquare s1 := by
    dsimp only [s2]
    cases sp.flipX
    · simp
    · simp only [↓reduceIte]
      have := (flipX_unitSquare_props L s1).2.1 (L - q0.1, q0.2)
      have hsub : L - (L - q0.1) = q0.1 := by ring
      simpa [hsub] using this
  rw [hfx]
  set q1 : ℝ × ℝ := (if sp.flipX then L - q0.1 else q0.1, q0.2)
  dsimp only [s1]
  cases sp.flipY
  · simp [q1]
  · simp only [↓reduceIte]
    have := (flipY_unitSquare_props L s).2.1 (q1.1, L - q1.2)
    have hsub : L - (L - q1.2) = q1.2 := by ring
    simpa [q1, hsub] using this

lemma SymPerm.applySquareInv_interiorDisjoint (sp : SymPerm) (L : ℝ) {s₁ s₂ : UnitSquare}
    (hdisj : InteriorDisjoint s₁ s₂) :
    InteriorDisjoint (sp.applySquareInv L s₁) (sp.applySquareInv L s₂) := by
  rw [InteriorDisjoint, Set.disjoint_left] at hdisj ⊢
  intro p hp₁ hp₂
  rw [sp.mem_openSquare_applySquareInv] at hp₁ hp₂
  exact hdisj hp₁ hp₂

lemma SymPerm.sqLinfDist_applySquareInv (sp : SymPerm) (L : ℝ) (s : UnitSquare) (p : ℝ × ℝ) :
    sqLinfDist (sp.applySquareInv L s) p.1 p.2 =
      sqLinfDist s (sp.applyPoint L p).1 (sp.applyPoint L p).2 := by
  unfold SymPerm.applySquareInv SymPerm.applyPoint
  set s1 : UnitSquare := if sp.flipY then ⟨s.cx, L - s.cy, -s.theta⟩ else s
  set s2 : UnitSquare := if sp.flipX then ⟨L - s1.cx, s1.cy, -s1.theta⟩ else s1
  have hsw : sqLinfDist (if sp.swap then ⟨s2.cy, s2.cx, Real.pi / 2 - s2.theta⟩ else s2) p.1 p.2 =
      sqLinfDist s2 (if sp.swap then (p.2, p.1) else (p.1, p.2)).1
                    (if sp.swap then (p.2, p.1) else (p.1, p.2)).2 := by
    cases sp.swap
    · simp
    · simp only [↓reduceIte]
      exact (swap_unitSquare_props L s2).2 p.2 p.1
  rw [hsw]
  set q0 : ℝ × ℝ := if sp.swap then (p.2, p.1) else (p.1, p.2)
  have hfx : sqLinfDist s2 q0.1 q0.2 =
      sqLinfDist s1 (if sp.flipX then L - q0.1 else q0.1) q0.2 := by
    dsimp only [s2]
    cases sp.flipX
    · simp
    · simp only [↓reduceIte]
      exact (flipX_unitSquare_props L s1).2.2 q0.1 q0.2
  rw [hfx]
  dsimp only [s1]
  cases sp.flipY
  · simp
  · simp only [↓reduceIte]
    exact (flipY_unitSquare_props L s).2.2 _ q0.2

lemma SymPerm.applyPoint_markWorld (sp : SymPerm) (H U : Nat) (m : Int × Int) :
    sp.applyPoint ((2 * H : ℝ) / (U : ℝ)) (markWorldX H U m, markWorldY H U m) =
      (markWorldX H U (sp.applyInt m), markWorldY H U (sp.applyInt m)) := by
  have hsub : ∀ z : ℝ, (2 * (H : ℝ)) / (U : ℝ) - ((H : ℝ) + z) / (U : ℝ) = ((H : ℝ) + -z) / (U : ℝ) :=
    fun z => by ring
  unfold SymPerm.applyPoint SymPerm.applyInt markWorldX markWorldY
  cases sp.swap <;> cases sp.flipX <;> cases sp.flipY <;>
    simp [hsub]

/-- Check that every entry `j` of `perm` maps `marks[i]` to `marks[j] = sp.applyInt marks[i]`. -/
def checkSymPermEntries (markTree : BinTree (Int × Int)) (sp : SymPerm) :
    List (Int × Int) → List Nat → Bool
  | [], [] => true
  | m :: ms, j :: js =>
    (match markTree.get? j with
     | some mj => decide (mj = sp.applyInt m)
     | none => false) &&
    checkSymPermEntries markTree sp ms js
  | _, _ => false

/-- Decidable check that `sp : SymPerm` defines a bijection on `Fin marks.length`
implementing the `D₄` symmetry `sp.applyInt` on `marks`. -/
def checkSymPerm (marks : List (Int × Int)) (sp : SymPerm) : Bool :=
  let m := marks.length
  let markTree := BinTree.ofList marks
  decide (sp.perm.length = m) &&
  sp.perm.all (fun j => decide (j < m)) &&
  decide (sp.perm.foldl (fun acc j => acc ||| (1 <<< j)) 0 = (1 <<< m) - 1) &&
  checkSymPermEntries markTree sp marks sp.perm

/-- Semantic validity of a `SymPerm`: `sp.perm` induces a bijection `σ : Fin m ≃ Fin m`
with `marks[σ i] = sp.applyInt marks[i]`. -/
def SymPermValid (marks : List (Int × Int)) (sp : SymPerm) : Prop :=
  ∃ σ : Fin marks.length ≃ Fin marks.length,
    (∀ i : Fin marks.length, sp.perm[i.val]? = some (σ i).val) ∧
    (∀ i : Fin marks.length, marks[σ i] = sp.applyInt marks[i])

private lemma testBit_one_ne_zero {n : Nat} (hn : n ≠ 0) : Nat.testBit 1 n = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact hn (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)

private lemma testBit_foldl_or_shift (l : List Nat) (init k : Nat) :
    Nat.testBit (l.foldl (fun acc j => acc ||| (1 <<< j)) init) k =
      (Nat.testBit init k || decide (k ∈ l)) := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hka : k = a
    · subst hka
      simp
    · have hfalse : (decide (a ≤ k) && Nat.testBit 1 (k - a)) = false := by
        cases hle : decide (a ≤ k)
        · simp
        · have hne : k - a ≠ 0 := by
            have := of_decide_eq_true hle
            omega
          simp [testBit_one_ne_zero hne]
      simp [hka, hfalse]

private lemma testBit_two_pow_sub_one (m k : Nat) (hk : k < m) :
    Nat.testBit ((1 <<< m) - 1) k = true := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

private lemma checkSymPermEntries_sound {marks : List (Int × Int)} {sp : SymPerm} :
    ∀ (ms : List (Int × Int)) (js : List Nat),
      checkSymPermEntries (BinTree.ofList marks) sp ms js = true →
      ∀ (i : Nat) (m : Int × Int) (j : Nat),
        ms[i]? = some m → js[i]? = some j →
        marks[j]? = some (sp.applyInt m) := by
  intro ms
  induction ms with
  | nil =>
    intro js _ i _ _ hm _
    simp at hm
  | cons m0 ms ih =>
    intro js hchk i m j hm hj
    cases js with
    | nil => simp [checkSymPermEntries] at hchk
    | cons j0 js =>
      simp only [checkSymPermEntries, Bool.and_eq_true] at hchk
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hm hj
        subst hm; subst hj
        have hhead := hchk.1
        rw [BinTree.get?_ofList] at hhead
        cases hget : marks[j0]? with
        | none => simp [hget] at hhead
        | some mj =>
          simp only [hget, decide_eq_true_eq] at hhead
          rw [hhead]
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hm hj
        exact ih js hchk.2 i' m j hm hj

/-- **Soundness of `checkSymPerm`**: a verified `SymPerm` induces a bijection on
`Fin marks.length` implementing `sp.applyInt`. -/
theorem checkSymPerm_sound {marks : List (Int × Int)} {sp : SymPerm}
    (hchk : checkSymPerm marks sp = true) : SymPermValid marks sp := by
  unfold checkSymPerm at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hlen, hall⟩, hmask⟩, hentries⟩
  have hlt : ∀ i : Fin marks.length, sp.perm[i.val]'(by omega) < marks.length := by
    intro i
    rw [List.all_eq_true] at hall
    have hmem : sp.perm[i.val]'(by omega) ∈ sp.perm := List.getElem_mem (by omega)
    exact of_decide_eq_true (hall _ hmem)
  let f : Fin marks.length → Fin marks.length := fun i => ⟨sp.perm[i.val]'(by omega), hlt i⟩
  have hsurj : Function.Surjective f := by
    intro k
    have hbit : Nat.testBit (sp.perm.foldl (fun acc j => acc ||| (1 <<< j)) 0) k.val = true := by
      rw [hmask]
      exact testBit_two_pow_sub_one marks.length k.val k.isLt
    rw [testBit_foldl_or_shift] at hbit
    simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq] at hbit
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hbit
    refine ⟨⟨idx, by omega⟩, ?_⟩
    ext
    exact hidx_eq
  have hbij : Function.Bijective f :=
    ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  refine ⟨Equiv.ofBijective f hbij, ?_, ?_⟩
  · intro i
    have hi : i.val < sp.perm.length := by omega
    rw [List.getElem?_eq_getElem hi]
    rfl
  · intro i
    have hm : marks[i.val]? = some marks[i] := List.getElem?_eq_getElem i.isLt
    have hj : sp.perm[i.val]? = some (f i).val :=
      List.getElem?_eq_getElem (by omega)
    have hres := checkSymPermEntries_sound marks sp.perm hentries i.val marks[i] (f i).val hm hj
    rw [List.getElem?_eq_getElem (f i).isLt] at hres
    exact Option.some.inj hres

/-! ## Part 2: Packed core bitmasks and lexicographic witness-stream subset subsumption -/

/-- Transform a core bitmask `coreMask` under mark permutation `perm`: bit `perm[i]` is set
whenever bit `i` of `coreMask` is set. -/
def applyPermToMaskAux (coreMask : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | i, j :: rest =>
    let tail := applyPermToMaskAux coreMask (i + 1) rest
    if Nat.testBit coreMask i then tail ||| (1 <<< j) else tail

/-- Transform a core bitmask `coreMask` under `perm`. -/
def applyPermToMask (perm : List Nat) (coreMask : Nat) : Nat :=
  applyPermToMaskAux coreMask 0 perm

private lemma testBit_applyPermToMaskAux (coreMask : Nat) :
    ∀ (base : Nat) (ps : List Nat) (idx : Nat) (j : Nat),
      ps[idx]? = some j →
      Nat.testBit coreMask (base + idx) = true →
      Nat.testBit (applyPermToMaskAux coreMask base ps) j = true := by
  intro base ps
  induction ps generalizing base with
  | nil =>
    intro idx _ h
    simp at h
  | cons j0 rest ih =>
    intro idx j hj hbit
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      simp only [Nat.add_zero] at hbit
      simp only [applyPermToMaskAux, hbit, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
      simp
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hj
      have hbit' : Nat.testBit coreMask (base + 1 + idx') = true := by
        convert hbit using 2; omega
      have htail := ih (base + 1) idx' j hj hbit'
      simp only [applyPermToMaskAux]
      split_ifs
      · rw [Nat.testBit_or, htail]; rfl
      · exact htail

lemma testBit_applyPermToMask {perm : List Nat} {coreMask i j : Nat}
    (hj : perm[i]? = some j) (hbit : Nat.testBit coreMask i = true) :
    Nat.testBit (applyPermToMask perm coreMask) j = true := by
  simpa [applyPermToMask] using testBit_applyPermToMaskAux coreMask 0 perm i j hj (by simpa using hbit)

/-- Flat list of all `D₄`-transformed core bitmasks `g(C)` for `g ∈ syms`, `C ∈ cores`. -/
def transformedCoreMasks (cores : List Nat) (syms : List SymPerm) : List Nat :=
  syms.flatMap (fun sp => cores.map (fun c => applyPermToMask sp.perm c))

/-- Lexicographic witness-stream evaluator recursing structurally on `steps = m - lo`
(for kernel reducibility under `decide`) to cover all choices of `rem` remaining elements
from `{lo, ..., lo + steps - 1}` extending `prefixMask`:
* Stream token `0`: branch on element `lo` (first include `lo`, then exclude `lo`).
* Stream token `w + 1`: prune the entire subtree with transformed core mask `maskTree.get? w`,
  requiring `(prefixMask &&& M) == 0` and (when `rem > 0`) `(M >>> lo) == 0`. -/
def evalStream (maskTree : BinTree Nat) :
    Nat → Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0, prefixMask, _, rem, stream =>
    if rem = 0 then
      match stream with
      | (w + 1) :: rest =>
        match maskTree.get? w with
        | some M => if (prefixMask &&& M) == 0 then some rest else none
        | none => none
      | _ => none
    else
      some stream
  | steps + 1, prefixMask, lo, rem, stream =>
    if rem = 0 then
      match stream with
      | (w + 1) :: rest =>
        match maskTree.get? w with
        | some M => if (prefixMask &&& M) == 0 then some rest else none
        | none => none
      | _ => none
    else if steps + 1 < rem then
      some stream
    else
      match stream with
      | 0 :: rest =>
        match evalStream maskTree steps (prefixMask ||| (1 <<< lo)) (lo + 1) (rem - 1) rest with
        | some rest' => evalStream maskTree steps prefixMask (lo + 1) rem rest'
        | none => none
      | (w + 1) :: rest =>
        match maskTree.get? w with
        | some M =>
          if (prefixMask &&& M) == 0 && (M >>> lo) == 0 then some rest else none
        | none => none
      | [] => none

/-- Structurally recursive loop over `count` consecutive minimum elements `cur, ..., cur + count - 1`. -/
def evalStreamMinLoop (maskTree : BinTree Nat) (m d : Nat) :
    Nat → Nat → List Nat → Option (List Nat)
  | 0, _, stream => some stream
  | count + 1, cur, stream =>
    if cur < m then
      match evalStream maskTree (m - (cur + 1)) (1 <<< cur) (cur + 1) (d - 1) stream with
      | some rest => evalStreamMinLoop maskTree m d count (cur + 1) rest
      | none => none
    else
      some stream

/-- Decidable lexicographic witness-stream subset subsumption checker for all `d`-subsets
of `Fin m` whose minimum element (when `d > 0`) lies in `[lo, hi)`. -/
def checkSubsetsRange (m d lo hi : Nat) (cores : List Nat) (syms : List SymPerm)
    (stream : List Nat) : Bool :=
  let maskTree := BinTree.ofList (transformedCoreMasks cores syms)
  if d = 0 then
    (evalStream maskTree m 0 0 0 stream).isSome
  else
    (evalStreamMinLoop maskTree m d (hi - lo) lo stream).isSome

/-- Semantic proposition: every `d`-subset `S ⊆ Fin m` whose minimum element (when nonempty)
lies in `[lo, hi)` is disjoint from `g(C)` for some `g ∈ syms` and `C ∈ cores`. -/
def SubsetsCovered (m d : Nat) (cores : List Nat) (syms : List SymPerm) (lo hi : Nat) : Prop :=
  ∀ (S : Finset (Fin m)), S.card = d →
    (∀ h : S.Nonempty, lo ≤ (S.min' h).val ∧ (S.min' h).val < hi) →
    ∃ sp ∈ syms, ∃ coreMask ∈ cores,
      ∀ (x : Fin m), Nat.testBit (applyPermToMask sp.perm coreMask) x.val = true → x ∉ S

/-- Transitivity for gluing verified subset ranges `[lo, mid)` and `[mid, hi)`. -/
theorem SubsetsCovered.trans {m d lo mid hi : Nat} {cores : List Nat} {syms : List SymPerm}
    (h₁ : SubsetsCovered m d cores syms lo mid)
    (h₂ : SubsetsCovered m d cores syms mid hi) :
    SubsetsCovered m d cores syms lo hi := by
  intro S hcard hmin
  by_cases hne : S.Nonempty
  · have hm := hmin hne
    by_cases hlt : (S.min' hne).val < mid
    · exact h₁ S hcard (fun h => ⟨(hmin h).1, by convert hlt⟩)
    · exact h₂ S hcard (fun h => ⟨by have := Nat.le_of_not_lt hlt; convert this, (hmin h).2⟩)
  · exact h₁ S hcard (fun h => absurd h hne)

private lemma mem_transformedCoreMasks {cores : List Nat} {syms : List SymPerm} {M : Nat}
    (hM : M ∈ transformedCoreMasks cores syms) :
    ∃ sp ∈ syms, ∃ coreMask ∈ cores, M = applyPermToMask sp.perm coreMask := by
  unfold transformedCoreMasks at hM
  rw [List.mem_flatMap] at hM
  rcases hM with ⟨sp, hsp, hc⟩
  rw [List.mem_map] at hc
  rcases hc with ⟨coreMask, hcore, rfl⟩
  exact ⟨sp, hsp, coreMask, hcore, rfl⟩

private lemma testBit_and_eq_zero_false {a b k : Nat} (h : (a &&& b) = 0)
    (ha : Nat.testBit a k = true) : Nat.testBit b k = false := by
  have hbit := congrArg (fun n => Nat.testBit n k) h
  rw [Nat.testBit_and, Nat.zero_testBit, ha, Bool.true_and] at hbit
  exact hbit

private lemma testBit_shiftRight_eq_zero_false {M lo k : Nat} (h : (M >>> lo) = 0)
    (hle : lo ≤ k) : Nat.testBit M k = false := by
  have hbit := congrArg (fun n => Nat.testBit n (k - lo)) h
  rw [Nat.testBit_shiftRight, Nat.zero_testBit] at hbit
  have hadd : lo + (k - lo) = k := by omega
  rwa [hadd] at hbit

private lemma evalStream_rem0_sound {m : Nat} {cores : List Nat} {syms : List SymPerm}
    {prefixMask lo : Nat} {stream rest : List Nat}
    (heval : (match stream with
      | (w + 1) :: rest' =>
        match (BinTree.ofList (transformedCoreMasks cores syms)).get? w with
        | some M => if (prefixMask &&& M) == 0 then some rest' else none
        | none => none
      | _ => none) = some rest)
    (S : Finset (Fin m))
    (hagree : ∀ x : Fin m, x.val < lo → (x ∈ S ↔ Nat.testBit prefixMask x.val = true))
    (hrem : (S.filter (fun x : Fin m => lo ≤ x.val)).card = 0) :
    ∃ sp ∈ syms, ∃ coreMask ∈ cores,
      ∀ x : Fin m, Nat.testBit (applyPermToMask sp.perm coreMask) x.val = true → x ∉ S := by
  cases stream with
  | nil => simp at heval
  | cons tok tail =>
    cases tok with
    | zero => simp at heval
    | succ w =>
      dsimp only at heval
      rw [BinTree.get?_ofList] at heval
      cases hget : (transformedCoreMasks cores syms)[w]? with
      | none => simp [hget] at heval
      | some M =>
        simp only [hget, beq_iff_eq] at heval
        split_ifs at heval with hand
        · have hM_mem : M ∈ transformedCoreMasks cores syms := List.mem_of_getElem? hget
          obtain ⟨sp, hsp, coreMask, hcore, rfl⟩ := mem_transformedCoreMasks hM_mem
          refine ⟨sp, hsp, coreMask, hcore, ?_⟩
          intro x hxM hxS
          have hx_lt : x.val < lo := by
            by_contra hge
            have hle : lo ≤ x.val := Nat.le_of_not_lt hge
            have hmem_f : x ∈ S.filter (fun y : Fin m => lo ≤ y.val) :=
              Finset.mem_filter.mpr ⟨hxS, hle⟩
            have hpos : 0 < (S.filter (fun y : Fin m => lo ≤ y.val)).card :=
              Finset.card_pos.mpr ⟨x, hmem_f⟩
            omega
          have hx_pref : Nat.testBit prefixMask x.val = true := (hagree x hx_lt).mp hxS
          have hfalse := testBit_and_eq_zero_false hand hx_pref
          rw [hxM] at hfalse
          cases hfalse

private lemma card_filter_ge_le {m lo : Nat} (S : Finset (Fin m)) :
    (S.filter (fun x : Fin m => lo ≤ x.val)).card ≤ m - lo := by
  have hsub : S.filter (fun x : Fin m => lo ≤ x.val) ⊆
      Finset.univ.filter (fun x : Fin m => lo ≤ x.val) :=
    Finset.filter_subset_filter _ (Finset.subset_univ S)
  have hcard_le := Finset.card_le_card hsub
  have hbound : (Finset.univ.filter (fun x : Fin m => lo ≤ x.val)).card ≤ m - lo := by
    let f : Fin m → Nat := fun x => x.val - lo
    have hinj : Set.InjOn f ↑(Finset.univ.filter (fun x : Fin m => lo ≤ x.val)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      ext; dsimp only [f] at hab; omega
    have himg : (Finset.univ.filter (fun x : Fin m => lo ≤ x.val)).image f ⊆ Finset.range (m - lo) := by
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_range]; dsimp only [f]; omega
    calc
      (Finset.univ.filter (fun x : Fin m => lo ≤ x.val)).card
        = ((Finset.univ.filter (fun x : Fin m => lo ≤ x.val)).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (m - lo)).card := Finset.card_le_card himg
      _ = m - lo := Finset.card_range (m - lo)
  exact le_trans hcard_le hbound

private lemma evalStream_sound {m : Nat} {cores : List Nat} {syms : List SymPerm} :
    ∀ (steps prefixMask lo rem : Nat) (stream rest : List Nat),
      lo + steps = m →
      evalStream (BinTree.ofList (transformedCoreMasks cores syms))
        steps prefixMask lo rem stream = some rest →
      (∀ k, lo ≤ k → Nat.testBit prefixMask k = false) →
      ∀ (S : Finset (Fin m)),
        (∀ x : Fin m, x.val < lo → (x ∈ S ↔ Nat.testBit prefixMask x.val = true)) →
        (S.filter (fun x : Fin m => lo ≤ x.val)).card = rem →
        ∃ sp ∈ syms, ∃ coreMask ∈ cores,
          ∀ x : Fin m, Nat.testBit (applyPermToMask sp.perm coreMask) x.val = true → x ∉ S := by
  intro steps
  induction steps with
  | zero =>
    intro prefixMask lo rem stream rest hsum heval _ S hagree hrem
    simp only [evalStream] at heval
    split_ifs at heval with hrem0
    · exact evalStream_rem0_sound heval S hagree (hrem0 ▸ hrem)
    · exfalso
      have hbd := card_filter_ge_le (lo := lo) S
      omega
  | succ steps ih =>
    intro prefixMask lo rem stream rest hsum heval hhi_bits S hagree hrem
    simp only [evalStream] at heval
    split_ifs at heval with hrem0 hlt
    · exact evalStream_rem0_sound heval S hagree (hrem0 ▸ hrem)
    · exfalso
      have hbd := card_filter_ge_le (lo := lo) S
      omega
    · have hlo_lt_m : lo < m := by omega
      cases stream with
      | nil => simp at heval
      | cons tok tail =>
        cases tok with
        | zero =>
          cases h1 : evalStream (BinTree.ofList (transformedCoreMasks cores syms)) steps
              (prefixMask ||| (1 <<< lo)) (lo + 1) (rem - 1) tail with
          | none => simp [h1] at heval
          | some rest' =>
            simp only [h1] at heval
            let xLo : Fin m := ⟨lo, hlo_lt_m⟩
            by_cases hxLo : xLo ∈ S
            · have hhi1 : ∀ k, lo + 1 ≤ k → Nat.testBit (prefixMask ||| (1 <<< lo)) k = false := by
                intro k hk
                rw [Nat.testBit_or, hhi_bits k (by omega), Nat.testBit_shiftLeft]
                have hne : k - lo ≠ 0 := by omega
                simp [testBit_one_ne_zero hne]
              have hagree1 : ∀ x : Fin m, x.val < lo + 1 →
                  (x ∈ S ↔ Nat.testBit (prefixMask ||| (1 <<< lo)) x.val = true) := by
                intro x hx
                by_cases hxeq : x.val = lo
                · have hx_is : x = xLo := Fin.ext hxeq
                  subst hx_is
                  simp only [hxLo, true_iff, Nat.testBit_or, Nat.testBit_shiftLeft]
                  simp [xLo]
                · have hx_lt : x.val < lo := by omega
                  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
                  have hnotle : ¬ lo ≤ x.val := by omega
                  simp [hnotle, hagree x hx_lt]
              have hrem1 : (S.filter (fun x : Fin m => lo + 1 ≤ x.val)).card = rem - 1 := by
                have hpart : S.filter (fun x : Fin m => lo ≤ x.val) =
                    insert xLo (S.filter (fun x : Fin m => lo + 1 ≤ x.val)) := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_insert]
                  constructor
                  · rintro ⟨hxS, hle⟩
                    by_cases hxeq : x.val = lo
                    · left; exact Fin.ext hxeq
                    · right; exact ⟨hxS, by omega⟩
                  · rintro (rfl | ⟨hxS, hle⟩)
                    · exact ⟨hxLo, le_refl _⟩
                    · exact ⟨hxS, by omega⟩
                have hnotmem : xLo ∉ S.filter (fun x : Fin m => lo + 1 ≤ x.val) := by
                  simp [xLo]
                rw [hpart, Finset.card_insert_of_notMem hnotmem] at hrem
                omega
              exact ih (prefixMask ||| (1 <<< lo)) (lo + 1) (rem - 1) tail rest'
                (by omega) h1 hhi1 S hagree1 hrem1
            · have hhi2 : ∀ k, lo + 1 ≤ k → Nat.testBit prefixMask k = false :=
                fun k hk => hhi_bits k (by omega)
              have hagree2 : ∀ x : Fin m, x.val < lo + 1 →
                  (x ∈ S ↔ Nat.testBit prefixMask x.val = true) := by
                intro x hx
                by_cases hxeq : x.val = lo
                · have hx_is : x = xLo := Fin.ext hxeq
                  subst hx_is
                  simp only [hxLo, false_iff, Bool.not_eq_true]
                  exact hhi_bits lo (le_refl _)
                · exact hagree x (by omega)
              have hrem2 : (S.filter (fun x : Fin m => lo + 1 ≤ x.val)).card = rem := by
                have heq_f : S.filter (fun x : Fin m => lo + 1 ≤ x.val) =
                    S.filter (fun x : Fin m => lo ≤ x.val) := by
                  ext x
                  simp only [Finset.mem_filter]
                  constructor
                  · rintro ⟨hxS, hle⟩; exact ⟨hxS, by omega⟩
                  · rintro ⟨hxS, hle⟩
                    refine ⟨hxS, ?_⟩
                    by_contra hlt'
                    have hxeq : x = xLo := Fin.ext (show x.val = lo by omega)
                    exact hxLo (hxeq ▸ hxS)
                rw [heq_f]; exact hrem
              exact ih prefixMask (lo + 1) rem rest' rest
                (by omega) heval hhi2 S hagree2 hrem2
        | succ w =>
          dsimp only at heval
          rw [BinTree.get?_ofList] at heval
          cases hget : (transformedCoreMasks cores syms)[w]? with
          | none => simp [hget] at heval
          | some M =>
            simp only [hget, Bool.and_eq_true, beq_iff_eq] at heval
            split_ifs at heval with hcond
            · rcases hcond with ⟨hand, hshr⟩
              have hM_mem : M ∈ transformedCoreMasks cores syms := List.mem_of_getElem? hget
              obtain ⟨sp, hsp, coreMask, hcore, rfl⟩ := mem_transformedCoreMasks hM_mem
              refine ⟨sp, hsp, coreMask, hcore, ?_⟩
              intro x hxM hxS
              by_cases hx_lt : x.val < lo
              · have hx_pref : Nat.testBit prefixMask x.val = true := (hagree x hx_lt).mp hxS
                have hfalse := testBit_and_eq_zero_false hand hx_pref
                rw [hxM] at hfalse; cases hfalse
              · have hfalse := testBit_shiftRight_eq_zero_false hshr (Nat.le_of_not_lt hx_lt)
                rw [hxM] at hfalse; cases hfalse

private lemma evalStreamMinLoop_sound {m d : Nat} {cores : List Nat} {syms : List SymPerm}
    (hd : 0 < d) :
    ∀ (count cur : Nat) (stream rest : List Nat),
      evalStreamMinLoop (BinTree.ofList (transformedCoreMasks cores syms)) m d count cur stream =
        some rest →
      ∀ (S : Finset (Fin m)), S.card = d →
        ∀ (hne : S.Nonempty), cur ≤ (S.min' hne).val → (S.min' hne).val < cur + count →
        ∃ sp ∈ syms, ∃ coreMask ∈ cores,
          ∀ x : Fin m, Nat.testBit (applyPermToMask sp.perm coreMask) x.val = true → x ∉ S := by
  intro count
  induction count with
  | zero =>
    intro cur _ _ _ S _ hne hmin_lo hmin_hi
    omega
  | succ count ih =>
    intro cur stream rest heval S hcard hne hmin_lo hmin_hi
    simp only [evalStreamMinLoop] at heval
    have hcur_lt_m : cur < m := lt_of_le_of_lt hmin_lo (S.min' hne).isLt
    simp only [hcur_lt_m, ↓reduceIte] at heval
    cases hstep : evalStream (BinTree.ofList (transformedCoreMasks cores syms))
        (m - (cur + 1)) (1 <<< cur) (cur + 1) (d - 1) stream with
    | none => simp [hstep] at heval
    | some rest1 =>
      simp only [hstep] at heval
      by_cases hmin_eq : (S.min' hne).val = cur
      · have hhi : ∀ k, cur + 1 ≤ k → Nat.testBit (1 <<< cur) k = false := by
          intro k hk
          rw [Nat.testBit_shiftLeft]
          have hne0 : k - cur ≠ 0 := by omega
          simp [testBit_one_ne_zero hne0]
        have hagree : ∀ x : Fin m, x.val < cur + 1 →
            (x ∈ S ↔ Nat.testBit (1 <<< cur) x.val = true) := by
          intro x hx
          by_cases hxeq : x.val = cur
          · have hx_min : x = S.min' hne := Fin.ext (by omega)
            subst hx_min
            simp only [Finset.min'_mem, true_iff, Nat.testBit_shiftLeft]
            rw [hmin_eq]; simp
          · have hx_lt : x.val < cur := by omega
            have hnotmem : x ∉ S := by
              intro hxS
              have hle := Finset.min'_le S x hxS
              have : (S.min' hne).val ≤ x.val := hle
              omega
            rw [Nat.testBit_shiftLeft]
            have hnotle : ¬ cur ≤ x.val := by omega
            simp [hnotmem, hnotle]
        have hrem : (S.filter (fun x : Fin m => cur + 1 ≤ x.val)).card = d - 1 := by
          have hpart : S = insert (S.min' hne) (S.filter (fun x : Fin m => cur + 1 ≤ x.val)) := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_filter]
            constructor
            · intro hxS
              have hle : cur ≤ x.val := hmin_eq ▸ (Finset.min'_le S x hxS)
              by_cases hxeq : x.val = cur
              · left; exact Fin.ext (by omega)
              · right; exact ⟨hxS, by omega⟩
            · rintro (rfl | ⟨hxS, _⟩)
              · exact Finset.min'_mem S hne
              · exact hxS
          have hnotmem : S.min' hne ∉ S.filter (fun x : Fin m => cur + 1 ≤ x.val) := by
            simp [hmin_eq]
          have hcard' := congrArg Finset.card hpart
          rw [hcard, Finset.card_insert_of_notMem hnotmem] at hcard'
          omega
        exact evalStream_sound (m - (cur + 1)) (1 <<< cur) (cur + 1) (d - 1) stream rest1
          (by omega) hstep hhi S hagree hrem
      · have hmin_gt : cur + 1 ≤ (S.min' hne).val := by omega
        exact ih (cur + 1) rest1 rest heval S hcard hne hmin_gt (by omega)

/-- **Soundness of Part 2 (`checkSubsetsRange_sound`)**: if the witness-stream checker
accepts `stream`, then `SubsetsCovered m d cores syms lo hi` holds. -/
theorem checkSubsetsRange_sound {m d lo hi : Nat} {cores : List Nat} {syms : List SymPerm}
    {stream : List Nat}
    (hchk : checkSubsetsRange m d lo hi cores syms stream = true) :
    SubsetsCovered m d cores syms lo hi := by
  unfold checkSubsetsRange at hchk
  intro S hcard hmin
  split_ifs at hchk with hd0
  · rw [Option.isSome_iff_exists] at hchk
    obtain ⟨rest, heval⟩ := hchk
    have hrem : (S.filter (fun x : Fin m => 0 ≤ x.val)).card = 0 := by
      have : S.filter (fun x : Fin m => 0 ≤ x.val) = S := by
        ext x; simp
      rw [this, hcard, hd0]
    exact evalStream_sound m 0 0 0 stream rest (by omega) heval (fun k _ => Nat.zero_testBit k) S
      (fun x hx => absurd hx (Nat.not_lt_zero _)) hrem
  · have hd_pos : 0 < d := by omega
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [Option.isSome_iff_exists] at hchk
    obtain ⟨rest, heval⟩ := hchk
    have hm := hmin hne
    exact evalStreamMinLoop_sound hd_pos (hi - lo) lo stream rest heval S hcard hne hm.1 (by omega)

/-! ## Master Reduction Theorem -/

/-- **Master Reduction Theorem (`markCover_no_packing_of_cores`)**:
From `2 * ownRad < U`, Part 1 strip-cover coverage over `[0, qT]` with swap-closed marks,
Part 2 verified `D₄` symmetries and `(marks.length - n)`-subset subsumption, and the
impossibility of every C4-Voronoi core packing in `cores`, conclude that no valid packing
of `n` unit squares fits in `[0, 2H/U]²`. -/
theorem markCover_no_packing_of_cores
    (n H U ownRad qT : Nat)
    (marks : List (Int × Int))
    (cores : List Nat)
    (syms : List SymPerm)
    (hU : 0 < U)
    (hqT : 0 < qT)
    (hown : 2 * ownRad < U)
    (hswap : checkMarksSwapClosed marks = true)
    (hstrip : RangeStripCovered H U ownRad qT marks 0 qT)
    (hsyms : ∀ sp ∈ syms, checkSymPerm marks sp = true)
    (hsub : SubsetsCovered marks.length (marks.length - n) cores syms 0 marks.length)
    (hcores : ∀ coreMask ∈ cores, ¬ ValidCorePackingC4 H U ownRad marks coreMask) :
    NoPacking n ((2 * H : ℝ) / (U : ℝ)) := by
  intro hpack
  obtain ⟨f, hcont, hdisj⟩ := hpack
  let L : ℝ := (2 * H : ℝ) / (U : ℝ)
  have hfull := hstrip.full_cover hqT hswap
  -- Step 1: Every square f i chooses a globally C4-Voronoi minimal mark owner i
  have hex_owner : ∀ i : Fin n, ∃ k : Fin marks.length,
      sqLinfDist (f i) (markWorldX H U marks[k]) (markWorldY H U marks[k]) ≤
        (ownRad : ℝ) / (U : ℝ) ∧
      ∀ j : Fin marks.length,
        sqLinfDist (f i) (markWorldX H U marks[k]) (markWorldY H U marks[k]) ≤
        sqLinfDist (f i) (markWorldX H U marks[j]) (markWorldY H U marks[j]) := by
    intro i
    obtain ⟨k0, hk0⟩ := hfull (f i) (hcont i)
    have hne : (Finset.univ : Finset (Fin marks.length)).Nonempty := ⟨k0, Finset.mem_univ k0⟩
    obtain ⟨kmin, _, hkmin⟩ := Finset.exists_min_image Finset.univ
      (fun j : Fin marks.length =>
        sqLinfDist (f i) (markWorldX H U marks[j]) (markWorldY H U marks[j])) hne
    refine ⟨kmin, le_trans (hkmin k0 (Finset.mem_univ k0)) hk0, ?_⟩
    intro j
    exact hkmin j (Finset.mem_univ j)
  choose owner hown_rad hown_min using hex_owner
  -- Step 2: Ownership is injective because ownRad / U < 1 / 2 puts the mark in openSquare (f i)
  have hrad_lt : (ownRad : ℝ) / (U : ℝ) < 1 / 2 := by
    have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU
    have hown_r : 2 * (ownRad : ℝ) < (U : ℝ) := by exact_mod_cast hown
    rw [div_lt_div_iff₀ hU_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have howner_inj : Function.Injective owner := by
    intro i j hij
    by_contra hne
    have hpi : (markWorldX H U marks[owner i], markWorldY H U marks[owner i]) ∈ openSquare (f i) :=
      mem_openSquare_of_linfDist_lt (lt_of_le_of_lt (hown_rad i) hrad_lt)
    have hpj : (markWorldX H U marks[owner i], markWorldY H U marks[owner i]) ∈ openSquare (f j) := by
      have hmk : marks[owner i] = marks[owner j] :=
        congrArg (fun k : Fin marks.length => marks[k]) hij
      rw [hmk]
      exact mem_openSquare_of_linfDist_lt (lt_of_le_of_lt (hown_rad j) hrad_lt)
    exact Set.disjoint_left.mp (hdisj i j hne) hpi hpj
  -- Step 3: Uncovered marks form a (marks.length - n)-subset S of Fin marks.length
  let owned : Finset (Fin marks.length) := Finset.univ.image owner
  let uncov : Finset (Fin marks.length) := Finset.univ \ owned
  have howned_card : owned.card = n := by
    rw [Finset.card_image_of_injective _ howner_inj, Finset.card_fin]
  have huncov_card : uncov.card = marks.length - n := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, howned_card]
  -- Step 4: Part 2 finds sp ∈ syms and coreMask ∈ cores with g(coreMask) disjoint from uncov
  obtain ⟨sp, hsp_mem, coreMask, hcore_mem, hdisj_core⟩ :=
    hsub uncov huncov_card (fun h => ⟨Nat.zero_le _, (uncov.min' h).isLt⟩)
  obtain ⟨σ, hσ_perm, hσ_marks⟩ := checkSymPerm_sound (hsyms sp hsp_mem)
  -- Step 5: Every bit i of coreMask has σ i owned by some square f idx
  have howned_core : ∀ i : {i : Fin marks.length // Nat.testBit coreMask i.val = true},
      ∃ idx : Fin n, owner idx = σ i.1 := by
    intro i
    have hbit_trans : Nat.testBit (applyPermToMask sp.perm coreMask) (σ i.1).val = true :=
      testBit_applyPermToMask (hσ_perm i.1) i.2
    have hnot_uncov : σ i.1 ∉ uncov := hdisj_core (σ i.1) hbit_trans
    have hmem_owned : σ i.1 ∈ owned := by
      by_contra hnot
      exact hnot_uncov (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
    obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp hmem_owned
    exact ⟨idx, hidx⟩
  choose sqIdx hsqIdx using howned_core
  -- Step 6: Transform the owning squares by sp.applySquareInv to get ValidCorePackingC4
  apply hcores coreMask hcore_mem
  refine ⟨fun i => sp.applySquareInv L (f (sqIdx i)), ?_, ?_, ?_, ?_⟩
  · intro i
    exact sp.applySquareInv_containedIn L (hcont (sqIdx i))
  · intro i j hij
    have hidx_ne : sqIdx i ≠ sqIdx j := by
      intro heq
      have hσ_eq : σ i.1 = σ j.1 := by rw [← hsqIdx i, ← hsqIdx j, heq]
      exact hij (Subtype.ext (σ.injective hσ_eq))
    exact sp.applySquareInv_interiorDisjoint L (hdisj _ _ hidx_ne)
  · intro i
    have hpt := sp.applyPoint_markWorld H U marks[i.1]
    have hdist : sqLinfDist (sp.applySquareInv L (f (sqIdx i)))
        (markWorldX H U marks[i.1]) (markWorldY H U marks[i.1]) =
        sqLinfDist (f (sqIdx i))
        (markWorldX H U marks[σ i.1]) (markWorldY H U marks[σ i.1]) := by
      rw [sp.sqLinfDist_applySquareInv L (f (sqIdx i))
        (markWorldX H U marks[i.1], markWorldY H U marks[i.1])]
      dsimp only [L]
      rw [hpt, ← hσ_marks i.1]
    have hmk : marks[σ i.1] = marks[owner (sqIdx i)] :=
      congrArg (fun k : Fin marks.length => marks[k]) (hsqIdx i).symm
    rw [hdist, hmk]
    exact hown_rad (sqIdx i)
  · intro i j
    have hpti := sp.applyPoint_markWorld H U marks[i.1]
    have hptj := sp.applyPoint_markWorld H U marks[j]
    have hdist_i : sqLinfDist (sp.applySquareInv L (f (sqIdx i)))
        (markWorldX H U marks[i.1]) (markWorldY H U marks[i.1]) =
        sqLinfDist (f (sqIdx i))
        (markWorldX H U marks[σ i.1]) (markWorldY H U marks[σ i.1]) := by
      rw [sp.sqLinfDist_applySquareInv L (f (sqIdx i))
        (markWorldX H U marks[i.1], markWorldY H U marks[i.1])]
      dsimp only [L]
      rw [hpti, ← hσ_marks i.1]
    have hdist_j : sqLinfDist (sp.applySquareInv L (f (sqIdx i)))
        (markWorldX H U marks[j]) (markWorldY H U marks[j]) =
        sqLinfDist (f (sqIdx i))
        (markWorldX H U marks[σ j]) (markWorldY H U marks[σ j]) := by
      rw [sp.sqLinfDist_applySquareInv L (f (sqIdx i))
        (markWorldX H U marks[j], markWorldY H U marks[j])]
      dsimp only [L]
      rw [hptj, ← hσ_marks j]
    have hmk : marks[σ i.1] = marks[owner (sqIdx i)] :=
      congrArg (fun k : Fin marks.length => marks[k]) (hsqIdx i).symm
    rw [hdist_i, hdist_j, hmk]
    exact hown_min (sqIdx i) (σ j)

end Squares.Lower
