import Squares.Upper.Sqrt2

/-!
# Exact Zero-Padding Algebraic Packing for `n = 200`

Proves `ValidPacking 200 ((9 : ℝ) + 4 * Real.sqrt 2)` in `(1/4) ℤ[√2]` with angles `{0°, 45°}`,
verified in Lean's kernel via `Squares.Upper.checkSqrt2Packing`.
-/

namespace Squares.Cases.N200

open Squares Squares.Upper

private def La : Int := 36
private def Lb : Int := 16

private def squaresChunk0 : List Sqrt2Square := [
  ⟨2, 0, 2, 0, false⟩,
  ⟨2, 0, 6, 0, false⟩,
  ⟨2, 0, 10, 0, false⟩,
  ⟨2, 0, 14, 0, false⟩,
  ⟨2, 0, 18, 0, false⟩,
  ⟨2, 0, 22, 0, false⟩,
  ⟨2, 0, 26, 0, false⟩,
  ⟨2, 0, 10, 16, false⟩,
  ⟨2, 0, 14, 16, false⟩,
  ⟨2, 0, 18, 16, false⟩,
  ⟨2, 0, 22, 16, false⟩,
  ⟨2, 0, 26, 16, false⟩,
  ⟨2, 0, 30, 16, false⟩,
  ⟨2, 0, 34, 16, false⟩,
  ⟨6, 0, 2, 0, false⟩,
  ⟨6, 0, 6, 0, false⟩,
  ⟨6, 0, 10, 0, false⟩,
  ⟨6, 0, 14, 0, false⟩,
  ⟨6, 0, 18, 0, false⟩,
  ⟨6, 0, 22, 0, false⟩,
  ⟨6, 0, 26, 0, false⟩,
  ⟨6, 0, 10, 16, false⟩,
  ⟨6, 0, 14, 16, false⟩,
  ⟨6, 0, 18, 16, false⟩,
  ⟨6, 0, 22, 16, false⟩,
  ⟨6, 0, 26, 16, false⟩,
  ⟨6, 0, 30, 16, false⟩,
  ⟨6, 0, 34, 16, false⟩,
  ⟨18, (-6), 18, 8, true⟩,
  ⟨10, 0, 2, 0, false⟩,
  ⟨10, 0, 6, 0, false⟩,
  ⟨10, 0, 10, 0, false⟩,
  ⟨10, 0, 14, 0, false⟩,
  ⟨10, 0, 18, 0, false⟩,
  ⟨10, 0, 22, 0, false⟩,
  ⟨10, 0, 14, 16, false⟩,
  ⟨10, 0, 18, 16, false⟩,
  ⟨10, 0, 22, 16, false⟩,
  ⟨10, 0, 26, 16, false⟩,
  ⟨10, 0, 30, 16, false⟩,
  ⟨10, 0, 34, 16, false⟩,
  ⟨18, (-4), 18, 6, true⟩,
  ⟨18, (-4), 18, 10, true⟩,
  ⟨14, 0, 2, 0, false⟩,
  ⟨14, 0, 6, 0, false⟩,
  ⟨14, 0, 10, 0, false⟩,
  ⟨14, 0, 14, 0, false⟩,
  ⟨14, 0, 18, 0, false⟩,
  ⟨14, 0, 18, 16, false⟩,
  ⟨14, 0, 22, 16, false⟩
]

private def squaresChunk1 : List Sqrt2Square := [
  ⟨14, 0, 26, 16, false⟩,
  ⟨14, 0, 30, 16, false⟩,
  ⟨14, 0, 34, 16, false⟩,
  ⟨18, (-2), 18, 4, true⟩,
  ⟨18, (-2), 18, 8, true⟩,
  ⟨18, (-2), 18, 12, true⟩,
  ⟨18, 0, 18, 2, true⟩,
  ⟨18, 0, 18, 6, true⟩,
  ⟨18, 0, 18, 10, true⟩,
  ⟨18, 0, 18, 14, true⟩,
  ⟨18, 0, 2, 0, false⟩,
  ⟨18, 0, 6, 0, false⟩,
  ⟨18, 0, 10, 0, false⟩,
  ⟨18, 0, 14, 0, false⟩,
  ⟨18, 0, 22, 16, false⟩,
  ⟨18, 0, 26, 16, false⟩,
  ⟨18, 0, 30, 16, false⟩,
  ⟨18, 0, 34, 16, false⟩,
  ⟨18, 2, 18, 0, true⟩,
  ⟨18, 2, 18, 4, true⟩,
  ⟨18, 2, 18, 8, true⟩,
  ⟨18, 2, 18, 12, true⟩,
  ⟨18, 2, 18, 16, true⟩,
  ⟨22, 0, 2, 0, false⟩,
  ⟨22, 0, 6, 0, false⟩,
  ⟨22, 0, 10, 0, false⟩,
  ⟨22, 0, 26, 16, false⟩,
  ⟨22, 0, 30, 16, false⟩,
  ⟨22, 0, 34, 16, false⟩,
  ⟨18, 4, 18, (-2), true⟩,
  ⟨18, 4, 18, 2, true⟩,
  ⟨18, 4, 18, 6, true⟩,
  ⟨18, 4, 18, 10, true⟩,
  ⟨18, 4, 18, 14, true⟩,
  ⟨18, 4, 18, 18, true⟩,
  ⟨18, 6, 18, (-4), true⟩,
  ⟨18, 6, 18, 0, true⟩,
  ⟨18, 6, 18, 4, true⟩,
  ⟨18, 6, 18, 8, true⟩,
  ⟨18, 6, 18, 12, true⟩,
  ⟨18, 6, 18, 16, true⟩,
  ⟨18, 6, 18, 20, true⟩,
  ⟨26, 0, 2, 0, false⟩,
  ⟨26, 0, 6, 0, false⟩,
  ⟨26, 0, 30, 16, false⟩,
  ⟨26, 0, 34, 16, false⟩,
  ⟨18, 8, 18, (-6), true⟩,
  ⟨18, 8, 18, (-2), true⟩,
  ⟨18, 8, 18, 2, true⟩,
  ⟨18, 8, 18, 6, true⟩
]

private def squaresChunk2 : List Sqrt2Square := [
  ⟨18, 8, 18, 10, true⟩,
  ⟨18, 8, 18, 14, true⟩,
  ⟨18, 8, 18, 18, true⟩,
  ⟨18, 8, 18, 22, true⟩,
  ⟨18, 10, 18, (-4), true⟩,
  ⟨18, 10, 18, 0, true⟩,
  ⟨18, 10, 18, 4, true⟩,
  ⟨18, 10, 18, 8, true⟩,
  ⟨18, 10, 18, 12, true⟩,
  ⟨18, 10, 18, 16, true⟩,
  ⟨18, 10, 18, 20, true⟩,
  ⟨10, 16, 2, 0, false⟩,
  ⟨10, 16, 6, 0, false⟩,
  ⟨10, 16, 30, 16, false⟩,
  ⟨10, 16, 34, 16, false⟩,
  ⟨18, 12, 18, (-2), true⟩,
  ⟨18, 12, 18, 2, true⟩,
  ⟨18, 12, 18, 6, true⟩,
  ⟨18, 12, 18, 10, true⟩,
  ⟨18, 12, 18, 14, true⟩,
  ⟨18, 12, 18, 18, true⟩,
  ⟨14, 16, 2, 0, false⟩,
  ⟨14, 16, 6, 0, false⟩,
  ⟨14, 16, 10, 0, false⟩,
  ⟨14, 16, 26, 16, false⟩,
  ⟨14, 16, 30, 16, false⟩,
  ⟨14, 16, 34, 16, false⟩,
  ⟨18, 14, 18, 0, true⟩,
  ⟨18, 14, 18, 4, true⟩,
  ⟨18, 14, 18, 8, true⟩,
  ⟨18, 14, 18, 12, true⟩,
  ⟨18, 14, 18, 16, true⟩,
  ⟨18, 16, 18, 2, true⟩,
  ⟨18, 16, 18, 6, true⟩,
  ⟨18, 16, 18, 10, true⟩,
  ⟨18, 16, 18, 14, true⟩,
  ⟨18, 16, 2, 0, false⟩,
  ⟨18, 16, 6, 0, false⟩,
  ⟨18, 16, 10, 0, false⟩,
  ⟨18, 16, 14, 0, false⟩,
  ⟨18, 16, 22, 16, false⟩,
  ⟨18, 16, 26, 16, false⟩,
  ⟨18, 16, 30, 16, false⟩,
  ⟨18, 16, 34, 16, false⟩,
  ⟨18, 18, 18, 4, true⟩,
  ⟨18, 18, 18, 8, true⟩,
  ⟨18, 18, 18, 12, true⟩,
  ⟨22, 16, 2, 0, false⟩,
  ⟨22, 16, 6, 0, false⟩,
  ⟨22, 16, 10, 0, false⟩
]

private def squaresChunk3 : List Sqrt2Square := [
  ⟨22, 16, 14, 0, false⟩,
  ⟨22, 16, 18, 0, false⟩,
  ⟨22, 16, 18, 16, false⟩,
  ⟨22, 16, 22, 16, false⟩,
  ⟨22, 16, 26, 16, false⟩,
  ⟨22, 16, 30, 16, false⟩,
  ⟨22, 16, 34, 16, false⟩,
  ⟨18, 20, 18, 6, true⟩,
  ⟨18, 20, 18, 10, true⟩,
  ⟨18, 22, 18, 8, true⟩,
  ⟨26, 16, 2, 0, false⟩,
  ⟨26, 16, 6, 0, false⟩,
  ⟨26, 16, 10, 0, false⟩,
  ⟨26, 16, 14, 0, false⟩,
  ⟨26, 16, 18, 0, false⟩,
  ⟨26, 16, 22, 0, false⟩,
  ⟨26, 16, 14, 16, false⟩,
  ⟨26, 16, 18, 16, false⟩,
  ⟨26, 16, 22, 16, false⟩,
  ⟨26, 16, 26, 16, false⟩,
  ⟨26, 16, 30, 16, false⟩,
  ⟨26, 16, 34, 16, false⟩,
  ⟨30, 16, 2, 0, false⟩,
  ⟨30, 16, 6, 0, false⟩,
  ⟨30, 16, 10, 0, false⟩,
  ⟨30, 16, 14, 0, false⟩,
  ⟨30, 16, 18, 0, false⟩,
  ⟨30, 16, 22, 0, false⟩,
  ⟨30, 16, 26, 0, false⟩,
  ⟨30, 16, 10, 16, false⟩,
  ⟨30, 16, 14, 16, false⟩,
  ⟨30, 16, 18, 16, false⟩,
  ⟨30, 16, 22, 16, false⟩,
  ⟨30, 16, 26, 16, false⟩,
  ⟨30, 16, 30, 16, false⟩,
  ⟨30, 16, 34, 16, false⟩,
  ⟨34, 16, 2, 0, false⟩,
  ⟨34, 16, 6, 0, false⟩,
  ⟨34, 16, 10, 0, false⟩,
  ⟨34, 16, 14, 0, false⟩,
  ⟨34, 16, 18, 0, false⟩,
  ⟨34, 16, 22, 0, false⟩,
  ⟨34, 16, 26, 0, false⟩,
  ⟨34, 16, 10, 16, false⟩,
  ⟨34, 16, 14, 16, false⟩,
  ⟨34, 16, 18, 16, false⟩,
  ⟨34, 16, 22, 16, false⟩,
  ⟨34, 16, 26, 16, false⟩,
  ⟨34, 16, 30, 16, false⟩,
  ⟨34, 16, 34, 16, false⟩
]

private def squares : List Sqrt2Square :=
  squaresChunk0 ++ squaresChunk1 ++ squaresChunk2 ++ squaresChunk3

private theorem squares_length : squares.length = 200 := by
  simp only [squares, List.length_append]
  rfl

set_option maxRecDepth 4096 in
private theorem check_ok : checkSqrt2Packing La Lb squares = true := by
  decide

/-- Exact zero-padding upper bound for `n = 200`: `s(200) ≤ (9 : ℝ) + 4 * Real.sqrt 2`. -/
theorem packing_n200 :
    ValidPacking 200 ((9 : ℝ) + 4 * Real.sqrt 2) := by
  have h := checkSqrt2Packing_sound La Lb squares check_ok
  rw [squares_length] at h
  have hL : (((La : ℝ) + (Lb : ℝ) * Real.sqrt 2) / 4) = ((9 : ℝ) + 4 * Real.sqrt 2) := by
    simp only [La, Lb]
    push_cast
    ring
  rw [hL] at h
  exact h

end Squares.Cases.N200
