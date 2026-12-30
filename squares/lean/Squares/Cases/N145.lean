import Squares.Upper.Sqrt2

/-!
# Exact Zero-Padding Algebraic Packing for `n = 145`

Proves `ValidPacking 145 ((9 : ℝ) + 5 * Real.sqrt 2 / 2)` in `(1/4) ℤ[√2]` with angles `{0°, 45°}`,
verified in Lean's kernel via `Squares.Upper.checkSqrt2Packing`.
-/

namespace Squares.Cases.N145

open Squares Squares.Upper

private def La : Int := 36
private def Lb : Int := 10

private def squaresChunk0 : List Sqrt2Square := [
  ⟨2, 0, 2, 0, false⟩,
  ⟨2, 0, 6, 0, false⟩,
  ⟨2, 0, 10, 0, false⟩,
  ⟨2, 0, 14, 0, false⟩,
  ⟨2, 0, 18, 0, false⟩,
  ⟨2, 0, 22, 0, false⟩,
  ⟨2, 0, 14, 10, false⟩,
  ⟨2, 0, 18, 10, false⟩,
  ⟨2, 0, 22, 10, false⟩,
  ⟨2, 0, 26, 10, false⟩,
  ⟨2, 0, 30, 10, false⟩,
  ⟨2, 0, 34, 10, false⟩,
  ⟨6, 0, 2, 0, false⟩,
  ⟨6, 0, 6, 0, false⟩,
  ⟨6, 0, 10, 0, false⟩,
  ⟨6, 0, 14, 0, false⟩,
  ⟨6, 0, 18, 0, false⟩,
  ⟨6, 0, 22, 0, false⟩,
  ⟨6, 0, 14, 10, false⟩,
  ⟨6, 0, 18, 10, false⟩,
  ⟨6, 0, 22, 10, false⟩,
  ⟨6, 0, 26, 10, false⟩,
  ⟨6, 0, 30, 10, false⟩,
  ⟨6, 0, 34, 10, false⟩,
  ⟨10, 0, 2, 0, false⟩,
  ⟨10, 0, 6, 0, false⟩,
  ⟨10, 0, 10, 0, false⟩,
  ⟨10, 0, 14, 0, false⟩,
  ⟨10, 0, 18, 0, false⟩,
  ⟨10, 0, 22, 0, false⟩,
  ⟨10, 0, 14, 10, false⟩,
  ⟨10, 0, 18, 10, false⟩,
  ⟨10, 0, 22, 10, false⟩,
  ⟨10, 0, 26, 10, false⟩,
  ⟨10, 0, 30, 10, false⟩,
  ⟨10, 0, 34, 10, false⟩,
  ⟨18, (-3), 18, 5, true⟩,
  ⟨14, 0, 2, 0, false⟩,
  ⟨14, 0, 6, 0, false⟩,
  ⟨14, 0, 10, 0, false⟩,
  ⟨14, 0, 14, 0, false⟩,
  ⟨14, 0, 18, 0, false⟩,
  ⟨14, 0, 18, 10, false⟩,
  ⟨14, 0, 22, 10, false⟩,
  ⟨14, 0, 26, 10, false⟩,
  ⟨14, 0, 30, 10, false⟩,
  ⟨14, 0, 34, 10, false⟩,
  ⟨18, (-1), 18, 3, true⟩,
  ⟨18, (-1), 18, 7, true⟩,
  ⟨18, 0, 2, 0, false⟩
]

private def squaresChunk1 : List Sqrt2Square := [
  ⟨18, 0, 6, 0, false⟩,
  ⟨18, 0, 10, 0, false⟩,
  ⟨18, 0, 14, 0, false⟩,
  ⟨18, 0, 22, 10, false⟩,
  ⟨18, 0, 26, 10, false⟩,
  ⟨18, 0, 30, 10, false⟩,
  ⟨18, 0, 34, 10, false⟩,
  ⟨18, 1, 18, 1, true⟩,
  ⟨18, 1, 18, 5, true⟩,
  ⟨18, 1, 18, 9, true⟩,
  ⟨18, 3, 18, (-1), true⟩,
  ⟨18, 3, 18, 3, true⟩,
  ⟨18, 3, 18, 7, true⟩,
  ⟨18, 3, 18, 11, true⟩,
  ⟨22, 0, 2, 0, false⟩,
  ⟨22, 0, 6, 0, false⟩,
  ⟨22, 0, 10, 0, false⟩,
  ⟨22, 0, 26, 10, false⟩,
  ⟨22, 0, 30, 10, false⟩,
  ⟨22, 0, 34, 10, false⟩,
  ⟨18, 5, 18, (-3), true⟩,
  ⟨18, 5, 18, 1, true⟩,
  ⟨18, 5, 18, 5, true⟩,
  ⟨18, 5, 18, 9, true⟩,
  ⟨18, 5, 18, 13, true⟩,
  ⟨18, 7, 18, (-1), true⟩,
  ⟨18, 7, 18, 3, true⟩,
  ⟨18, 7, 18, 7, true⟩,
  ⟨18, 7, 18, 11, true⟩,
  ⟨14, 10, 2, 0, false⟩,
  ⟨14, 10, 6, 0, false⟩,
  ⟨14, 10, 10, 0, false⟩,
  ⟨14, 10, 26, 10, false⟩,
  ⟨14, 10, 30, 10, false⟩,
  ⟨14, 10, 34, 10, false⟩,
  ⟨18, 9, 18, 1, true⟩,
  ⟨18, 9, 18, 5, true⟩,
  ⟨18, 9, 18, 9, true⟩,
  ⟨18, 10, 2, 0, false⟩,
  ⟨18, 10, 6, 0, false⟩,
  ⟨18, 10, 10, 0, false⟩,
  ⟨18, 10, 14, 0, false⟩,
  ⟨18, 10, 22, 10, false⟩,
  ⟨18, 10, 26, 10, false⟩,
  ⟨18, 10, 30, 10, false⟩,
  ⟨18, 10, 34, 10, false⟩,
  ⟨18, 11, 18, 3, true⟩,
  ⟨18, 11, 18, 7, true⟩,
  ⟨18, 13, 18, 5, true⟩,
  ⟨22, 10, 2, 0, false⟩
]

private def squaresChunk2 : List Sqrt2Square := [
  ⟨22, 10, 6, 0, false⟩,
  ⟨22, 10, 10, 0, false⟩,
  ⟨22, 10, 14, 0, false⟩,
  ⟨22, 10, 18, 0, false⟩,
  ⟨22, 10, 18, 10, false⟩,
  ⟨22, 10, 22, 10, false⟩,
  ⟨22, 10, 26, 10, false⟩,
  ⟨22, 10, 30, 10, false⟩,
  ⟨22, 10, 34, 10, false⟩,
  ⟨26, 10, 2, 0, false⟩,
  ⟨26, 10, 6, 0, false⟩,
  ⟨26, 10, 10, 0, false⟩,
  ⟨26, 10, 14, 0, false⟩,
  ⟨26, 10, 18, 0, false⟩,
  ⟨26, 10, 22, 0, false⟩,
  ⟨26, 10, 14, 10, false⟩,
  ⟨26, 10, 18, 10, false⟩,
  ⟨26, 10, 22, 10, false⟩,
  ⟨26, 10, 26, 10, false⟩,
  ⟨26, 10, 30, 10, false⟩,
  ⟨26, 10, 34, 10, false⟩,
  ⟨30, 10, 2, 0, false⟩,
  ⟨30, 10, 6, 0, false⟩,
  ⟨30, 10, 10, 0, false⟩,
  ⟨30, 10, 14, 0, false⟩,
  ⟨30, 10, 18, 0, false⟩,
  ⟨30, 10, 22, 0, false⟩,
  ⟨30, 10, 14, 10, false⟩,
  ⟨30, 10, 18, 10, false⟩,
  ⟨30, 10, 22, 10, false⟩,
  ⟨30, 10, 26, 10, false⟩,
  ⟨30, 10, 30, 10, false⟩,
  ⟨30, 10, 34, 10, false⟩,
  ⟨34, 10, 2, 0, false⟩,
  ⟨34, 10, 6, 0, false⟩,
  ⟨34, 10, 10, 0, false⟩,
  ⟨34, 10, 14, 0, false⟩,
  ⟨34, 10, 18, 0, false⟩,
  ⟨34, 10, 22, 0, false⟩,
  ⟨34, 10, 14, 10, false⟩,
  ⟨34, 10, 18, 10, false⟩,
  ⟨34, 10, 22, 10, false⟩,
  ⟨34, 10, 26, 10, false⟩,
  ⟨34, 10, 30, 10, false⟩,
  ⟨34, 10, 34, 10, false⟩
]

private def squares : List Sqrt2Square :=
  squaresChunk0 ++ squaresChunk1 ++ squaresChunk2

private theorem squares_length : squares.length = 145 := by
  simp only [squares, List.length_append]
  rfl

set_option maxRecDepth 4096 in
private theorem check_ok : checkSqrt2Packing La Lb squares = true := by
  decide

/-- Exact zero-padding upper bound for `n = 145`: `s(145) ≤ (9 : ℝ) + 5 * Real.sqrt 2 / 2`. -/
theorem packing_n145 :
    ValidPacking 145 ((9 : ℝ) + 5 * Real.sqrt 2 / 2) := by
  have h := checkSqrt2Packing_sound La Lb squares check_ok
  rw [squares_length] at h
  have hL : (((La : ℝ) + (Lb : ℝ) * Real.sqrt 2) / 4) = ((9 : ℝ) + 5 * Real.sqrt 2 / 2) := by
    simp only [La, Lb]
    push_cast
    ring
  rw [hL] at h
  exact h

end Squares.Cases.N145
