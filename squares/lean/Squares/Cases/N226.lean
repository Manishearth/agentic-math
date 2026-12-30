import Squares.Upper.Sqrt2

/-!
# Exact Zero-Padding Algebraic Packing for `n = 226`

Proves `ValidPacking 226 ((12 : ℝ) + 5 * Real.sqrt 2 / 2)` in `(1/4) ℤ[√2]` with angles `{0°, 45°}`,
verified in Lean's kernel via `Squares.Upper.checkSqrt2Packing`.
-/

namespace Squares.Cases.N226

open Squares Squares.Upper

private def La : Int := 48
private def Lb : Int := 10

private def squaresChunk0 : List Sqrt2Square := [
  ⟨2, 0, 2, 0, false⟩,
  ⟨2, 0, 6, 0, false⟩,
  ⟨2, 0, 10, 0, false⟩,
  ⟨2, 0, 14, 0, false⟩,
  ⟨2, 0, 18, 0, false⟩,
  ⟨2, 0, 22, 0, false⟩,
  ⟨2, 0, 26, 0, false⟩,
  ⟨2, 0, 18, 10, false⟩,
  ⟨2, 0, 22, 10, false⟩,
  ⟨2, 0, 26, 10, false⟩,
  ⟨2, 0, 30, 10, false⟩,
  ⟨2, 0, 34, 10, false⟩,
  ⟨2, 0, 38, 10, false⟩,
  ⟨2, 0, 42, 10, false⟩,
  ⟨2, 0, 46, 10, false⟩,
  ⟨6, 0, 2, 0, false⟩,
  ⟨6, 0, 6, 0, false⟩,
  ⟨6, 0, 10, 0, false⟩,
  ⟨6, 0, 14, 0, false⟩,
  ⟨6, 0, 18, 0, false⟩,
  ⟨6, 0, 22, 0, false⟩,
  ⟨6, 0, 26, 0, false⟩,
  ⟨6, 0, 18, 10, false⟩,
  ⟨6, 0, 22, 10, false⟩,
  ⟨6, 0, 26, 10, false⟩,
  ⟨6, 0, 30, 10, false⟩,
  ⟨6, 0, 34, 10, false⟩,
  ⟨6, 0, 38, 10, false⟩,
  ⟨6, 0, 42, 10, false⟩,
  ⟨6, 0, 46, 10, false⟩,
  ⟨10, 0, 2, 0, false⟩,
  ⟨10, 0, 6, 0, false⟩,
  ⟨10, 0, 10, 0, false⟩,
  ⟨10, 0, 14, 0, false⟩,
  ⟨10, 0, 18, 0, false⟩,
  ⟨10, 0, 22, 0, false⟩,
  ⟨10, 0, 26, 0, false⟩,
  ⟨10, 0, 18, 10, false⟩,
  ⟨10, 0, 22, 10, false⟩,
  ⟨10, 0, 26, 10, false⟩,
  ⟨10, 0, 30, 10, false⟩,
  ⟨10, 0, 34, 10, false⟩,
  ⟨10, 0, 38, 10, false⟩,
  ⟨10, 0, 42, 10, false⟩,
  ⟨10, 0, 46, 10, false⟩,
  ⟨14, 0, 2, 0, false⟩,
  ⟨14, 0, 6, 0, false⟩,
  ⟨14, 0, 10, 0, false⟩,
  ⟨14, 0, 14, 0, false⟩,
  ⟨14, 0, 18, 0, false⟩
]

private def squaresChunk1 : List Sqrt2Square := [
  ⟨14, 0, 22, 0, false⟩,
  ⟨14, 0, 26, 0, false⟩,
  ⟨14, 0, 18, 10, false⟩,
  ⟨14, 0, 22, 10, false⟩,
  ⟨14, 0, 26, 10, false⟩,
  ⟨14, 0, 30, 10, false⟩,
  ⟨14, 0, 34, 10, false⟩,
  ⟨14, 0, 38, 10, false⟩,
  ⟨14, 0, 42, 10, false⟩,
  ⟨14, 0, 46, 10, false⟩,
  ⟨22, (-3), 22, 5, true⟩,
  ⟨18, 0, 2, 0, false⟩,
  ⟨18, 0, 6, 0, false⟩,
  ⟨18, 0, 10, 0, false⟩,
  ⟨18, 0, 14, 0, false⟩,
  ⟨18, 0, 18, 0, false⟩,
  ⟨18, 0, 22, 0, false⟩,
  ⟨18, 0, 22, 10, false⟩,
  ⟨18, 0, 26, 10, false⟩,
  ⟨18, 0, 30, 10, false⟩,
  ⟨18, 0, 34, 10, false⟩,
  ⟨18, 0, 38, 10, false⟩,
  ⟨18, 0, 42, 10, false⟩,
  ⟨18, 0, 46, 10, false⟩,
  ⟨22, (-1), 22, 3, true⟩,
  ⟨22, (-1), 22, 7, true⟩,
  ⟨22, 0, 2, 0, false⟩,
  ⟨22, 0, 6, 0, false⟩,
  ⟨22, 0, 10, 0, false⟩,
  ⟨22, 0, 14, 0, false⟩,
  ⟨22, 0, 18, 0, false⟩,
  ⟨22, 0, 26, 10, false⟩,
  ⟨22, 0, 30, 10, false⟩,
  ⟨22, 0, 34, 10, false⟩,
  ⟨22, 0, 38, 10, false⟩,
  ⟨22, 0, 42, 10, false⟩,
  ⟨22, 0, 46, 10, false⟩,
  ⟨22, 1, 22, 1, true⟩,
  ⟨22, 1, 22, 5, true⟩,
  ⟨22, 1, 22, 9, true⟩,
  ⟨22, 3, 22, (-1), true⟩,
  ⟨22, 3, 22, 3, true⟩,
  ⟨22, 3, 22, 7, true⟩,
  ⟨22, 3, 22, 11, true⟩,
  ⟨26, 0, 2, 0, false⟩,
  ⟨26, 0, 6, 0, false⟩,
  ⟨26, 0, 10, 0, false⟩,
  ⟨26, 0, 14, 0, false⟩,
  ⟨26, 0, 30, 10, false⟩,
  ⟨26, 0, 34, 10, false⟩
]

private def squaresChunk2 : List Sqrt2Square := [
  ⟨26, 0, 38, 10, false⟩,
  ⟨26, 0, 42, 10, false⟩,
  ⟨26, 0, 46, 10, false⟩,
  ⟨22, 5, 22, (-3), true⟩,
  ⟨22, 5, 22, 1, true⟩,
  ⟨22, 5, 22, 5, true⟩,
  ⟨22, 5, 22, 9, true⟩,
  ⟨22, 5, 22, 13, true⟩,
  ⟨22, 7, 22, (-1), true⟩,
  ⟨22, 7, 22, 3, true⟩,
  ⟨22, 7, 22, 7, true⟩,
  ⟨22, 7, 22, 11, true⟩,
  ⟨18, 10, 2, 0, false⟩,
  ⟨18, 10, 6, 0, false⟩,
  ⟨18, 10, 10, 0, false⟩,
  ⟨18, 10, 14, 0, false⟩,
  ⟨18, 10, 30, 10, false⟩,
  ⟨18, 10, 34, 10, false⟩,
  ⟨18, 10, 38, 10, false⟩,
  ⟨18, 10, 42, 10, false⟩,
  ⟨18, 10, 46, 10, false⟩,
  ⟨22, 9, 22, 1, true⟩,
  ⟨22, 9, 22, 5, true⟩,
  ⟨22, 9, 22, 9, true⟩,
  ⟨22, 10, 2, 0, false⟩,
  ⟨22, 10, 6, 0, false⟩,
  ⟨22, 10, 10, 0, false⟩,
  ⟨22, 10, 14, 0, false⟩,
  ⟨22, 10, 18, 0, false⟩,
  ⟨22, 10, 26, 10, false⟩,
  ⟨22, 10, 30, 10, false⟩,
  ⟨22, 10, 34, 10, false⟩,
  ⟨22, 10, 38, 10, false⟩,
  ⟨22, 10, 42, 10, false⟩,
  ⟨22, 10, 46, 10, false⟩,
  ⟨22, 11, 22, 3, true⟩,
  ⟨22, 11, 22, 7, true⟩,
  ⟨22, 13, 22, 5, true⟩,
  ⟨26, 10, 2, 0, false⟩,
  ⟨26, 10, 6, 0, false⟩,
  ⟨26, 10, 10, 0, false⟩,
  ⟨26, 10, 14, 0, false⟩,
  ⟨26, 10, 18, 0, false⟩,
  ⟨26, 10, 22, 0, false⟩,
  ⟨26, 10, 22, 10, false⟩,
  ⟨26, 10, 26, 10, false⟩,
  ⟨26, 10, 30, 10, false⟩,
  ⟨26, 10, 34, 10, false⟩,
  ⟨26, 10, 38, 10, false⟩,
  ⟨26, 10, 42, 10, false⟩
]

private def squaresChunk3 : List Sqrt2Square := [
  ⟨26, 10, 46, 10, false⟩,
  ⟨30, 10, 2, 0, false⟩,
  ⟨30, 10, 6, 0, false⟩,
  ⟨30, 10, 10, 0, false⟩,
  ⟨30, 10, 14, 0, false⟩,
  ⟨30, 10, 18, 0, false⟩,
  ⟨30, 10, 22, 0, false⟩,
  ⟨30, 10, 26, 0, false⟩,
  ⟨30, 10, 18, 10, false⟩,
  ⟨30, 10, 22, 10, false⟩,
  ⟨30, 10, 26, 10, false⟩,
  ⟨30, 10, 30, 10, false⟩,
  ⟨30, 10, 34, 10, false⟩,
  ⟨30, 10, 38, 10, false⟩,
  ⟨30, 10, 42, 10, false⟩,
  ⟨30, 10, 46, 10, false⟩,
  ⟨34, 10, 2, 0, false⟩,
  ⟨34, 10, 6, 0, false⟩,
  ⟨34, 10, 10, 0, false⟩,
  ⟨34, 10, 14, 0, false⟩,
  ⟨34, 10, 18, 0, false⟩,
  ⟨34, 10, 22, 0, false⟩,
  ⟨34, 10, 26, 0, false⟩,
  ⟨34, 10, 18, 10, false⟩,
  ⟨34, 10, 22, 10, false⟩,
  ⟨34, 10, 26, 10, false⟩,
  ⟨34, 10, 30, 10, false⟩,
  ⟨34, 10, 34, 10, false⟩,
  ⟨34, 10, 38, 10, false⟩,
  ⟨34, 10, 42, 10, false⟩,
  ⟨34, 10, 46, 10, false⟩,
  ⟨38, 10, 2, 0, false⟩,
  ⟨38, 10, 6, 0, false⟩,
  ⟨38, 10, 10, 0, false⟩,
  ⟨38, 10, 14, 0, false⟩,
  ⟨38, 10, 18, 0, false⟩,
  ⟨38, 10, 22, 0, false⟩,
  ⟨38, 10, 26, 0, false⟩,
  ⟨38, 10, 18, 10, false⟩,
  ⟨38, 10, 22, 10, false⟩,
  ⟨38, 10, 26, 10, false⟩,
  ⟨38, 10, 30, 10, false⟩,
  ⟨38, 10, 34, 10, false⟩,
  ⟨38, 10, 38, 10, false⟩,
  ⟨38, 10, 42, 10, false⟩,
  ⟨38, 10, 46, 10, false⟩,
  ⟨42, 10, 2, 0, false⟩,
  ⟨42, 10, 6, 0, false⟩,
  ⟨42, 10, 10, 0, false⟩,
  ⟨42, 10, 14, 0, false⟩
]

private def squaresChunk4 : List Sqrt2Square := [
  ⟨42, 10, 18, 0, false⟩,
  ⟨42, 10, 22, 0, false⟩,
  ⟨42, 10, 26, 0, false⟩,
  ⟨42, 10, 18, 10, false⟩,
  ⟨42, 10, 22, 10, false⟩,
  ⟨42, 10, 26, 10, false⟩,
  ⟨42, 10, 30, 10, false⟩,
  ⟨42, 10, 34, 10, false⟩,
  ⟨42, 10, 38, 10, false⟩,
  ⟨42, 10, 42, 10, false⟩,
  ⟨42, 10, 46, 10, false⟩,
  ⟨46, 10, 2, 0, false⟩,
  ⟨46, 10, 6, 0, false⟩,
  ⟨46, 10, 10, 0, false⟩,
  ⟨46, 10, 14, 0, false⟩,
  ⟨46, 10, 18, 0, false⟩,
  ⟨46, 10, 22, 0, false⟩,
  ⟨46, 10, 26, 0, false⟩,
  ⟨46, 10, 18, 10, false⟩,
  ⟨46, 10, 22, 10, false⟩,
  ⟨46, 10, 26, 10, false⟩,
  ⟨46, 10, 30, 10, false⟩,
  ⟨46, 10, 34, 10, false⟩,
  ⟨46, 10, 38, 10, false⟩,
  ⟨46, 10, 42, 10, false⟩,
  ⟨46, 10, 46, 10, false⟩
]

private def squares : List Sqrt2Square :=
  squaresChunk0 ++ squaresChunk1 ++ squaresChunk2 ++ squaresChunk3 ++ squaresChunk4

private theorem squares_length : squares.length = 226 := by
  simp only [squares, List.length_append]
  rfl

set_option maxRecDepth 4096 in
private theorem check_ok : checkSqrt2Packing La Lb squares = true := by
  decide

/-- Exact zero-padding upper bound for `n = 226`: `s(226) ≤ (12 : ℝ) + 5 * Real.sqrt 2 / 2`. -/
theorem packing_n226 :
    ValidPacking 226 ((12 : ℝ) + 5 * Real.sqrt 2 / 2) := by
  have h := checkSqrt2Packing_sound La Lb squares check_ok
  rw [squares_length] at h
  have hL : (((La : ℝ) + (Lb : ℝ) * Real.sqrt 2) / 4) = ((12 : ℝ) + 5 * Real.sqrt 2 / 2) := by
    simp only [La, Lb]
    push_cast
    ring
  rw [hL] at h
  exact h

end Squares.Cases.N226
