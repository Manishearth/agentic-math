import Squares.Upper.Sqrt2

/-!
# Exact Zero-Padding Algebraic Packing for `n = 122`

Proves `ValidPacking 122 ((8 : ℝ) + 5 * Real.sqrt 2 / 2)` in `(1/4) ℤ[√2]` with angles `{0°, 45°}`,
verified in Lean's kernel via `Squares.Upper.checkSqrt2Packing`.
-/

namespace Squares.Cases.N122

open Squares Squares.Upper

private def La : Int := 32
private def Lb : Int := 10

private def squaresChunk0 : List Sqrt2Square := [
  ⟨2, 0, 2, 0, false⟩,
  ⟨2, 0, 6, 0, false⟩,
  ⟨2, 0, 10, 0, false⟩,
  ⟨2, 0, 14, 0, false⟩,
  ⟨2, 0, 18, 0, false⟩,
  ⟨2, 0, 10, 10, false⟩,
  ⟨2, 0, 14, 10, false⟩,
  ⟨2, 0, 18, 10, false⟩,
  ⟨2, 0, 22, 10, false⟩,
  ⟨2, 0, 26, 10, false⟩,
  ⟨2, 0, 30, 10, false⟩,
  ⟨6, 0, 2, 0, false⟩,
  ⟨6, 0, 6, 0, false⟩,
  ⟨6, 0, 10, 0, false⟩,
  ⟨6, 0, 14, 0, false⟩,
  ⟨6, 0, 18, 0, false⟩,
  ⟨6, 0, 10, 10, false⟩,
  ⟨6, 0, 14, 10, false⟩,
  ⟨6, 0, 18, 10, false⟩,
  ⟨6, 0, 22, 10, false⟩,
  ⟨6, 0, 26, 10, false⟩,
  ⟨6, 0, 30, 10, false⟩,
  ⟨14, (-3), 14, 5, true⟩,
  ⟨10, 0, 2, 0, false⟩,
  ⟨10, 0, 6, 0, false⟩,
  ⟨10, 0, 10, 0, false⟩,
  ⟨10, 0, 14, 0, false⟩,
  ⟨10, 0, 14, 10, false⟩,
  ⟨10, 0, 18, 10, false⟩,
  ⟨10, 0, 22, 10, false⟩,
  ⟨10, 0, 26, 10, false⟩,
  ⟨10, 0, 30, 10, false⟩,
  ⟨14, (-1), 14, 3, true⟩,
  ⟨14, (-1), 14, 7, true⟩,
  ⟨14, 0, 2, 0, false⟩,
  ⟨14, 0, 6, 0, false⟩,
  ⟨14, 0, 10, 0, false⟩,
  ⟨14, 0, 18, 10, false⟩,
  ⟨14, 0, 22, 10, false⟩,
  ⟨14, 0, 26, 10, false⟩,
  ⟨14, 0, 30, 10, false⟩,
  ⟨14, 1, 14, 1, true⟩,
  ⟨14, 1, 14, 5, true⟩,
  ⟨14, 1, 14, 9, true⟩,
  ⟨14, 3, 14, (-1), true⟩,
  ⟨14, 3, 14, 3, true⟩,
  ⟨14, 3, 14, 7, true⟩,
  ⟨14, 3, 14, 11, true⟩,
  ⟨18, 0, 2, 0, false⟩,
  ⟨18, 0, 6, 0, false⟩
]

private def squaresChunk1 : List Sqrt2Square := [
  ⟨18, 0, 22, 10, false⟩,
  ⟨18, 0, 26, 10, false⟩,
  ⟨18, 0, 30, 10, false⟩,
  ⟨14, 5, 14, (-3), true⟩,
  ⟨14, 5, 14, 1, true⟩,
  ⟨14, 5, 14, 5, true⟩,
  ⟨14, 5, 14, 9, true⟩,
  ⟨14, 5, 14, 13, true⟩,
  ⟨14, 7, 14, (-1), true⟩,
  ⟨14, 7, 14, 3, true⟩,
  ⟨14, 7, 14, 7, true⟩,
  ⟨14, 7, 14, 11, true⟩,
  ⟨10, 10, 2, 0, false⟩,
  ⟨10, 10, 6, 0, false⟩,
  ⟨10, 10, 22, 10, false⟩,
  ⟨10, 10, 26, 10, false⟩,
  ⟨10, 10, 30, 10, false⟩,
  ⟨14, 9, 14, 1, true⟩,
  ⟨14, 9, 14, 5, true⟩,
  ⟨14, 9, 14, 9, true⟩,
  ⟨14, 10, 2, 0, false⟩,
  ⟨14, 10, 6, 0, false⟩,
  ⟨14, 10, 10, 0, false⟩,
  ⟨14, 10, 18, 10, false⟩,
  ⟨14, 10, 22, 10, false⟩,
  ⟨14, 10, 26, 10, false⟩,
  ⟨14, 10, 30, 10, false⟩,
  ⟨14, 11, 14, 3, true⟩,
  ⟨14, 11, 14, 7, true⟩,
  ⟨14, 13, 14, 5, true⟩,
  ⟨18, 10, 2, 0, false⟩,
  ⟨18, 10, 6, 0, false⟩,
  ⟨18, 10, 10, 0, false⟩,
  ⟨18, 10, 14, 0, false⟩,
  ⟨18, 10, 14, 10, false⟩,
  ⟨18, 10, 18, 10, false⟩,
  ⟨18, 10, 22, 10, false⟩,
  ⟨18, 10, 26, 10, false⟩,
  ⟨18, 10, 30, 10, false⟩,
  ⟨22, 10, 2, 0, false⟩,
  ⟨22, 10, 6, 0, false⟩,
  ⟨22, 10, 10, 0, false⟩,
  ⟨22, 10, 14, 0, false⟩,
  ⟨22, 10, 18, 0, false⟩,
  ⟨22, 10, 10, 10, false⟩,
  ⟨22, 10, 14, 10, false⟩,
  ⟨22, 10, 18, 10, false⟩,
  ⟨22, 10, 22, 10, false⟩,
  ⟨22, 10, 26, 10, false⟩,
  ⟨22, 10, 30, 10, false⟩
]

private def squaresChunk2 : List Sqrt2Square := [
  ⟨26, 10, 2, 0, false⟩,
  ⟨26, 10, 6, 0, false⟩,
  ⟨26, 10, 10, 0, false⟩,
  ⟨26, 10, 14, 0, false⟩,
  ⟨26, 10, 18, 0, false⟩,
  ⟨26, 10, 10, 10, false⟩,
  ⟨26, 10, 14, 10, false⟩,
  ⟨26, 10, 18, 10, false⟩,
  ⟨26, 10, 22, 10, false⟩,
  ⟨26, 10, 26, 10, false⟩,
  ⟨26, 10, 30, 10, false⟩,
  ⟨30, 10, 2, 0, false⟩,
  ⟨30, 10, 6, 0, false⟩,
  ⟨30, 10, 10, 0, false⟩,
  ⟨30, 10, 14, 0, false⟩,
  ⟨30, 10, 18, 0, false⟩,
  ⟨30, 10, 10, 10, false⟩,
  ⟨30, 10, 14, 10, false⟩,
  ⟨30, 10, 18, 10, false⟩,
  ⟨30, 10, 22, 10, false⟩,
  ⟨30, 10, 26, 10, false⟩,
  ⟨30, 10, 30, 10, false⟩
]

private def squares : List Sqrt2Square :=
  squaresChunk0 ++ squaresChunk1 ++ squaresChunk2

private theorem squares_length : squares.length = 122 := by
  simp only [squares, List.length_append]
  rfl

set_option maxRecDepth 4096 in
private theorem check_ok : checkSqrt2Packing La Lb squares = true := by
  decide

/-- Exact zero-padding upper bound for `n = 122`: `s(122) ≤ (8 : ℝ) + 5 * Real.sqrt 2 / 2`. -/
theorem packing_n122 :
    ValidPacking 122 ((8 : ℝ) + 5 * Real.sqrt 2 / 2) := by
  have h := checkSqrt2Packing_sound La Lb squares check_ok
  rw [squares_length] at h
  have hL : (((La : ℝ) + (Lb : ℝ) * Real.sqrt 2) / 4) = ((8 : ℝ) + 5 * Real.sqrt 2 / 2) := by
    simp only [La, Lb]
    push_cast
    ring
  rw [hL] at h
  exact h

end Squares.Cases.N122
