import Squares.Upper.Sqrt2

/-!
# Exact Zero-Padding Algebraic Packing for `n = 124`

Proves `ValidPacking 124 ((6 : ℝ) + 4 * Real.sqrt 2)` in `(1/4) ℤ[√2]` with angles `{0°, 45°}`,
verified in Lean's kernel via `Squares.Upper.checkSqrt2Packing`.
-/

namespace Squares.Cases.N124

open Squares Squares.Upper

private def La : Int := 24
private def Lb : Int := 16

private def squaresChunk0 : List Sqrt2Square := [
  ⟨2, 0, 2, 0, false⟩,
  ⟨2, 0, 6, 0, false⟩,
  ⟨2, 0, 10, 0, false⟩,
  ⟨2, 0, 14, 0, false⟩,
  ⟨2, 0, 18, 0, false⟩,
  ⟨2, 0, 6, 16, false⟩,
  ⟨2, 0, 10, 16, false⟩,
  ⟨2, 0, 14, 16, false⟩,
  ⟨2, 0, 18, 16, false⟩,
  ⟨2, 0, 22, 16, false⟩,
  ⟨12, (-6), 12, 8, true⟩,
  ⟨12, (-4), 12, 6, true⟩,
  ⟨12, (-4), 12, 10, true⟩,
  ⟨6, 0, 2, 0, false⟩,
  ⟨6, 0, 6, 0, false⟩,
  ⟨6, 0, 10, 0, false⟩,
  ⟨6, 0, 14, 0, false⟩,
  ⟨6, 0, 10, 16, false⟩,
  ⟨6, 0, 14, 16, false⟩,
  ⟨6, 0, 18, 16, false⟩,
  ⟨6, 0, 22, 16, false⟩,
  ⟨12, (-2), 12, 4, true⟩,
  ⟨12, (-2), 12, 8, true⟩,
  ⟨12, (-2), 12, 12, true⟩,
  ⟨10, 0, 2, 0, false⟩,
  ⟨10, 0, 6, 0, false⟩,
  ⟨10, 0, 10, 0, false⟩,
  ⟨10, 0, 14, 16, false⟩,
  ⟨10, 0, 18, 16, false⟩,
  ⟨10, 0, 22, 16, false⟩,
  ⟨12, 0, 12, 2, true⟩,
  ⟨12, 0, 12, 6, true⟩,
  ⟨12, 0, 12, 10, true⟩,
  ⟨12, 0, 12, 14, true⟩,
  ⟨14, 0, 2, 0, false⟩,
  ⟨14, 0, 6, 0, false⟩,
  ⟨12, 2, 12, 0, true⟩,
  ⟨12, 2, 12, 4, true⟩,
  ⟨12, 2, 12, 8, true⟩,
  ⟨12, 2, 12, 12, true⟩,
  ⟨12, 2, 12, 16, true⟩,
  ⟨14, 0, 18, 16, false⟩,
  ⟨14, 0, 22, 16, false⟩,
  ⟨12, 4, 12, (-2), true⟩,
  ⟨12, 4, 12, 2, true⟩,
  ⟨12, 4, 12, 6, true⟩,
  ⟨12, 4, 12, 10, true⟩,
  ⟨12, 4, 12, 14, true⟩,
  ⟨12, 4, 12, 18, true⟩,
  ⟨18, 0, 2, 0, false⟩
]

private def squaresChunk1 : List Sqrt2Square := [
  ⟨18, 0, 22, 16, false⟩,
  ⟨12, 6, 12, (-4), true⟩,
  ⟨12, 6, 12, 0, true⟩,
  ⟨12, 6, 12, 4, true⟩,
  ⟨12, 6, 12, 8, true⟩,
  ⟨12, 6, 12, 12, true⟩,
  ⟨12, 6, 12, 16, true⟩,
  ⟨12, 6, 12, 20, true⟩,
  ⟨12, 8, 12, (-6), true⟩,
  ⟨12, 8, 12, (-2), true⟩,
  ⟨12, 8, 12, 2, true⟩,
  ⟨12, 8, 12, 6, true⟩,
  ⟨12, 8, 12, 10, true⟩,
  ⟨12, 8, 12, 14, true⟩,
  ⟨12, 8, 12, 18, true⟩,
  ⟨12, 8, 12, 22, true⟩,
  ⟨12, 10, 12, (-4), true⟩,
  ⟨12, 10, 12, 0, true⟩,
  ⟨12, 10, 12, 4, true⟩,
  ⟨12, 10, 12, 8, true⟩,
  ⟨12, 10, 12, 12, true⟩,
  ⟨12, 10, 12, 16, true⟩,
  ⟨12, 10, 12, 20, true⟩,
  ⟨12, 12, 12, (-2), true⟩,
  ⟨12, 12, 12, 2, true⟩,
  ⟨12, 12, 12, 6, true⟩,
  ⟨12, 12, 12, 10, true⟩,
  ⟨12, 12, 12, 14, true⟩,
  ⟨12, 12, 12, 18, true⟩,
  ⟨6, 16, 2, 0, false⟩,
  ⟨6, 16, 22, 16, false⟩,
  ⟨12, 14, 12, 0, true⟩,
  ⟨12, 14, 12, 4, true⟩,
  ⟨12, 14, 12, 8, true⟩,
  ⟨12, 14, 12, 12, true⟩,
  ⟨12, 14, 12, 16, true⟩,
  ⟨10, 16, 2, 0, false⟩,
  ⟨10, 16, 6, 0, false⟩,
  ⟨10, 16, 18, 16, false⟩,
  ⟨10, 16, 22, 16, false⟩,
  ⟨12, 16, 12, 2, true⟩,
  ⟨12, 16, 12, 6, true⟩,
  ⟨12, 16, 12, 10, true⟩,
  ⟨12, 16, 12, 14, true⟩,
  ⟨14, 16, 2, 0, false⟩,
  ⟨14, 16, 6, 0, false⟩,
  ⟨14, 16, 10, 0, false⟩,
  ⟨12, 18, 12, 4, true⟩,
  ⟨12, 18, 12, 8, true⟩,
  ⟨12, 18, 12, 12, true⟩
]

private def squaresChunk2 : List Sqrt2Square := [
  ⟨14, 16, 14, 16, false⟩,
  ⟨14, 16, 18, 16, false⟩,
  ⟨14, 16, 22, 16, false⟩,
  ⟨12, 20, 12, 6, true⟩,
  ⟨12, 20, 12, 10, true⟩,
  ⟨18, 16, 2, 0, false⟩,
  ⟨18, 16, 6, 0, false⟩,
  ⟨18, 16, 10, 0, false⟩,
  ⟨18, 16, 14, 0, false⟩,
  ⟨18, 16, 10, 16, false⟩,
  ⟨18, 16, 14, 16, false⟩,
  ⟨18, 16, 18, 16, false⟩,
  ⟨18, 16, 22, 16, false⟩,
  ⟨12, 22, 12, 8, true⟩,
  ⟨22, 16, 2, 0, false⟩,
  ⟨22, 16, 6, 0, false⟩,
  ⟨22, 16, 10, 0, false⟩,
  ⟨22, 16, 14, 0, false⟩,
  ⟨22, 16, 18, 0, false⟩,
  ⟨22, 16, 6, 16, false⟩,
  ⟨22, 16, 10, 16, false⟩,
  ⟨22, 16, 14, 16, false⟩,
  ⟨22, 16, 18, 16, false⟩,
  ⟨22, 16, 22, 16, false⟩
]

private def squares : List Sqrt2Square :=
  squaresChunk0 ++ squaresChunk1 ++ squaresChunk2

private theorem squares_length : squares.length = 124 := by
  simp only [squares, List.length_append]
  rfl

set_option maxRecDepth 4096 in
private theorem check_ok : checkSqrt2Packing La Lb squares = true := by
  decide

/-- Exact zero-padding upper bound for `n = 124`: `s(124) ≤ (6 : ℝ) + 4 * Real.sqrt 2`. -/
theorem packing_n124 :
    ValidPacking 124 ((6 : ℝ) + 4 * Real.sqrt 2) := by
  have h := checkSqrt2Packing_sound La Lb squares check_ok
  rw [squares_length] at h
  have hL : (((La : ℝ) + (Lb : ℝ) * Real.sqrt 2) / 4) = ((6 : ℝ) + 4 * Real.sqrt 2) := by
    simp only [La, Lb]
    push_cast
    ring
  rw [hL] at h
  exact h

end Squares.Cases.N124
