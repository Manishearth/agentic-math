import Squares.Upper.Sqrt2

/-!
# Exact Zero-Padding Algebraic Packing for `n = 173`

Proves `ValidPacking 173 ((8 : ℝ) + 4 * Real.sqrt 2)` in `(1/4) ℤ[√2]` with angles `{0°, 45°}`,
verified in Lean's kernel via `Squares.Upper.checkSqrt2Packing`.
-/

namespace Squares.Cases.N173

open Squares Squares.Upper

private def La : Int := 32
private def Lb : Int := 16

private def squaresChunk0 : List Sqrt2Square := [
  ⟨2, 0, 2, 0, false⟩,
  ⟨2, 0, 6, 0, false⟩,
  ⟨2, 0, 10, 0, false⟩,
  ⟨2, 0, 14, 0, false⟩,
  ⟨2, 0, 18, 0, false⟩,
  ⟨2, 0, 22, 0, false⟩,
  ⟨2, 0, 6, 16, false⟩,
  ⟨2, 0, 10, 16, false⟩,
  ⟨2, 0, 14, 16, false⟩,
  ⟨2, 0, 18, 16, false⟩,
  ⟨2, 0, 22, 16, false⟩,
  ⟨2, 0, 26, 16, false⟩,
  ⟨2, 0, 30, 16, false⟩,
  ⟨14, (-6), 14, 8, true⟩,
  ⟨6, 0, 2, 0, false⟩,
  ⟨6, 0, 6, 0, false⟩,
  ⟨6, 0, 10, 0, false⟩,
  ⟨6, 0, 14, 0, false⟩,
  ⟨6, 0, 18, 0, false⟩,
  ⟨6, 0, 10, 16, false⟩,
  ⟨6, 0, 14, 16, false⟩,
  ⟨6, 0, 18, 16, false⟩,
  ⟨6, 0, 22, 16, false⟩,
  ⟨6, 0, 26, 16, false⟩,
  ⟨6, 0, 30, 16, false⟩,
  ⟨14, (-4), 14, 6, true⟩,
  ⟨14, (-4), 14, 10, true⟩,
  ⟨10, 0, 2, 0, false⟩,
  ⟨10, 0, 6, 0, false⟩,
  ⟨10, 0, 10, 0, false⟩,
  ⟨10, 0, 14, 0, false⟩,
  ⟨10, 0, 14, 16, false⟩,
  ⟨10, 0, 18, 16, false⟩,
  ⟨10, 0, 22, 16, false⟩,
  ⟨10, 0, 26, 16, false⟩,
  ⟨10, 0, 30, 16, false⟩,
  ⟨14, (-2), 14, 4, true⟩,
  ⟨14, (-2), 14, 8, true⟩,
  ⟨14, (-2), 14, 12, true⟩,
  ⟨14, 0, 14, 2, true⟩,
  ⟨14, 0, 14, 6, true⟩,
  ⟨14, 0, 14, 10, true⟩,
  ⟨14, 0, 14, 14, true⟩,
  ⟨14, 0, 2, 0, false⟩,
  ⟨14, 0, 6, 0, false⟩,
  ⟨14, 0, 10, 0, false⟩,
  ⟨14, 0, 18, 16, false⟩,
  ⟨14, 0, 22, 16, false⟩,
  ⟨14, 0, 26, 16, false⟩,
  ⟨14, 0, 30, 16, false⟩
]

private def squaresChunk1 : List Sqrt2Square := [
  ⟨14, 2, 14, 0, true⟩,
  ⟨14, 2, 14, 4, true⟩,
  ⟨14, 2, 14, 8, true⟩,
  ⟨14, 2, 14, 12, true⟩,
  ⟨14, 2, 14, 16, true⟩,
  ⟨18, 0, 2, 0, false⟩,
  ⟨18, 0, 6, 0, false⟩,
  ⟨18, 0, 22, 16, false⟩,
  ⟨18, 0, 26, 16, false⟩,
  ⟨18, 0, 30, 16, false⟩,
  ⟨14, 4, 14, (-2), true⟩,
  ⟨14, 4, 14, 2, true⟩,
  ⟨14, 4, 14, 6, true⟩,
  ⟨14, 4, 14, 10, true⟩,
  ⟨14, 4, 14, 14, true⟩,
  ⟨14, 4, 14, 18, true⟩,
  ⟨14, 6, 14, (-4), true⟩,
  ⟨14, 6, 14, 0, true⟩,
  ⟨14, 6, 14, 4, true⟩,
  ⟨14, 6, 14, 8, true⟩,
  ⟨14, 6, 14, 12, true⟩,
  ⟨14, 6, 14, 16, true⟩,
  ⟨14, 6, 14, 20, true⟩,
  ⟨22, 0, 2, 0, false⟩,
  ⟨22, 0, 26, 16, false⟩,
  ⟨22, 0, 30, 16, false⟩,
  ⟨14, 8, 14, (-6), true⟩,
  ⟨14, 8, 14, (-2), true⟩,
  ⟨14, 8, 14, 2, true⟩,
  ⟨14, 8, 14, 6, true⟩,
  ⟨14, 8, 14, 10, true⟩,
  ⟨14, 8, 14, 14, true⟩,
  ⟨14, 8, 14, 18, true⟩,
  ⟨14, 8, 14, 22, true⟩,
  ⟨14, 10, 14, (-4), true⟩,
  ⟨14, 10, 14, 0, true⟩,
  ⟨14, 10, 14, 4, true⟩,
  ⟨14, 10, 14, 8, true⟩,
  ⟨14, 10, 14, 12, true⟩,
  ⟨14, 10, 14, 16, true⟩,
  ⟨14, 10, 14, 20, true⟩,
  ⟨6, 16, 2, 0, false⟩,
  ⟨6, 16, 26, 16, false⟩,
  ⟨6, 16, 30, 16, false⟩,
  ⟨14, 12, 14, (-2), true⟩,
  ⟨14, 12, 14, 2, true⟩,
  ⟨14, 12, 14, 6, true⟩,
  ⟨14, 12, 14, 10, true⟩,
  ⟨14, 12, 14, 14, true⟩,
  ⟨14, 12, 14, 18, true⟩
]

private def squaresChunk2 : List Sqrt2Square := [
  ⟨10, 16, 2, 0, false⟩,
  ⟨10, 16, 6, 0, false⟩,
  ⟨10, 16, 22, 16, false⟩,
  ⟨10, 16, 26, 16, false⟩,
  ⟨10, 16, 30, 16, false⟩,
  ⟨14, 14, 14, 0, true⟩,
  ⟨14, 14, 14, 4, true⟩,
  ⟨14, 14, 14, 8, true⟩,
  ⟨14, 14, 14, 12, true⟩,
  ⟨14, 14, 14, 16, true⟩,
  ⟨14, 16, 14, 2, true⟩,
  ⟨14, 16, 14, 6, true⟩,
  ⟨14, 16, 14, 10, true⟩,
  ⟨14, 16, 14, 14, true⟩,
  ⟨14, 16, 2, 0, false⟩,
  ⟨14, 16, 6, 0, false⟩,
  ⟨14, 16, 10, 0, false⟩,
  ⟨14, 16, 18, 16, false⟩,
  ⟨14, 16, 22, 16, false⟩,
  ⟨14, 16, 26, 16, false⟩,
  ⟨14, 16, 30, 16, false⟩,
  ⟨14, 18, 14, 4, true⟩,
  ⟨14, 18, 14, 8, true⟩,
  ⟨14, 18, 14, 12, true⟩,
  ⟨18, 16, 2, 0, false⟩,
  ⟨18, 16, 6, 0, false⟩,
  ⟨18, 16, 10, 0, false⟩,
  ⟨18, 16, 14, 0, false⟩,
  ⟨18, 16, 14, 16, false⟩,
  ⟨18, 16, 18, 16, false⟩,
  ⟨18, 16, 22, 16, false⟩,
  ⟨18, 16, 26, 16, false⟩,
  ⟨18, 16, 30, 16, false⟩,
  ⟨14, 20, 14, 6, true⟩,
  ⟨14, 20, 14, 10, true⟩,
  ⟨14, 22, 14, 8, true⟩,
  ⟨22, 16, 2, 0, false⟩,
  ⟨22, 16, 6, 0, false⟩,
  ⟨22, 16, 10, 0, false⟩,
  ⟨22, 16, 14, 0, false⟩,
  ⟨22, 16, 18, 0, false⟩,
  ⟨22, 16, 10, 16, false⟩,
  ⟨22, 16, 14, 16, false⟩,
  ⟨22, 16, 18, 16, false⟩,
  ⟨22, 16, 22, 16, false⟩,
  ⟨22, 16, 26, 16, false⟩,
  ⟨22, 16, 30, 16, false⟩,
  ⟨26, 16, 2, 0, false⟩,
  ⟨26, 16, 6, 0, false⟩,
  ⟨26, 16, 10, 0, false⟩
]

private def squaresChunk3 : List Sqrt2Square := [
  ⟨26, 16, 14, 0, false⟩,
  ⟨26, 16, 18, 0, false⟩,
  ⟨26, 16, 22, 0, false⟩,
  ⟨26, 16, 6, 16, false⟩,
  ⟨26, 16, 10, 16, false⟩,
  ⟨26, 16, 14, 16, false⟩,
  ⟨26, 16, 18, 16, false⟩,
  ⟨26, 16, 22, 16, false⟩,
  ⟨26, 16, 26, 16, false⟩,
  ⟨26, 16, 30, 16, false⟩,
  ⟨30, 16, 2, 0, false⟩,
  ⟨30, 16, 6, 0, false⟩,
  ⟨30, 16, 10, 0, false⟩,
  ⟨30, 16, 14, 0, false⟩,
  ⟨30, 16, 18, 0, false⟩,
  ⟨30, 16, 22, 0, false⟩,
  ⟨30, 16, 6, 16, false⟩,
  ⟨30, 16, 10, 16, false⟩,
  ⟨30, 16, 14, 16, false⟩,
  ⟨30, 16, 18, 16, false⟩,
  ⟨30, 16, 22, 16, false⟩,
  ⟨30, 16, 26, 16, false⟩,
  ⟨30, 16, 30, 16, false⟩
]

private def squares : List Sqrt2Square :=
  squaresChunk0 ++ squaresChunk1 ++ squaresChunk2 ++ squaresChunk3

private theorem squares_length : squares.length = 173 := by
  simp only [squares, List.length_append]
  rfl

set_option maxRecDepth 4096 in
private theorem check_ok : checkSqrt2Packing La Lb squares = true := by
  decide

/-- Exact zero-padding upper bound for `n = 173`: `s(173) ≤ (8 : ℝ) + 4 * Real.sqrt 2`. -/
theorem packing_n173 :
    ValidPacking 173 ((8 : ℝ) + 4 * Real.sqrt 2) := by
  have h := checkSqrt2Packing_sound La Lb squares check_ok
  rw [squares_length] at h
  have hL : (((La : ℝ) + (Lb : ℝ) * Real.sqrt 2) / 4) = ((8 : ℝ) + 4 * Real.sqrt 2) := by
    simp only [La, Lb]
    push_cast
    ring
  rw [hL] at h
  exact h

end Squares.Cases.N173
