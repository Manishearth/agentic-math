import Squares.Upper.QAlpha

/-!
# Exact Zero-Padding Algebraic Packing for `n = 54`

Proves `ValidPacking 54 ((7 : ℝ) - Real.sqrt 2 / 2 + Real.sqrt (1 + Real.sqrt 2))` in `(1/4) ℤ[√2, √(1 + √2)]` with angles `{0°, θ₀}`,
verified in Lean's kernel via `Squares.Upper.checkQAlphaPacking`.
-/

namespace Squares.Cases.N54

open Squares Squares.Upper

private def L4 : QAlphaElem := ⟨28, (-2), 4, 0⟩

private def squaresChunk0 : List QAlphaSquare := [
  ⟨⟨2, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩, false⟩,
  ⟨⟨2, (-1), 0, 1⟩, ⟨4, (-1), 2, 1⟩, true⟩,
  ⟨⟨2, 0, 0, 0⟩, ⟨10, (-2), 4, 0⟩, false⟩,
  ⟨⟨2, 0, 0, 0⟩, ⟨14, (-2), 4, 0⟩, false⟩,
  ⟨⟨2, 0, 0, 0⟩, ⟨18, (-2), 4, 0⟩, false⟩,
  ⟨⟨2, 0, 0, 0⟩, ⟨22, (-2), 4, 0⟩, false⟩,
  ⟨⟨2, 0, 0, 0⟩, ⟨26, (-2), 4, 0⟩, false⟩,
  ⟨⟨5, (-1), 0, 1⟩, ⟨3, 0, 0, 1⟩, true⟩,
  ⟨⟨2, (-1), 2, 1⟩, ⟨8, (-1), 4, (-1)⟩, true⟩,
  ⟨⟨6, 0, 0, 0⟩, ⟨14, (-2), 4, 0⟩, false⟩,
  ⟨⟨6, 0, 0, 0⟩, ⟨18, (-2), 4, 0⟩, false⟩,
  ⟨⟨6, 0, 0, 0⟩, ⟨22, (-2), 4, 0⟩, false⟩,
  ⟨⟨6, 0, 0, 0⟩, ⟨26, (-2), 4, 0⟩, false⟩,
  ⟨⟨5, (-1), 2, 1⟩, ⟨7, 0, 2, (-1)⟩, true⟩,
  ⟨⟨2, (-1), 4, 1⟩, ⟨12, (-1), 6, (-3)⟩, true⟩,
  ⟨⟨6, (-2), 4, 0⟩, ⟨2, 0, 0, 0⟩, false⟩,
  ⟨⟨10, 0, 0, 0⟩, ⟨18, (-2), 4, 0⟩, false⟩,
  ⟨⟨10, 0, 0, 0⟩, ⟨22, (-2), 4, 0⟩, false⟩,
  ⟨⟨10, 0, 0, 0⟩, ⟨26, (-2), 4, 0⟩, false⟩,
  ⟨⟨4, (-3), 6, 1⟩, ⟨14, (-1), 4, (-1)⟩, true⟩,
  ⟨⟨16, 1, (-2), (-1)⟩, ⟨10, (-1), 0, 1⟩, true⟩,
  ⟨⟨10, (-2), 4, 0⟩, ⟨2, 0, 0, 0⟩, false⟩,
  ⟨⟨10, (-2), 4, 0⟩, ⟨6, 0, 0, 0⟩, false⟩,
  ⟨⟨18, (-1), 0, (-1)⟩, ⟨12, (-1), (-2), 3⟩, true⟩,
  ⟨⟨14, 0, 0, 0⟩, ⟨18, (-2), 4, 0⟩, false⟩,
  ⟨⟨14, 0, 0, 0⟩, ⟨22, (-2), 4, 0⟩, false⟩,
  ⟨⟨14, 0, 0, 0⟩, ⟨26, (-2), 4, 0⟩, false⟩,
  ⟨⟨10, (-1), 4, 1⟩, ⟨16, (-1), 6, (-3)⟩, true⟩,
  ⟨⟨14, (-2), 4, 0⟩, ⟨2, 0, 0, 0⟩, false⟩,
  ⟨⟨14, (-2), 4, 0⟩, ⟨6, 0, 0, 0⟩, false⟩,
  ⟨⟨14, (-2), 4, 0⟩, ⟨10, 0, 0, 0⟩, false⟩,
  ⟨⟨18, 0, 0, 0⟩, ⟨22, (-2), 4, 0⟩, false⟩,
  ⟨⟨18, 0, 0, 0⟩, ⟨26, (-2), 4, 0⟩, false⟩,
  ⟨⟨12, (-3), 6, 1⟩, ⟨18, (-1), 4, (-1)⟩, true⟩,
  ⟨⟨24, 1, (-2), (-1)⟩, ⟨14, (-1), 0, 1⟩, true⟩,
  ⟨⟨18, (-2), 4, 0⟩, ⟨2, 0, 0, 0⟩, false⟩,
  ⟨⟨18, (-2), 4, 0⟩, ⟨6, 0, 0, 0⟩, false⟩,
  ⟨⟨18, (-2), 4, 0⟩, ⟨10, 0, 0, 0⟩, false⟩,
  ⟨⟨26, (-1), 0, (-1)⟩, ⟨16, (-1), (-2), 3⟩, true⟩,
  ⟨⟨23, (-1), 2, (-1)⟩, ⟨21, (-2), 2, 1⟩, true⟩,
  ⟨⟨22, 0, 0, 0⟩, ⟨26, (-2), 4, 0⟩, false⟩,
  ⟨⟨26, (-1), 2, (-1)⟩, ⟨20, (-1), 0, 1⟩, true⟩,
  ⟨⟨23, (-1), 4, (-1)⟩, ⟨25, (-2), 4, (-1)⟩, true⟩,
  ⟨⟨22, (-2), 4, 0⟩, ⟨2, 0, 0, 0⟩, false⟩,
  ⟨⟨22, (-2), 4, 0⟩, ⟨6, 0, 0, 0⟩, false⟩,
  ⟨⟨22, (-2), 4, 0⟩, ⟨10, 0, 0, 0⟩, false⟩,
  ⟨⟨22, (-2), 4, 0⟩, ⟨14, 0, 0, 0⟩, false⟩,
  ⟨⟨26, (-1), 4, (-1)⟩, ⟨24, (-1), 2, (-1)⟩, true⟩,
  ⟨⟨26, (-2), 4, 0⟩, ⟨2, 0, 0, 0⟩, false⟩,
  ⟨⟨26, (-2), 4, 0⟩, ⟨6, 0, 0, 0⟩, false⟩
]

private def squaresChunk1 : List QAlphaSquare := [
  ⟨⟨26, (-2), 4, 0⟩, ⟨10, 0, 0, 0⟩, false⟩,
  ⟨⟨26, (-2), 4, 0⟩, ⟨14, 0, 0, 0⟩, false⟩,
  ⟨⟨26, (-2), 4, 0⟩, ⟨18, 0, 0, 0⟩, false⟩,
  ⟨⟨26, (-2), 4, 0⟩, ⟨26, (-2), 4, 0⟩, false⟩
]

private def squares : List QAlphaSquare :=
  squaresChunk0 ++ squaresChunk1

private theorem squares_length : squares.length = 54 := by
  simp only [squares, List.length_append]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem check_ok : checkQAlphaPacking L4 squares = true := by
  decide

/-- Exact zero-padding upper bound for `n = 54`: `s(54) ≤ (7 : ℝ) - Real.sqrt 2 / 2 + Real.sqrt (1 + Real.sqrt 2)`. -/
theorem packing_n54 :
    ValidPacking 54 ((7 : ℝ) - Real.sqrt 2 / 2 + Real.sqrt (1 + Real.sqrt 2)) := by
  have h := checkQAlphaPacking_sound L4 squares check_ok
  rw [squares_length] at h
  have hL : L4.toReal / 4 = ((7 : ℝ) - Real.sqrt 2 / 2 + Real.sqrt (1 + Real.sqrt 2)) := by
    simp only [L4, QAlphaElem.toReal, alpha]
    push_cast
    ring
  rw [hL] at h
  exact h

end Squares.Cases.N54
