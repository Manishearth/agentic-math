/-!
# Generic Sorted-List Sweep-Line Checker

Provides a decidable sweep-line check (`isSortedBy` and `sweepPairs`) over a list of elements
together with a general soundness proof: if the list is sorted under a transitive relation `le`,
the early-stop predicate `stop a b` is monotone in `b` with respect to `le`, and both `stop` and
`pairCheck` imply a target relation `pairProp`, then every pair `(xs[i], xs[j])` with `i < j`
satisfies `pairProp`.
-/

namespace Squares.Upper

/-- Decidable check that adjacent elements of a list satisfy `le`. -/
def isSortedBy {α : Type} (le : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => le a b && isSortedBy le (b :: rest)

/-- Sweep `a` against a sorted tail list, stopping early once `stop a b = true`. -/
def sweepAgainst {α : Type} (stop pairCheck : α → α → Bool) (a : α) : List α → Bool
  | [] => true
  | b :: rest =>
    if stop a b then true
    else pairCheck a b && sweepAgainst stop pairCheck a rest

/-- Check all ordered pairs `(a, b)` with `a` before `b` using early stopping. -/
def sweepPairs {α : Type} (stop pairCheck : α → α → Bool) : List α → Bool
  | [] => true
  | a :: rest => sweepAgainst stop pairCheck a rest && sweepPairs stop pairCheck rest

theorem isSortedBy_tail {α : Type} {le : α → α → Bool} {a : α} {rest : List α}
    (h : isSortedBy le (a :: rest) = true) : isSortedBy le rest = true := by
  cases rest with
  | nil => rfl
  | cons b tl =>
    simp only [isSortedBy, Bool.and_eq_true] at h
    exact h.2

theorem isSortedBy_all_le {α : Type} {le : α → α → Bool}
    (le_trans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ {a : α} {rest : List α}, isSortedBy le (a :: rest) = true →
      ∀ b ∈ rest, le a b = true
  | _, [], _, _, hb => by cases hb
  | a, x :: xs, hsort, b, hb => by
    simp only [isSortedBy, Bool.and_eq_true] at hsort
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact hsort.1
    · exact le_trans a x b hsort.1 (isSortedBy_all_le le_trans hsort.2 b hmem)

theorem sweepAgainst_sound {α : Type} {le stop pairCheck : α → α → Bool}
    {pairProp : α → α → Prop}
    (le_trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (stop_mono : ∀ a b c, stop a b = true → le b c = true → stop a c = true)
    (stop_sound : ∀ a b, stop a b = true → pairProp a b)
    (check_sound : ∀ a b, pairCheck a b = true → pairProp a b)
    (a : α) :
    ∀ {rest : List α},
      isSortedBy le rest = true →
      sweepAgainst stop pairCheck a rest = true →
      ∀ b ∈ rest, pairProp a b
  | [], _, _, _, hb => by cases hb
  | x :: xs, hsort, hsweep, b, hb => by
    unfold sweepAgainst at hsweep
    split at hsweep
    · rename_i hstop
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact stop_sound a b hstop
      · exact stop_sound a b (stop_mono a x b hstop (isSortedBy_all_le le_trans hsort b hmem))
    · simp only [Bool.and_eq_true] at hsweep
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact check_sound a b hsweep.1
      · exact sweepAgainst_sound le_trans stop_mono stop_sound check_sound a
          (isSortedBy_tail hsort) hsweep.2 b hmem

/-- Soundness of the generic sorted-list sweep-line checker for all index pairs `i < j`. -/
theorem sweepPairs_sound {α : Type} {le stop pairCheck : α → α → Bool}
    {pairProp : α → α → Prop}
    (le_trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (stop_mono : ∀ a b c, stop a b = true → le b c = true → stop a c = true)
    (stop_sound : ∀ a b, stop a b = true → pairProp a b)
    (check_sound : ∀ a b, pairCheck a b = true → pairProp a b) :
    ∀ {xs : List α},
      isSortedBy le xs = true →
      sweepPairs stop pairCheck xs = true →
      ∀ (i j : Nat) (hij : i < j) (hj : j < xs.length),
        pairProp xs[i] xs[j]
  | [], _, _, _, _, _, hj => by cases hj
  | a :: rest, hsort, hsweep, i, j, hij, hj => by
    simp only [sweepPairs, Bool.and_eq_true] at hsweep
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd hij (Nat.lt_irrefl 0)
      | succ k =>
        have hk : k < rest.length := Nat.lt_of_succ_lt_succ hj
        have hmem : rest[k] ∈ rest := List.getElem_mem hk
        exact sweepAgainst_sound le_trans stop_mono stop_sound check_sound a
          (isSortedBy_tail hsort) hsweep.1 rest[k] hmem
    | succ i' =>
      cases j with
      | zero => exact absurd hij (Nat.not_lt_zero _)
      | succ j' =>
        exact sweepPairs_sound le_trans stop_mono stop_sound check_sound
          (isSortedBy_tail hsort) hsweep.2 i' j'
          (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)

end Squares.Upper
