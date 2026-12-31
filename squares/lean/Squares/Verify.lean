import Squares

/-!
# Axiom Verification Report (`Squares.Verify`)

Prints the Lean 4 axioms depended upon by every top-level square-packing theorem in
`Squares`: all 15 upper-bound packing theorems (`N536`, `N54`, `N178`, and the 12 exact
`ℚ(√2)` cases) and both lower-bound soundness master theorems (`Selector` and `MarkCover`).

Every theorem below must report only standard Lean 4 axioms
(`[propext, Classical.choice, Quot.sound]`) with zero `sorryAx`, zero `Lean.ofReduceBool`
(`native_decide`), and zero custom axioms.
-/

#print axioms Squares.Cases.N536.packing_n536
#print axioms Squares.Cases.N54.packing_n54
#print axioms Squares.Cases.N178.packing_n178
#print axioms Squares.Cases.N101.packing_n101
#print axioms Squares.Cases.N122.packing_n122
#print axioms Squares.Cases.N124.packing_n124
#print axioms Squares.Cases.N145.packing_n145
#print axioms Squares.Cases.N148.packing_n148
#print axioms Squares.Cases.N173.packing_n173
#print axioms Squares.Cases.N197.packing_n197
#print axioms Squares.Cases.N200.packing_n200
#print axioms Squares.Cases.N226.packing_n226
#print axioms Squares.Cases.N290.packing_n290
#print axioms Squares.Cases.N291.packing_n291
#print axioms Squares.Cases.N294.packing_n294
#print axioms Squares.Lower.selectorMeasure_no_packing_lt
#print axioms Squares.Lower.markCover_no_packing_of_cores
#print axioms Squares.Cases.N42.full_cover_n42
#print axioms Squares.Cases.N42.part2_subsets_covered
#print axioms Squares.Cases.N42.no_packing_n42_of_cores
