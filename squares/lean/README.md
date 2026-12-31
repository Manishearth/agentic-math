# Lean 4 Formalizations (`squares/lean`)

Kernel-only Lean 4 formal proofs for unit-square-in-a-square packing bounds $s(n)$.

- **Toolchain:** `leanprover/lean4:v4.37.0` + `mathlib4`
- **Verification discipline:** Zero `sorry`, zero `native_decide`, zero custom axioms, zero `unsafe`/`implemented_by`/`extern`. All computational proofs reduce directly inside Lean's kernel via `by decide` and depend only on `[propext, Classical.choice, Quot.sound]`.

## Building & Axiom Check

```bash
cd squares/lean
lake exe cache get
lake build Squares Squares.Verify
lake env lean Squares/Verify.lean
lake env leanchecker Squares.Verify
```

`Squares/Verify.lean` runs `#print axioms` on all 15 `packing_n*` upper-bound theorems and both lower-bound soundness theorems (`selectorMeasure_no_packing_lt` and `markCover_no_packing_of_cores`). Every theorem reports only `[propext, Classical.choice, Quot.sound]`, and `lake env leanchecker Squares.Verify` exits `0` with zero errors.

## Module Map

- [`Squares/Geometry.lean`](Squares/Geometry.lean) — Core definitions (`UnitSquare`, `closedSquare`, `openSquare`, `ContainedIn`, `InteriorDisjoint`, `ValidPacking`, `NoPacking`) and foundational lemmas (`containedIn_iff_center`, `unitSquare_of_unit_vec`, non-strict Separating Axis Theorem `interiorDisjoint_of_sat`).
- **Upper-bound checkers (`Squares/Upper/`):**
  - [`Sweep.lean`](Squares/Upper/Sweep.lean) — Generic sorted-list sweep-line soundness (`sweepPairs_sound`).
  - [`Interval.lean`](Squares/Upper/Interval.lean) — Fixed-denominator integer interval + Intermediate Value Theorem unit-circle lifting + sweep-line SAT checker (`checkIntervalPacking_sound`).
  - [`Sqrt2.lean`](Squares/Upper/Sqrt2.lean) — Exact $\mathbb{Z}[\sqrt{2}]$ quarter-integer $\{0^\circ, 45^\circ\}$ checker (`checkSqrt2Packing_sound`).
  - [`QAlpha.lean`](Squares/Upper/QAlpha.lean) — Exact $\mathbb{Z}[\sqrt{2}, \sqrt{1+\sqrt{2}}]$ quarter-integer $\{0^\circ, \theta_0\}$ checker (`checkQAlphaPacking_sound`).
- **Lower-bound soundness (`Squares/Lower/`):**
  - [`Selector.lean`](Squares/Lower/Selector.lean) — Directional-selector lower-bound soundness (`claims_disjoint_of_closed_disjoint` via Hahn–Banach, `exists_strictly_tilted_closed_disjoint`, $D_4$ fundamental-domain reduction, and master counting theorem `selectorMeasure_no_packing_lt` backing `n = 57`).
  - [`MarkCover.lean`](Squares/Lower/MarkCover.lean) — Mark-cover C4-Voronoi reduction (`BinTree`, pure-`Int` strip-cover verifier `checkStripCoverRange_sound`, $D_4$ symmetry verifier `checkSymPerm_sound`, subset-subsumption verifier `checkSubsetsRange_sound`, and master theorem `markCover_no_packing_of_cores`).
- **Verified case theorems (`Squares/Cases/`) & Audit:**
  - [`UpperAll.lean`](Squares/Cases/UpperAll.lean) — Aggregates all 15 upper-bound case theorems (`N536`, `N54`, `N178`, and 12 exact $\mathbb{Q}(\sqrt{2})$ cases). See [`../upper/README.md`](../upper/README.md) for the full table.
  - [`N42.lean`](Squares/Cases/N42.lean) — Kernel-verified Parts 1 & 2 (`460` rotated-frame Weierstrass cover intervals / `14,821` slices, $V_4$ symmetry, and all `14,190` 3-subsets across `23` stream chunks) and master C4-Voronoi reduction `no_packing_n42_of_cores` for $s(42) \ge 69/10 = 6.90$.
  - [`Verify.lean`](Squares/Verify.lean) — `#print axioms` audit for every top-level theorem (`20` theorems: 15 upper bounds, 2 lower-bound soundness theorems, and 3 `N42` reduction theorems).
