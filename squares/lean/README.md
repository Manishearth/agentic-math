# Lean 4 Formalizations (`squares/lean`)

Kernel-only Lean 4 formal proofs for unit-square-in-a-square packing bounds $s(n)$.

- **Toolchain:** `leanprover/lean4:v4.37.0` + `mathlib4`
- **Verification discipline:** Zero `sorry`, zero `native_decide`, zero custom axioms, zero `unsafe`/`implemented_by`/`extern`. All computational proofs reduce directly inside Lean's kernel via `by decide` and depend only on `[propext, Classical.choice, Quot.sound]`.

## Building

```bash
cd squares/lean
lake exe cache get
lake build Squares
```

## Module Map

- [`Squares/Geometry.lean`](Squares/Geometry.lean) — Core definitions (`UnitSquare`, `closedSquare`, `openSquare`, `ContainedIn`, `InteriorDisjoint`, `ValidPacking`, `NoPacking`) and foundational lemmas (`containedIn_iff_center`, `unitSquare_of_unit_vec`, non-strict Separating Axis Theorem `interiorDisjoint_of_sat`).
- **Upper-bound checkers (`Squares/Upper/`):**
  - [`Sweep.lean`](Squares/Upper/Sweep.lean) — Generic sorted-list sweep-line soundness (`sweepPairs_sound`).
  - [`Interval.lean`](Squares/Upper/Interval.lean) — Fixed-denominator integer interval + Intermediate Value Theorem unit-circle lifting + sweep-line SAT checker (`checkIntervalPacking_sound`).
  - [`Sqrt2.lean`](Squares/Upper/Sqrt2.lean) — Exact $\mathbb{Z}[\sqrt{2}]$ quarter-integer $\{0^\circ, 45^\circ\}$ checker (`checkSqrt2Packing_sound`).
  - [`QAlpha.lean`](Squares/Upper/QAlpha.lean) — Exact $\mathbb{Z}[\sqrt{2}, \sqrt{1+\sqrt{2}}]$ quarter-integer $\{0^\circ, \theta_0\}$ checker (`checkQAlphaPacking_sound`).
- **Verified upper-bound theorems (`Squares/Cases/`):**
  - [`UpperAll.lean`](Squares/Cases/UpperAll.lean) — Aggregates all 15 upper-bound case theorems (`N536`, `N54`, `N178`, and 12 exact $\mathbb{Q}(\sqrt{2})$ cases). See [`../upper/README.md`](../upper/README.md) for the full table.
