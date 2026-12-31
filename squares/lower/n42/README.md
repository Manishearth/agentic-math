# Lower Bound Certificate for `n = 42`: `s(42) >= 69/10 = 6.90`

This directory contains the complete exact-arithmetic mark-cover lower-bound proof certifying that no $42$ interior-disjoint unit squares fit inside a square of side length $L = \frac{69}{10} = 6.90$:

$$s(42) \ge \frac{69}{10} = 6.90.$$

## Proof Overview (3-Part Mark-Cover Method)

Work on the centered board $[-H, H]^2$ at integer tick scale $U = 4{,}000{,}000$ with $H = 13{,}800{,}000$ ($L = 2H/U = 69/10$) and a $V_4$-symmetric $45$-mark hexagonal grid (`6-7-6-7-6-7-6`, $7$ alternating horizontal rows):

1. **Part 1 — Exact Mark-Cover Strip Sweep (Lean 4 kernel + Rust exact `BigRational`)**:
   Every unit square contained in $[-H, H]^2$ at any rotation angle $\theta \in [0, \pi/2]$ lies within rotated $L_\infty$ distance $R = 1{,}972{,}000$ ($R/U = 0.493 < 1/2$) of at least one of the $45$ marks. Because $2R < U$, each square owns a globally C4-Voronoi minimal mark strictly inside its open interior, making the ownership map $\mathrm{owner} : \{1, \dots, 42\} \to \{1, \dots, 45\}$ injective.
   - Partitioned over the Weierstrass half-angle parameter $t = \sin\theta / (1 + \cos\theta) \in [0, 1]$ at denominator $q_T = 8192$ into **$230$ contiguous intervals** and **$8{,}209$ rotated-frame $(u, v)$ slices**.
   - Verified in **Lean 4's kernel** via `by decide` ([`Squares/Cases/N42.lean`](../../lean/Squares/Cases/N42.lean), theorem `full_cover_n42`) and cross-checked in exact `BigRational` arithmetic by [`mark-cover`](../../rust/mark-cover/).

2. **Part 2 — $V_4$ Symmetry & Exhaustive 3-Subset Subsumption (Lean 4 kernel + Rust)**:
   Since $42$ squares occupy $42$ distinct marks, exactly $45 - 42 = 3$ marks remain uncovered. The $45$-mark layout is preserved by the Klein four-group $V_4 = \{\mathrm{id}, r_{180}, f_x, f_y\} \le D_4$ (order $4$), collapsing all $\binom{45}{3} = 14{,}190$ uncovered-mark triples into **$3{,}611$ canonical $V_4$-orbits**, each directly refuted as a $42$-mark C4-Voronoi core.
   - Verified in **Lean 4's kernel** via `by decide` across $23$ compressed `evalStream` witness chunks ($28{,}337$ stream tokens) in [`Squares/Cases/N42.lean`](../../lean/Squares/Cases/N42.lean) (`part2_syms_ok`, `part2_subsets_covered`, `no_packing_n42_of_cores`), and exhaustively cross-checked over all $14{,}190$ triples by `mark-cover`.

3. **Part 3 — Exact-Integer Raw-Ray Branch-and-Bound Core Refutation (Rust exact prover & verifier)**:
   Each of the $3{,}611$ canonical $42$-mark C4-Voronoi cores is generated from scratch by `mark-cover prove-n42` (`12m 50s` total on 24 threads) and independently refuted in pure exact integer arithmetic (`i64`/`i128`/`BigInt`, zero floating-point decisions, release `overflow-checks = true`) over $K = 128$ Weierstrass angle bins ($Q = 2000$, $4K = 512$ exact Pythagorean rays):
   - Per-square domain: 128-bit live bin mask + exact outward-rounded convex lattice polygons ($\le 8$ vertices).
   - Constraints: C1 board wall & own-mark reach box, C2 own-mark $d_\infty^\theta \le R$, C3 occupied-mark exclusion, C4 global Voronoi minimality against all $45$ marks, strict raw-ray pairwise SAT separation across all $0 \dots 4K-1$ rays (zero shortcut envelopes), and exact horizontal/vertical chord-sum line cuts & forbidden-slab clipping.

## Certificate & Verification Summary

| Metric | Value |
|---|---|
| Target bound | $n = 42$, $L = 69/10 = 6.90$ ($U = 4{,}000{,}000$, $H = 13{,}800{,}000$) |
| Mark set | $M = 45$ marks ($V_4$-symmetric hex grid), $R = 1{,}972{,}000$ ($0.493\,U$) |
| Part 1 (strip cover, $q_T = 8192$) | $230$ intervals, $8{,}209$ slices |
| Part 2 (symmetry & subsets) | $|G| = 4$ ($V_4$), $\binom{45}{3} = 14{,}190$ subsets, $3{,}611$ canonical orbits |
| Part 3 (UNSAT cores) | $3{,}611$ canonical cores (all size $42$), $16{,}447$ leaves (`4.55` avg/core), max depth $15$ |
| From-scratch generation (`mark-cover prove-n42`) | **`769.95s` (`12m 50s`)** on 24 threads (Part 1 `5.92s`, Part 2 `0.001s`, Part 3 `764.03s`) |
| Rust unit tests (`cargo test --release`) | $8/8$ passed, $0$ warnings (`3.63s`) |
| Rust independent verification (`mark-cover verify`) | **PASSED ($0$ errors)**: Part 1 `0.48s`, Part 2 `0.05s`, Part 3 `840.16s` (**total `840.69s`** on 24 threads) |
| Lean 4 build & `leanchecker` | **SUCCEEDED** (Lean `v4.37.0`, `autoImplicit = false`, zero `sorry`, zero `native_decide`; `leanchecker Squares.Verify` exit `0` in `20.67s`) |
| Lean 4 axioms (`#print axioms`) | `no_packing_n42_of_cores`, `full_cover_n42`, `part2_subsets_covered`: `[propext, Classical.choice, Quot.sound]` only |

## Files

- [`cert_n42_6.90.json`](cert_n42_6.90.json) — Complete 3-part exact certificate (`2.28 MB`).
- [`lean_export.json`](lean_export.json) — Exported Part 1 rotated strip-cover & Part 2 witness-stream data (`2.27 MB`).
- [`PROOF.md`](PROOF.md) — Math-to-code line map and Lean 4 ↔ Rust trust boundary.
- [`SHA256SUMS`](SHA256SUMS) — Integrity digests for the certificate, export data, and `mark-cover` Rust crate.
- [`../../rust/mark-cover/`](../../rust/mark-cover/) — Self-contained exact-arithmetic prover, independent verifier, and Lean 4 exporter crate.
- [`../../lean/Squares/Lower/MarkCover.lean`](../../lean/Squares/Lower/MarkCover.lean) & [`../../lean/Squares/Cases/N42.lean`](../../lean/Squares/Cases/N42.lean) — Lean 4 kernel verification of Parts 1 & 2 and the master reduction `no_packing_n42_of_cores`.

## Reproduction Commands

```bash
# 1. Run all soundness unit tests (release profile has overflow-checks = true)
cd squares/rust/mark-cover
cargo test --release

# 2. (Optional) Regenerate the complete certificate from scratch (~13 min on 24 cores)
cargo run --release -- prove-n42 --out ../../lower/n42/cert_n42_6.90.json

# 3. Independently verify Parts 1, 2, and 3 in exact arithmetic (0 errors)
cargo run --release -- verify ../../lower/n42/cert_n42_6.90.json

# 4. Inspect certificate statistics
cargo run --release -- stats ../../lower/n42/cert_n42_6.90.json

# 5. Re-export Lean 4 Part 1 & Part 2 witness data and module
cargo run --release -- export-lean ../../lower/n42/cert_n42_6.90.json \
  --out ../../lower/n42/lean_export.json \
  --lean-out ../../lean/Squares/Cases/N42.lean

# 6. Kernel-verify Part 1, Part 2, and no_packing_n42_of_cores in Lean 4
cd ../../lean
lake build Squares.Cases.N42
lake env leanchecker Squares.Verify
```

To verify file integrity from the repository root:

```bash
sha256sum -c squares/lower/n42/SHA256SUMS
```
