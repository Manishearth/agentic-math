# Proof Architecture & Math-to-Code Audit Map (`s(42) >= 69/10 = 6.90`)

This document maps every mathematical component and numerical constant of the $s(42) \ge \frac{69}{10} = 6.90$ mark-cover lower-bound proof to exact source locations, and explicitly states the Lean 4 ↔ Rust trust boundary.

## Trust Boundary (Lean 4 vs. Rust)

| Component | Formalized / Checked By | Exact Artifact |
|---|---|---|
| Rotated $L_\infty$ distance `sqLinfDist`, open-square containment `mem_openSquare_of_linfDist_lt`, quarter-turn reduction `exists_first_quadrant_linf`, C4-Voronoi core packing predicate `ValidCorePackingC4`, balanced `BinTree`, $D_4$ symmetry verification (`checkSymPerm_sound`), and lexicographic subset-subsumption verification (`checkSubsetsRange_sound`) | **Lean 4 kernel** (`v4.37.0`, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) | [`Squares/Lower/MarkCover.lean`](../../lean/Squares/Lower/MarkCover.lean) |
| **Part 1** (complete rotated-frame $(u, v)$ strip cover of $[-H, H]^2$ over all $\theta \in [0, \pi/2]$ in $230$ half-angle intervals and $8{,}209$ slices at $q_T = 8192$ with $R = 1{,}972{,}000 < U/2$), **Part 2** (all $4$ $V_4$ symmetries of the $45$-mark grid and exhaustive subsumption of all $\binom{45}{3} = 14{,}190$ uncovered-mark triples by the $3{,}611$ canonical cores), and the conditional master reduction `no_packing_n42_of_cores` | **Lean 4 kernel** (`by decide`, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) | [`Squares/Cases/N42.lean`](../../lean/Squares/Cases/N42.lean) (`part1_rot_covered`, `full_cover_n42`, `part2_syms_ok`, `part2_subsets_covered`, `no_packing_n42_of_cores`) |
| Independent cross-check of **Part 1** (exact `BigRational` strip sweep) and **Part 2** (exhaustive enumeration of all $14{,}190$ triples and $3{,}611$ canonical $V_4$-orbits) | **Rust exact `BigRational` / integer** (`num-rational`, release `overflow-checks = true`) | [`mark-cover/src/verify.rs`](../../rust/mark-cover/src/verify.rs#L74-L429) (`verify_part1_independent`, `verify_part2_independent`) |
| **Part 3**: Exact-integer raw-ray branch-and-bound refutation of all $3{,}611$ canonical C4-Voronoi cores ($16{,}447$ leaves, max depth $15$) establishing $\forall C \in \mathrm{n42Cores},\ \neg \mathrm{ValidCorePackingC4}(H, U, R, \mathrm{n42Marks}, C)$ | **Rust exact integer** (`i64`/`i128`/`BigInt`, zero floating-point decisions, release `overflow-checks = true`) | [`mark-cover/src/verify.rs`](../../rust/mark-cover/src/verify.rs#L431-L1708), [`poly.rs`](../../rust/mark-cover/src/poly.rs) |

What is **not** formalized inside Lean's kernel yet: **Part 3** (the $K = 128$ Weierstrass angle-bin geometry, exact outward-rounded convex lattice polygon domain propagation, raw-ray SAT separation, horizontal/vertical chord-sum line cuts, and proof-tree replay for the $3{,}611$ canonical cores) is checked by the standalone exact-integer Rust verifier [`mark-cover`](../../rust/mark-cover/) rather than inside Lean 4. Lean 4 kernel-verifies **100% of Part 1, Part 2, and the reduction from `NoPacking 42 (69 / 10)` to the `3,611` core refutations**.

## Math-to-Code Constant & Formula Map

### Lean 4 Formalization

| Mathematical Object / Theorem | Statement / Value | Source File & Lines |
|---|---|---|
| Board & mark-cover parameters | $H = 13{,}800{,}000$, $U = 4{,}000{,}000$ ($L = 2H/U = 69/10$), $R = 1{,}972{,}000$, $q_T = 8192$ | [`N42.lean`](../../lean/Squares/Cases/N42.lean#L23-L26) |
| $45$-mark $V_4$-symmetric hex grid (`6-7-6-7-6-7-6`) | `n42Marks : List (Int × Int)` | [`N42.lean`](../../lean/Squares/Cases/N42.lean#L28-L74) |
| $V_4$ symmetry group (`id, r180, fx, fy`) & $3{,}611$ core bitmasks | `n42Syms`, `n42Cores` | [`N42.lean`](../../lean/Squares/Cases/N42.lean#L76-L567) |
| Rotated $L_\infty$ distance & first-quadrant reduction | `sqLinfDist`, `mem_openSquare_of_linfDist_lt`, `exists_first_quadrant_linf` | [`MarkCover.lean`](../../lean/Squares/Lower/MarkCover.lean#L35-L138) |
| C4-Voronoi core packing predicate | `ValidCorePackingC4` | [`MarkCover.lean`](../../lean/Squares/Lower/MarkCover.lean#L153-L162) |
| Part 1 rotated-frame $(u, v)$ checker & soundness | `checkRotRange`, `RotRangeCovered`, `checkRotRange_sound`, `RotRangeCovered.full_cover` | [`N42.lean`](../../lean/Squares/Cases/N42.lean#L667-L1395) |
| Part 1 kernel proof over all $230$ intervals / $8{,}209$ slices | `part1_rot_covered`, `full_cover_n42` | [`N42.lean`](../../lean/Squares/Cases/N42.lean#L10116-L10124) |
| Part 2 $D_4$ symmetry & compressed DFS witness-stream verifier | `checkSymPerm_sound`, `evalStream`, `checkSubsetsRange_sound` | [`MarkCover.lean`](../../lean/Squares/Lower/MarkCover.lean#L1351-L1832) |
| Part 2 kernel proof over all $14{,}190$ triples ($23$ chunks, $28{,}337$ tokens) | `part2_syms_ok`, `part2_subsets_covered` | [`N42.lean`](../../lean/Squares/Cases/N42.lean#L10130-L11459) |
| Conditional master theorem (`NoPacking 42 (69 / 10)`) | `no_packing_n42_of_cores` | [`N42.lean`](../../lean/Squares/Cases/N42.lean#L11463-L11565) |

### Rust Independent Exact Verifier (`squares/rust/mark-cover`)

| Mathematical Component / Bound | Formula / Value | Source File & Lines |
|---|---|---|
| Release-mode integer overflow protection | `overflow-checks = true` under `[profile.release]` | [`Cargo.toml`](../../rust/mark-cover/Cargo.toml#L17-L21) |
| Part 1 exact `BigRational` strip-sweep verifier | $t = \tan(\theta/2) \in [0, 1]$, $\tau_{\max} \le 2/5$, $r_{\mathrm{eff}} = R / s(\tau_{\max})$, exact $(u, v)$ trapezoid cover | [`verify.rs`](../../rust/mark-cover/src/verify.rs#L74-L266) (`verify_part1_independent`) |
| Part 2 exhaustive $14{,}190$-subset & $V_4$-bijection verifier | Checks all $4$ $D_4$ permutations and every $\binom{45}{3} = 14{,}190$ hole triple | [`verify.rs`](../../rust/mark-cover/src/verify.rs#L272-L429) (`verify_part2_independent`) |
| Weierstrass $K = 128, Q = 2000$ Pythagorean ray table ($512$ rays) | $(c, s, l) = (Q^2 - g^2, 2Qg, Q^2 + g^2)/\gcd$, exact $c^2 + s^2 = l^2$ assertion | [`verify.rs`](../../rust/mark-cover/src/verify.rs#L456-L515) (`VerifierGeom::build`) |
| Exact integer half-widths $W[b][j]$ via `BigInt::sqrt` | Incident $\lfloor \frac{U}{2} l_j \cos(\Delta\theta_b/2) \rfloor$; non-incident exact 2-endpoint minimum | [`verify.rs`](../../rust/mark-cover/src/verify.rs#L517-L551) |
| Exact board wall offset `wall_off[b]` & own-mark reach `own_reach[b]` | Exact 2-endpoint minimum / $\lceil R\sqrt{2}\rceil$ when $\pi/4 \in \mathrm{bin}\ b$ | [`verify.rs`](../../rust/mark-cover/src/verify.rs#L553-L597) |
| Exact quasiconcave chord lower bound & forbidden-slab radius | `chord_at_ep`, `chord_lb`, `forbid_at_ep`, `forbidden_slab_radius` | [`verify.rs`](../../rust/mark-cover/src/verify.rs#L651-L721) |
| Outward-rounded convex lattice polygon (`<= 8` vertices) | `Poly::clip_halfplane`, `Poly::clip_union`, `convex_hull_stack`, `reduce_hull_small` | [`poly.rs`](../../rust/mark-cover/src/poly.rs#L1-L1134) |
| Per-mark domain initialization (C1 wall + C2 own-mark + C4 global Voronoi) | `init_mark_c1_c2_c4_raw` (global C4 against all $45$ marks) | [`verify.rs`](../../rust/mark-cover/src/verify.rs#L745-L852) |
| Per-core C3 occupied-mark exclusion | 8-ray half-plane union per close occupied mark $j \in C \setminus \{i\}$ | [`verify.rs`](../../rust/mark-cover/src/verify.rs#L1477-L1514) |
| Strict raw-ray pairwise SAT separation + H/V forbidden-slab clipping | `propagate_strict_raw` (all $0\dots 4K-1$ raw rays in exact integer order with lossless bbox & chunk pre-filters + 1-tick polish fallback; zero shortcut envelopes) | [`verify.rs`](../../rust/mark-cover/src/verify.rs#L922-L1375) |
| Spatial & bin branch clipping (`kind 0..4`) | `apply_branch_independent` (`b < t` vs `b >= t`; `a·dx + b·dy <= t` vs `>= t`) | [`verify.rs`](../../rust/mark-cover/src/verify.rs#L1377-L1432) |
| Independent proof-tree replay & leaf refutation check | `verify_core_independent`, `verify_certificate` (`EmptyDomain`, `LineCutH`, `LineCutV`) | [`verify.rs`](../../rust/mark-cover/src/verify.rs#L1434-L1708) |

## Integrity Checksums

See [`SHA256SUMS`](SHA256SUMS) for SHA-256 digests of `cert_n42_6.90.json`, `lean_export.json`, and all `mark-cover` crate manifest and source files.
