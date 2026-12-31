# agentic-math

Centralized repository of publishable mathematical results, formal Lean 4 proofs, and independently verified computational certificates produced with AI agents.

## Directory of Findings

### Square Packing ([`squares/`](squares/))

Minimum side length $s(n)$ of a square containing $n$ interior-disjoint unit squares (frontier tracked at [The Squares Project](https://squaremath.org/frontier.html)).

| Result | Our Bound | Prior Art | Verification | Links |
|---|---|---|---|---|
| **$n = 57$ lower bound** | $s(57) \ge \dfrac{2027}{256} = 7.91796875$ | [`7.914`](https://squaremath.org/cases/57.html) | Independent exact `BigRational` + `i128` (`2^-40`) Rust 3D B&B (`726,223` boxes, `0` uncovered, `42.9s`) | [`squares/lower/n57/`](squares/lower/n57/), [`selector-verify/`](squares/rust/selector-verify/) |
| **$n = 55$ lower bound** | $s(55) \ge \dfrac{997}{128} = 7.7890625$ | [`7.78390224`](https://squaremath.org/cases/55.html) | Independent exact `BigRational` + `i128` (`2^-40`) Rust 3D B&B (`580,766` boxes, `0` uncovered) | [`squares/lower/n55/`](squares/lower/n55/), [`selector-verify/`](squares/rust/selector-verify/) |
| **$n = 42$ lower bound** | $s(42) \ge \dfrac{69}{10} = 6.90$ | [verified](https://squaremath.org/cases/42.html) (`6.875`), [unverified](https://github.com/jlevy/squares/issues/1466) (`6.95`) | Lean 4 kernel Parts 1 & 2 + reduction ([`N42.lean`](squares/lean/Squares/Cases/N42.lean)) + independent exact-integer raw-ray Rust replay (`3,611` cores / `16,447` leaves, `0` errors) | [`squares/lower/n42/`](squares/lower/n42/), [`mark-cover/`](squares/rust/mark-cover/) |
| **$n = 536$ upper bound** | $s(536) \le \dfrac{2365659870130244613}{10^{17}} = 23.65659870130244613$ | [verified](https://squaremath.org/cases/536.html) (`23.65685424`), [queued exact cert](https://github.com/jlevy/squares/issues/1279) (`23.656524965361`) | Lean 4 kernel (`by decide`, zero `sorry`/`native_decide`) | [`squares/upper/`](squares/upper/), [`N536.lean`](squares/lean/Squares/Cases/N536.lean) |
| **14 exact algebraic upper bounds** | Zero-padding exact bounds in $\mathbb{Q}(\sqrt{1+\sqrt{2}})$ (`n = 54, 178`) and $\mathbb{Q}(\sqrt{2})$ (`n = 101, 122, 124, 145, 148, 173, 197, 200, 226, 290, 291, 294`) | [frontier](https://squaremath.org/frontier.html) (same number, rational-padded; per-count links in [`squares/upper/README.md`](squares/upper/README.md)) | Lean 4 kernel (`by decide`, zero `sorry`/`native_decide`) | [`squares/upper/`](squares/upper/), [`UpperAll.lean`](squares/lean/Squares/Cases/UpperAll.lean) |

### Algebraic Graph Theory ([`graphs/`](graphs/))

Formal Lean 4 search-space reductions for **Moore-57**, **Conway-99**, and **Steiner `S(2, q+1, (q+1)(q²+1))` / `PG(3, q)`** spread systems.

| Result | Summary | Verification | Links |
|---|---|---|---|
| **Moore-57 search-space reductions** | Elementary PID trace–rank engine over $\mathbb{Z}[1/N]$, self-contained Hoffman–Singleton proof ($d \in \{2,3,7,57\}$), Higman-free no-involutions proof (odd $\|\mathrm{Aut}\|$), odd-prime ($p \in \{3,5,7,11,13,19\}$) & semiprime ($C_{15}, C_{33}, C_{35}, C_{55}, F_{39}, F_{57}$) reductions, $p=7$ cycle-orbit laws, Holonomy-Zero Theorem ($G[U] \cong p C_5$), and 400-coclique $\leftrightarrow S(2,8,400)$ polarity | Lean 4 kernel (49 theorems across 14 modules, zero `sorry`/`native_decide`) | [`graphs/README.md`](graphs/README.md), [`Graphs/Moore57/`](graphs/lean/Graphs/Moore57/) |
| **Conway-99 search-space reductions** | Pure-$\mathbb{Q}$ Conway family classification ($k \in \{4,14,22,112,994\}$), unique $p=2$ involution profile ($\mathrm{Fix} \cong K_1$, $21$ $C_4$s), $L_2(3)$ tight-subgraph & `180` rainbow-triangle laws, elimination of $p=3$ Case 2 stabilizing $L_2(3)$, $t$-stabilized $L_2(3)$ bijection & $K_7$ Turán lemma, disjoint $L_2(3)$ $4K_2$/$\mu=2$/$V_{\mathrm{rem}}$ laws & $K_5 \Rightarrow K_5 \cup K_2$, $p=3$ Case-1 Class-`3A`/`3B` bijections (`H#52`/`H#122`/`H#121`), `C99G 1` gauged Class-`3B` `27`-state holonomy dichotomy & `Aut(H, H_w, A_TI)` `99`-vertex witness transport / `W3G` soundness, zero-symmetry (`|Aut|=1`) pure-`AntiAut` $k \times L_2(3)$ impossibility for all $k \ge 7$ (including $11 \times L_2(3)$) via $72$-element $\mathbb{F}_3^2$ affine classification & $R(3,3)=6$, unconditional $G_{144} = \mathrm{Aut}(L_2(3)) \cup \mathrm{AntiAut}(L_2(3))$ $11 \times L_2(3)$ partition impossibility ($64/64$ $\det(L_1 - L_2) \ne 0$, $(6,5) \Rightarrow 3 \mid 10$, pure-`Aut` $\Rightarrow 3 \mid 55$), zero-symmetry `#L₂(3) = 0` refutation of `g8[915] = L₂(3) − v` Profile 2 (`|N(w) ∩ H| ≤ 2` and unique `[40, 6, 32, 13]` outer profile across all `19` attachment types), zero-FP exact-integer `128` `P`-graph classification (`91` non-negativity + `10` pure-$\mathbb{Z}$ Rayleigh refutations leaving `27/128 = 11` orbits and $e(W_0, W_0) \le 2$), **unconditional** (NO `#L₂(3) = 0`, NO symmetry) `30 ≤ 29` impossibility of induced `L₂(3) − e` (`g9[5309] = 0`) + local-no-`L₂(3)` unique `g8[915]` profile, and **4-line pure-integer collapse** (zero Rayleigh, zero FP) forcing $|E(P)| = 1$, $W_0 = 13 K_1$ independent, $d_P(w) = 2$ on $W_0$, ONLY `3` surviving `P`-graph orbits (`7/128`: `mask ∈ {1, 2, 8}`), and exact `P` common-neighbor law in $D_3 \cup D_4$ ($\sum_{q \ne p} |N(p) \cap N(q) \cap (D_3 \cup D_4)| = 2 - 2\deg_P(p)$), $p=3$ Case-2 3-way IE / $K_3$ & `biC_4` $Q=1$ impossibilities / $g$-invariant `C_22` Hoffman coclique & `107`-case `parts5` domain, $p=3$ Case-2 $G_Q=4, Q=0$ `3`-block $C_4$ 3-way IE (`CardTIDeg`, $\{8,9\}$ impossibility, $t_2(8)=o^*$ pinning, `392` & `712` `parts5` domains), $p=2$ exact `7`-vertex Turán classifications for $\mathcal{F}_{\min}^{(17)}$ (`11` survivors), $\mathcal{F}_{\min}^{(18)} = \{3 K_2, P_3 \cup K_2, P_4\}$ (`9` survivors, plus `CnDisj` in `12`-vertex `V_rem`), $\mathcal{F}_{\min}^{(19)} = \{3 K_2, P_3 \cup K_2, P_4, K_{1,5}\}$ (`7` survivors, $K_{1,5} \implies K_{1,6}$, $\mathrm{ex}(7)=4$, $\Delta \le 4$, unique `4`-edge survivor $K_{1,4}$), and $\mathcal{F}_{\min}^{(20)} = \{3 K_2, P_3 \cup K_2, P_4, K_{1,4}\}$ (`6` survivors, zero-assumption $K_{1,4}$ counting/$q_2$-exclusion of all `12` center-spoke orbits, $\mathrm{ex}(7)=3$, $\Delta \le 3$, exact `3`-edge survivors $\{K_3, K_{1,3}\}$), and unique negative $(k-4)(k-16)/2$ prism phase | Lean 4 kernel (249 theorems across 21 modules, zero `sorry`/`native_decide`) | [`graphs/README.md`](graphs/README.md), [`Graphs/Conway99/`](graphs/lean/Graphs/Conway99/) |
| **Steiner `PG(3, q)` spread obstructions** | Spectral $q \in \{2, 7\}$, Deficiency-1 & 1-plane switch depth-0 death (all $q \ge 2$), Singer coset spreads on $S(2, 8, 400)$, general-$q$ regular/Hall closures (Case A reg $q \ge 4$, Case A `(1a)` Hall $q \ge 6$, Case B all Hall odd $q \ge 7$, Case-2 Hall $q \ge 4$, unique regular base at distance $\le 3$) | Lean 4 kernel (41 theorems across 3 modules, zero `sorry`/`native_decide`) | [`graphs/README.md`](graphs/README.md), [`Graphs/Steiner/`](graphs/lean/Graphs/Steiner/) |

## Repository Layout

- [`squares/`](squares/) — Square-packing Lean 4 library, Rust verifiers, witnesses, and certificates.
  - [`squares/lean/`](squares/lean/) — Lean 4 (`v4.37.0`) formalization library and case proofs.
  - [`squares/upper/`](squares/upper/) — Upper-bound witnesses, scripts, and summary tables.
  - [`squares/lower/`](squares/lower/) — Lower-bound witnesses and verified certificates.
  - [`squares/rust/`](squares/rust/) — Zero-trust exact-arithmetic Rust verifiers and solvers.
- [`graphs/`](graphs/) — Algebraic graph theory Lean 4 formalizations.
  - [`graphs/lean/`](graphs/lean/) — Lean 4 (`v4.37.0`) search-space reduction proofs.

## Attributions & License

- Licensed under the [Apache License, Version 2.0](LICENSE).
- Upstream attributions (including CC BY 4.0 frontier credits for [The Squares Project](https://github.com/jlevy/squares), original packing discoverers, method credits, and AI-assistance disclosure) are documented in [`ATTRIBUTIONS.md`](ATTRIBUTIONS.md).
