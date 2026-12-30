# agentic-math

Centralized repository of publishable mathematical results, formal Lean 4 proofs, and independently verified computational certificates produced with AI agents.

## Directory of Findings

### Square Packing ([`squares/`](squares/))

Minimum side length $s(n)$ of a square containing $n$ interior-disjoint unit squares (frontier tracked at [The Squares Project](https://squaremath.org/frontier.html) / [`jlevy/squares`](https://github.com/jlevy/squares)).

| Result | Our Bound | Prior Art | Verification | Links |
|---|---|---|---|---|
| **$n = 57$ lower bound** | $s(57) \ge \dfrac{2027}{256} = 7.91796875$ | [verified](https://github.com/jlevy/squares/blob/main/packing/frontier/n-057.md) (`7.914`) | Independent exact `BigRational` + `i128` (`2^-40`) Rust 3D B&B (`726,223` boxes, `0` uncovered, `42.9s`) | [`squares/lower/n57/`](squares/lower/n57/), [`selector-verify/`](squares/rust/selector-verify/) |
| **$n = 536$ upper bound** | $s(536) \le \dfrac{2365659870130244613}{10^{17}} = 23.65659870130244613$ | [verified](https://squaremath.org/atlas-data/frontier-cases-325-1024.json) (`23.65685424`, $18 + 4\sqrt{2}$), [unverified](https://github.com/jlevy/squares/issues/1279) (`23.656524965361`) | Lean 4 kernel (`by decide`, zero `sorry`/`native_decide`) | [`squares/upper/`](squares/upper/), [`N536.lean`](squares/lean/Squares/Cases/N536.lean) |
| **14 exact algebraic upper bounds** | Zero-padding exact bounds in $\mathbb{Q}(\sqrt{1+\sqrt{2}})$ (`n = 54, 178`) and $\mathbb{Q}(\sqrt{2})$ (`n = 101, 122, 124, 145, 148, 173, 197, 200, 226, 290, 291, 294`) | [verified](https://squaremath.org/frontier.html) (rational-padded ceilings; per-count links in [`squares/upper/README.md`](squares/upper/README.md)) | Lean 4 kernel (`by decide`, zero `sorry`/`native_decide`) | [`squares/upper/`](squares/upper/), [`UpperAll.lean`](squares/lean/Squares/Cases/UpperAll.lean) |

### Algebraic Graph Theory ([`graphs/`](graphs/))

Open problems in algebraic graph theory (**Moore-57**, **Conway-99**, and **Steiner `S(2, q+1, (q+1)(q²+1))` / `PG(3, q)`** spread systems).

- *In progress — see [`graphs/README.md`](graphs/README.md).*

## Repository Layout

- [`squares/`](squares/) — Square-packing Lean 4 library, Rust verifiers, witnesses, and certificates.
  - [`squares/lean/`](squares/lean/) — Lean 4 (`v4.37.0`) formalization library and case proofs.
  - [`squares/upper/`](squares/upper/) — Upper-bound witnesses, scripts, and summary tables.
  - [`squares/lower/`](squares/lower/) — Lower-bound witnesses and verified certificates.
  - [`squares/rust/`](squares/rust/) — Zero-trust exact-arithmetic Rust verifiers and solvers.
- [`graphs/`](graphs/) — Moore-57, Conway-99, and Steiner-system reductions.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
