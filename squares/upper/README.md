# Square-Packing Upper Bounds (`squares/upper`)

Kernel-verified Lean 4 upper-bound proofs ($s(n) \le L$) establishing valid packings of $n$ interior-disjoint unit squares in $[0, L]^2$. All 15 theorems compile cleanly under `leanprover/lean4:v4.37.0` with `by decide`, zero `sorry`, zero `native_decide`, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 1. Strict Verified Upper-Bound Improvement (`n = 536`)

| $n$ | Our Certified $L$ | Prior Art | Witness | Lean 4 Proof |
|---:|---|---|---|---|
| **536** | $\dfrac{2365659870130244613}{10^{17}} = 23.65659870130244613$ | [verified](https://squaremath.org/frontier.html) (`23.65685424`, $18 + 4\sqrt{2}$), [unverified](https://github.com/jlevy/squares/issues/1279) (`23.656524965361`) | [`witnesses/n536.json`](witnesses/n536.json) | [`N536.lean`](../lean/Squares/Cases/N536.lean) (`packing_n536`) |

- **Verification method:** Fixed-denominator (`D = 10^13`) pure-integer interval bounds on $(\cos\theta, \sin\theta)$ lifted to exact real angles via the Intermediate Value Theorem, combined with a sorted-$x$ sweep-line that prunes $\binom{536}{2} = 143{,}380$ pairs down to `12,617` SAT checks inside Lean's kernel.
- **Frontier note:** This strictly improves the verified upper bound over the $18 + 4\sqrt{2}$ `{0°, 45°}` barrier by `-0.00025554`; an unverified reported upper bound of `23.656524965361` exists separately on the reported lane ([`jlevy/squares#1279`](https://github.com/jlevy/squares/issues/1279)).

## 2. Exact Zero-Padding Algebraic Proofs (14 Counts)

These 14 proofs represent every square coordinate and orientation **exactly** in $\mathbb{Q}(\sqrt{2})$ or $\mathbb{Q}(\sqrt{1 + \sqrt{2}})$, eliminating all rational-approximation padding compared to decimal/rationalized witnesses in [The Squares Project](https://squaremath.org/frontier.html) / [`jlevy/squares`](https://github.com/jlevy/squares).

### $\mathbb{Q}(\sqrt{1 + \sqrt{2}})$ Family (`Squares.Upper.QAlpha`)

| $n$ | Exact Certified $L$ | Decimal Value | Prior Art | Lean 4 Proof |
|---:|---|---:|---|---|
| **54** | $7 - \frac{\sqrt{2}}{2} + \sqrt{1 + \sqrt{2}}$ | `7.8466671928434898...` | [verified](https://squaremath.org/frontier.html) (`7.84666719284349`), [unverified](https://github.com/jlevy/squares) (`7.84666719284348`) | [`N54.lean`](../lean/Squares/Cases/N54.lean) (`packing_n54`) |
| **178** | $13 - \frac{\sqrt{2}}{2} + \sqrt{1 + \sqrt{2}}$ | `13.8466671928434898...` | [verified](https://squaremath.org/frontier.html) (`13.84666719284349`), [unverified](https://github.com/jlevy/squares) (`13.84666719284348`) | [`N178.lean`](../lean/Squares/Cases/N178.lean) (`packing_n178`) |

### $\mathbb{Q}(\sqrt{2})$ Family (`Squares.Upper.Sqrt2`)

| $n$ | Exact Certified $L$ | Decimal Value | Prior Art | Lean 4 Proof |
|---:|---|---:|---|---|
| **101** | $7 + \frac{5}{2}\sqrt{2}$ | `10.5355339059327376...` | [verified](https://squaremath.org/frontier.html) (`10.53553390593274`), [unverified](https://github.com/jlevy/squares) (`10.53553390593273`) | [`N101.lean`](../lean/Squares/Cases/N101.lean) (`packing_n101`) |
| **122** | $8 + \frac{5}{2}\sqrt{2}$ | `11.5355339059327376...` | [verified](https://squaremath.org/frontier.html) (`11.53553390593274`), [unverified](https://github.com/jlevy/squares) (`11.53553390593273`) | [`N122.lean`](../lean/Squares/Cases/N122.lean) (`packing_n122`) |
| **124** | $6 + 4\sqrt{2}$ | `11.6568542494923802...` | [verified](https://squaremath.org/frontier.html) (`11.65685424949239`), [unverified](https://github.com/jlevy/squares) (`11.65685424949238`) | [`N124.lean`](../lean/Squares/Cases/N124.lean) (`packing_n124`) |
| **145** | $9 + \frac{5}{2}\sqrt{2}$ | `12.5355339059327376...` | [verified](https://squaremath.org/frontier.html) (`12.53553390593274`), [unverified](https://github.com/jlevy/squares) (`12.53553390593273`) | [`N145.lean`](../lean/Squares/Cases/N145.lean) (`packing_n145`) |
| **148** | $7 + 4\sqrt{2}$ | `12.6568542494923802...` | [verified](https://squaremath.org/frontier.html) (`12.65685424949239`), [unverified](https://github.com/jlevy/squares) (`12.65685424949238`) | [`N148.lean`](../lean/Squares/Cases/N148.lean) (`packing_n148`) |
| **173** | $8 + 4\sqrt{2}$ | `13.6568542494923802...` | [verified](https://squaremath.org/frontier.html) (`13.65685424949239`), [unverified](https://github.com/jlevy/squares) (`13.65685424949238`) | [`N173.lean`](../lean/Squares/Cases/N173.lean) (`packing_n173`) |
| **197** | $11 + \frac{5}{2}\sqrt{2}$ | `14.5355339059327376...` | [verified](https://squaremath.org/frontier.html) (`14.53553390593274`), [unverified](https://github.com/jlevy/squares) (`14.53553390593273`) | [`N197.lean`](../lean/Squares/Cases/N197.lean) (`packing_n197`) |
| **200** | $9 + 4\sqrt{2}$ | `14.6568542494923802...` | [verified](https://squaremath.org/frontier.html) (`14.65685424949239`), [unverified](https://github.com/jlevy/squares) (`14.65685424949238`) | [`N200.lean`](../lean/Squares/Cases/N200.lean) (`packing_n200`) |
| **226** | $12 + \frac{5}{2}\sqrt{2}$ | `15.5355339059327376...` | [verified](https://squaremath.org/frontier.html) (`15.53553390593274`), [unverified](https://github.com/jlevy/squares) (`15.53553390593273`) | [`N226.lean`](../lean/Squares/Cases/N226.lean) (`packing_n226`) |
| **290** | $14 + \frac{5}{2}\sqrt{2}$ | `17.5355339059327376...` | [verified](https://squaremath.org/frontier.html) (`17.53553390593274`), [unverified](https://github.com/jlevy/squares) (`17.53553390593273`) | [`N290.lean`](../lean/Squares/Cases/N290.lean) (`packing_n290`) |
| **291** | $14 + \frac{5}{2}\sqrt{2}$ | `17.5355339059327376...` | [verified](https://squaremath.org/frontier.html) (`17.53553390593274`), [unverified](https://github.com/jlevy/squares) (`17.53553390593273`) | [`N291.lean`](../lean/Squares/Cases/N291.lean) (`packing_n291`) |
| **294** | $12 + 4\sqrt{2}$ | `17.6568542494923802...` | [verified](https://squaremath.org/frontier.html) (`17.65685424949239`), [unverified](https://github.com/jlevy/squares) (`17.65685424949238`) | [`N294.lean`](../lean/Squares/Cases/N294.lean) (`packing_n294`) |

## Reproducing

```bash
cd squares/lean
lake build Squares.Cases.UpperAll
```

The witness converter/emitter script lives in [`scripts/emit_lean.py`](scripts/emit_lean.py).
