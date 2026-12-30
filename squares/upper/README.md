# Square-Packing Upper Bounds (`squares/upper`)

Kernel-verified Lean 4 upper-bound proofs ($s(n) \le L$) establishing valid packings of $n$ interior-disjoint unit squares in $[0, L]^2$. All 15 theorems compile cleanly under `leanprover/lean4:v4.37.0` with `by decide`, zero `sorry`, zero `native_decide`, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), auditable via [`Squares/Verify.lean`](../lean/Squares/Verify.lean).

See [`ATTRIBUTIONS.md`](../../ATTRIBUTIONS.md) for original packing discoverers credited separately from our Lean 4 formalizations.

## 1. Strict Verified Upper-Bound Improvement (`n = 536`)

| $n$ | Our Certified $L$ | Prior Art | Float64 Seed | Authoritative Lean 4 Proof |
|---:|---|---|---|---|
| **536** | $\dfrac{2365659870130244613}{10^{17}} = 23.65659870130244613$ | [verified](https://squaremath.org/cases/536.html) (`23.65685424`), [queued exact cert](https://github.com/jlevy/squares/issues/1279) (`23.656524965361`) | [`witnesses/n536.json`](witnesses/n536.json) | [`N536.lean`](../lean/Squares/Cases/N536.lean) (`packing_n536`) |

- **Authoritative certificate vs. float64 seed:** [`witnesses/n536.json`](witnesses/n536.json) stores the float64 `(cx, cy, theta)` packing seed; **[`N536.lean`](../lean/Squares/Cases/N536.lean)** is the authoritative exact integer-interval certificate (`D = 10^13`), verified directly inside Lean's kernel via `Squares.Upper.checkIntervalPacking_sound`.
- **Verification method:** Fixed-denominator (`D = 10^13`) pure-integer interval bounds on $(\cos\theta, \sin\theta)$ lifted to exact real angles via the Intermediate Value Theorem, combined with a sorted-$x$ sweep-line that prunes $\binom{536}{2} = 143{,}380$ pairs down to `12,617` SAT checks inside Lean's kernel.
- **Frontier note:** This strictly improves the verified upper bound over the $18 + 4\sqrt{2}$ `{0°, 45°}` barrier by `-0.00025554`. Separately, [`jlevy/squares#1279`](https://github.com/jlevy/squares/issues/1279) now includes an exact rational certificate for `23.656524965361` queued for Stage 4 replay (not yet merged into `verified_upper_bound`).

## 2. Exact Zero-Padding Algebraic Proofs (14 Counts)

These 14 proofs represent every square coordinate and orientation **exactly** in $\mathbb{Q}(\sqrt{2})$ or $\mathbb{Q}(\sqrt{1 + \sqrt{2}})$, matching the exact algebraic side length of the known packing with zero rational-approximation padding.

### $\mathbb{Q}(\sqrt{1 + \sqrt{2}})$ Family (`Squares.Upper.QAlpha`)

| $n$ | Exact Certified $L$ | Decimal Value | Prior Art | Authoritative Lean 4 Proof |
|---:|---|---:|---|---|
| **54** | $7 - \frac{\sqrt{2}}{2} + \sqrt{1 + \sqrt{2}}$ | `7.8466671928434898...` | [`7.84666719284349`](https://squaremath.org/cases/54.html) (same number) | [`N54.lean`](../lean/Squares/Cases/N54.lean) (`packing_n54`) |
| **178** | $13 - \frac{\sqrt{2}}{2} + \sqrt{1 + \sqrt{2}}$ | `13.8466671928434898...` | [`13.84666719284349`](https://squaremath.org/cases/178.html) (same number) | [`N178.lean`](../lean/Squares/Cases/N178.lean) (`packing_n178`) |

### $\mathbb{Q}(\sqrt{2})$ Family (`Squares.Upper.Sqrt2`)

| $n$ | Exact Certified $L$ | Decimal Value | Prior Art | Authoritative Lean 4 Proof |
|---:|---|---:|---|---|
| **101** | $7 + \frac{5}{2}\sqrt{2}$ | `10.5355339059327376...` | [`10.53553390593274`](https://squaremath.org/cases/101.html) (same number) | [`N101.lean`](../lean/Squares/Cases/N101.lean) (`packing_n101`) |
| **122** | $8 + \frac{5}{2}\sqrt{2}$ | `11.5355339059327376...` | [`11.53553390593274`](https://squaremath.org/cases/122.html) (same number) | [`N122.lean`](../lean/Squares/Cases/N122.lean) (`packing_n122`) |
| **124** | $6 + 4\sqrt{2}$ | `11.6568542494923802...` | [`11.65685424949239`](https://squaremath.org/cases/124.html) (same number) | [`N124.lean`](../lean/Squares/Cases/N124.lean) (`packing_n124`) |
| **145** | $9 + \frac{5}{2}\sqrt{2}$ | `12.5355339059327376...` | [`12.53553390593274`](https://squaremath.org/cases/145.html) (same number) | [`N145.lean`](../lean/Squares/Cases/N145.lean) (`packing_n145`) |
| **148** | $7 + 4\sqrt{2}$ | `12.6568542494923802...` | [`12.65685424949239`](https://squaremath.org/cases/148.html) (same number) | [`N148.lean`](../lean/Squares/Cases/N148.lean) (`packing_n148`) |
| **173** | $8 + 4\sqrt{2}$ | `13.6568542494923802...` | [`13.65685424949239`](https://squaremath.org/cases/173.html) (same number) | [`N173.lean`](../lean/Squares/Cases/N173.lean) (`packing_n173`) |
| **197** | $11 + \frac{5}{2}\sqrt{2}$ | `14.5355339059327376...` | [`14.53553390593274`](https://squaremath.org/cases/197.html) (same number) | [`N197.lean`](../lean/Squares/Cases/N197.lean) (`packing_n197`) |
| **200** | $9 + 4\sqrt{2}$ | `14.6568542494923802...` | [`14.65685424949239`](https://squaremath.org/cases/200.html) (same number) | [`N200.lean`](../lean/Squares/Cases/N200.lean) (`packing_n200`) |
| **226** | $12 + \frac{5}{2}\sqrt{2}$ | `15.5355339059327376...` | [`15.53553390593274`](https://squaremath.org/cases/226.html) (same number) | [`N226.lean`](../lean/Squares/Cases/N226.lean) (`packing_n226`) |
| **290** | $14 + \frac{5}{2}\sqrt{2}$ | `17.5355339059327376...` | [`17.53553390593274`](https://squaremath.org/cases/290.html) (same number) | [`N290.lean`](../lean/Squares/Cases/N290.lean) (`packing_n290`) |
| **291** | $14 + \frac{5}{2}\sqrt{2}$ | `17.5355339059327376...` | [`17.53553390593274`](https://squaremath.org/cases/291.html) (same number) | [`N291.lean`](../lean/Squares/Cases/N291.lean) (`packing_n291`) |
| **294** | $12 + 4\sqrt{2}$ | `17.6568542494923802...` | [`17.65685424949239`](https://squaremath.org/cases/294.html) (same number) | [`N294.lean`](../lean/Squares/Cases/N294.lean) (`packing_n294`) |

## Reproducing

```bash
cd squares/lean
lake build Squares.Cases.UpperAll Squares.Verify
lake env lean Squares/Verify.lean
```

To re-verify and regenerate `N536.lean` from the repo-local float64 seed (`witnesses/n536.json`):

```bash
python squares/upper/scripts/emit_lean.py
```

(Pass `--seeds-dir <dir>` to also re-lift the 14 algebraic cases from external float64 seeds; the committed `N*.lean` files are already self-contained authoritative certificates.)
