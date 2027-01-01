import Graphs.Conway99.DCSoundness
import Graphs.Conway99.P3Q2TriangleKernel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact `REC_SPEC_V0` (`0x09`) TCB Soundness (`p = 3` Case 1 & Case 2) and Pure-`ℤ` `V_ω` PSD

Formalizes the zero-floating-point, exact-integer soundness of the `REC_SPEC_V0` (`0x09`)
spectral refutation rules in **both** Conway-99 `p = 3` checkers — plus the companion pure-`ℤ`
`V_ω` Hermitian PSD forms (`M_-^{(ω)}`, `M_+^{(ω)}`) — with **zero `ℝ`, zero `ℂ`, zero `√3`,
zero spectral theorem, zero `native_decide`, zero extra axioms**:

1. **General SRG Pure-`ℤ` Sum-of-Squares PSD & `srg_integer_eigenvalues` Soundness**
   (`srg_integer_eigenvalues_sound`, `srg_mminus_mplus_sos_psd_int`):
   For **ANY** nonempty strongly regular graph `IsStronglyRegular G k lam mu` (`|V| = n`) and ANY
   integer eigenvalues `r > s` satisfying `r + s = λ - μ` and `r · s = μ - k` (validating
   `p3_case2/checker/src/lib.rs` `srg_integer_eigenvalues`), proves the exact pure-`ℤ`
   sum-of-squares identities for **every** `f : V → ℤ`:
   - `∑ v, (n (r f_v - (Af)_v) + (k - r) S)² = n (r - s) (n (r ∑ f² - ∑ f Af) + (k - r) S²)`,
   - `∑ v, (n ((-s) f_v + (Af)_v) - (k - s) S)² = n (r - s) (n ((-s) ∑ f² + ∑ f Af) - (k - s) S²)`,
   yielding both unnormalized `M₋ ⪰ 0` and `M₊ ⪰ 0` inequalities and their global kernel-lifts.
2. **General `p = 3` Orbit Frame & Exact `p3_case2/checker/src/lib.rs` `check_spec_v0` Soundness**
   (`GeneralP3Frame`, `u8MaskLb_u8MaskUb_spec`, `srg_p3_rec_spec_v0_sound`,
   `conway99_case2_rec_spec_v0_sound`):
   For ANY `GeneralP3Frame G g a0 m` (`|V| = a0 + 3 m`) of ANY `IsStronglyRegular G k lam mu`,
   establishes `orbQ i i ∈ {0, 2}`, exact `u8` bitmask `trailing_zeros` / `7 - leading_zeros`
   bounds, and the adversarial worst-case `lb`/`ub` sign rule for BOTH `sign = false` (`0`, `M₋`)
   and `sign = true` (`1`, `M₊`) — showing `val < 0 → False` — and specializes directly to
   `Case2Frame G g` of `IsConway99 G` (`(n, k, λ, μ, r, s, a0, m) = (99, 14, 1, 2, 3, -4, 3, 32)`).
3. **Exact `p3_case1/checker/src/lib.rs` `check_spec_v0` Soundness (`K_-^{(33)} = 9 I_{33} - 3 S + J_{33} ⪰ 0`)**
   (`conway99_case1_rec_spec_v0_sound`):
   Bridges `P3Case1Frame G g` (`(n, k, λ, μ, a0, m) = (99, 14, 1, 2, 0, 33)`) into
   `GeneralP3Frame G g 0 33`, proves `iOrbQ a b ≤ 2` (`Q = 3` never realizable on `I × I`),
   factors out `99`, and matches `p3_case1/checker/src/lib.rs` `check_spec_v0` verbatim:
   `9 sum_sq + sum_w² - 6 (wt_sq + h_quad + tx_quad + q_worst) < 0 → False`.
4. **Pure-`ℤ` `V_ω` Hermitian PSD Form (`M_-^{(ω)}` & `M_+^{(ω)}`)**
   (`srg_p3_vomega_psd_int`, `conway99_case1_vomega_psd_int`):
   Using the realification `(x_i, y_i, -(x_i + y_i))` of Eisenstein vectors `z_i = x_i - y_i ω`
   on every free `3`-orbit (with `0` on fixed vertices, hence automatic zero sum), proves exact
   pure-`ℤ` `M_-^{(ω)} ⪰ 0` and `M_+^{(ω)} ⪰ 0` inequalities (plus global kernel-lift, `Q = 3`
   block vanishing `B_0 + B_1 + B_2 = 0`, and triangle `-1` eigenvalue shift) for any
   `GeneralP3Frame` of any `IsStronglyRegular` graph, and specializes to `P3Case1Frame` (`T ⊕ I`
   and `I`-supported `3 I_{27} - A_ω|_I ⪰ 0`, `4 I_{27} + A_ω|_I ⪰ 0`).
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: General SRG Pure-`ℤ` Sum-of-Squares PSD & `srg_integer_eigenvalues` Soundness -/

section GeneralSRGSpec

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Exact `srg_integer_eigenvalues` Soundness (`p3_case2/checker/src/lib.rs`):**
Whenever `sd ≥ 0` satisfies `sd² = (lam - mu)² + 4 (k - mu) > 0` and `2 ∣ (lam - mu + sd)`,
the integer eigenvalues `r = (lam - mu + sd) / 2` and `s = (lam - mu - sd) / 2` satisfy
`r + s = lam - mu`, `r * s = mu - k`, and `s < r` (and `0 < r ∧ s < 0` whenever `mu < k`). -/
theorem srg_integer_eigenvalues_sound (k lam mu sd : ℤ)
    (hsd_nonneg : 0 ≤ sd)
    (hdisc_pos : 0 < (lam - mu) * (lam - mu) + 4 * (k - mu))
    (hsd_sq : sd * sd = (lam - mu) * (lam - mu) + 4 * (k - mu))
    (hpar : (lam - mu + sd) % 2 = 0) :
    let r : ℤ := (lam - mu + sd) / 2
    let s : ℤ := (lam - mu - sd) / 2
    r + s = lam - mu ∧ r * s = mu - k ∧ s < r ∧ (mu < k → 0 < r ∧ s < 0) := by
  intro r s
  have hsd_pos : 0 < sd := by nlinarith
  have h2r : 2 * r = lam - mu + sd := by omega
  have h2s : 2 * s = lam - mu - sd := by omega
  have hrs_add : r + s = lam - mu := by linarith
  have hrs_sub : r - s = sd := by linarith
  have hrs_mul : r * s = mu - k := by
    have h4 : 4 * (r * s) = (2 * r) * (2 * s) := by ring
    rw [h2r, h2s] at h4
    nlinarith
  refine ⟨hrs_add, hrs_mul, by linarith, fun hmk => ?_⟩
  have hneg : r * s < 0 := by linarith
  have hr_pos : 0 < r := by nlinarith
  have hs_neg : s < 0 := by nlinarith
  exact ⟨hr_pos, hs_neg⟩

/-- For any `IsStronglyRegular G k lam mu` and any `f : V → ℤ`, the sum of neighbor-sums equals
`k * ∑ f`. -/
private lemma srg_sum_neighborSum {k lam mu : ℕ} (hG : IsStronglyRegular G k lam mu) (f : V → ℤ) :
    ∑ v : V, ∑ u ∈ G.neighborFinset v, f u = (k : ℤ) * ∑ v : V, f v := by
  have hswap : ∑ v : V, ∑ u ∈ G.neighborFinset v, f u =
      ∑ u : V, ∑ v : V, if G.Adj v u then f u else 0 := by
    trans ∑ v : V, ∑ u : V, if G.Adj v u then f u else 0
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_filter]
      congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
    · exact Finset.sum_comm
  rw [hswap]
  have hinner : ∀ u : V, (∑ v : V, if G.Adj v u then f u else 0) = (k : ℤ) * f u := by
    intro u
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hflt : (Finset.univ.filter fun v : V => G.Adj v u) = G.neighborFinset u := by
      ext v; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
    rw [hflt, hG.deg u]
  simp_rw [hinner, ← Finset.mul_sum]

/-- Exact pure-`ℤ` `A²` quadratic-form identity for any `IsStronglyRegular G k lam mu`:
`∑ v, (Af v)² = (k - μ) ∑ f² + (λ - μ) ∑ f (Af) + μ (∑ f)²`. -/
private lemma srg_sum_neighborSum_sq {k lam mu : ℕ} (hG : IsStronglyRegular G k lam mu)
    (f : V → ℤ) :
    ∑ v : V, (∑ u ∈ G.neighborFinset v, f u) * (∑ u ∈ G.neighborFinset v, f u) =
      ((k : ℤ) - (mu : ℤ)) * (∑ v : V, f v * f v) +
      ((lam : ℤ) - (mu : ℤ)) * (∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u) +
      (mu : ℤ) * (∑ v : V, f v) * (∑ v : V, f v) := by
  have hexp : ∑ v : V, (∑ u ∈ G.neighborFinset v, f u) * (∑ w ∈ G.neighborFinset v, f w) =
      ∑ u : V, ∑ w : V, ((G.neighborFinset u ∩ G.neighborFinset w).card : ℤ) * (f u * f w) := by
    trans ∑ v : V, ∑ u : V, ∑ w : V, if G.Adj v u ∧ G.Adj v w then f u * f w else 0
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul]
      trans ∑ u : V, if G.Adj v u then f u * ∑ w ∈ G.neighborFinset v, f w else 0
      · rw [← Finset.sum_filter]
        congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
      · refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hvu : G.Adj v u
        · simp only [hvu, true_and, ↓reduceIte, Finset.mul_sum]
          rw [← Finset.sum_filter]
          congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
        · simp [hvu]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hflt : (Finset.univ.filter fun v : V => G.Adj v u ∧ G.Adj v w) =
          G.neighborFinset u ∩ G.neighborFinset w := by
        ext v; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      rw [hflt]
  rw [hexp]
  have hcn : ∀ u w : V,
      ((G.neighborFinset u ∩ G.neighborFinset w).card : ℤ) =
        ((k : ℤ) - (mu : ℤ)) * (if u = w then 1 else 0) +
        ((lam : ℤ) - (mu : ℤ)) * (if G.Adj u w then 1 else 0) + (mu : ℤ) := by
    intro u w
    by_cases huw : u = w
    · subst huw
      have hna : ¬ G.Adj u u := G.loopless.irrefl u
      simp only [↓reduceIte, hna, Finset.inter_self, hG.deg u]
      ring
    · by_cases hadj : G.Adj u w
      · simp only [huw, ↓reduceIte, hadj, hG.adj_common hadj]
        ring
      · simp only [huw, ↓reduceIte, hadj, hG.nonadj_common huw hadj]
        ring
  have hterm : ∀ u w : V,
      ((G.neighborFinset u ∩ G.neighborFinset w).card : ℤ) * (f u * f w) =
        ((k : ℤ) - (mu : ℤ)) * (if u = w then f u * f w else 0) +
        ((lam : ℤ) - (mu : ℤ)) * (if G.Adj u w then f u * f w else 0) +
        (mu : ℤ) * (f u * f w) := by
    intro u w
    rw [hcn u w]
    by_cases huw : u = w <;> by_cases hadj : G.Adj u w <;> simp [huw, hadj] <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : ∑ u : V, ∑ w : V, ((k : ℤ) - (mu : ℤ)) * (if u = w then f u * f w else 0) =
      ((k : ℤ) - (mu : ℤ)) * ∑ u : V, f u * f u := by
    simp_rw [← Finset.mul_sum, Finset.sum_ite_eq]
    simp
  have h2 : ∑ u : V, ∑ w : V, ((lam : ℤ) - (mu : ℤ)) * (if G.Adj u w then f u * f w else 0) =
      ((lam : ℤ) - (mu : ℤ)) * ∑ u : V, ∑ w ∈ G.neighborFinset u, f u * f w := by
    simp_rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  have h3 : ∑ u : V, ∑ w : V, (mu : ℤ) * (f u * f w) =
      (mu : ℤ) * (∑ u : V, f u) * (∑ w : V, f w) := by
    simp_rw [← Finset.mul_sum, mul_assoc, Finset.sum_mul]
  rw [h1, h2, h3]

/-- Exact SRG parameter identity `n * mu = (k - r) * (k - s)` for any nonempty
`IsStronglyRegular G k lam mu` and any integers `r, s` with `r + s = lam - mu`, `r * s = mu - k`. -/
private lemma srg_card_mul_mu_eq {k lam mu : ℕ} (hG : IsStronglyRegular G k lam mu)
    (hne : 0 < Fintype.card V) {r s : ℤ}
    (hsum : r + s = (lam : ℤ) - (mu : ℤ)) (hprod : r * s = (mu : ℤ) - (k : ℤ)) :
    (Fintype.card V : ℤ) * (mu : ℤ) = ((k : ℤ) - r) * ((k : ℤ) - s) := by
  have h1 := srg_sum_neighborSum_sq hG (fun _ : V => (1 : ℤ))
  have hdeg : ∀ v : V, ∑ _u ∈ G.neighborFinset v, (1 : ℤ) = (k : ℤ) := fun v => by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hG.deg v]
  have hcard : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
  simp only [hdeg, mul_one, Finset.sum_const, nsmul_eq_mul, hcard] at h1
  have hn_pos : (0 : ℤ) < (Fintype.card V : ℤ) := Int.natCast_pos.mpr hne
  have hmul : (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) * (mu : ℤ)) =
      (Fintype.card V : ℤ) * (((k : ℤ) - r) * ((k : ℤ) - s)) := by
    have hrhs : ((k : ℤ) - r) * ((k : ℤ) - s) =
        (k : ℤ) * (k : ℤ) - ((lam : ℤ) - (mu : ℤ)) * (k : ℤ) - ((k : ℤ) - (mu : ℤ)) := by
      rw [← hsum]; linarith [hprod]
    rw [hrhs]
    linarith [h1]
  exact mul_left_cancel₀ (ne_of_gt hn_pos) hmul

/-- General pure-`ℤ` sum-of-squares identity for an eigenvalue root `r` of a nonempty SRG
(`r + s = lam - mu`, `r * s = mu - k`). Swapping `(r, s)` yields both `M₋` and `M₊`! -/
private lemma srg_root_sos_identity_int {k lam mu : ℕ} (hG : IsStronglyRegular G k lam mu)
    (hne : 0 < Fintype.card V) {r s : ℤ}
    (hsum : r + s = (lam : ℤ) - (mu : ℤ)) (hprod : r * s = (mu : ℤ) - (k : ℤ))
    (f : V → ℤ) :
    let n : ℤ := (Fintype.card V : ℤ)
    let S : ℤ := ∑ x : V, f x
    let Q : ℤ := ∑ v : V, f v * f v
    let A : ℤ := ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u
    ∑ v : V, (n * (r * f v - ∑ u ∈ G.neighborFinset v, f u) + ((k : ℤ) - r) * S) ^ 2 =
      n * (r - s) * (n * (r * Q - A) + ((k : ℤ) - r) * S * S) := by
  intro n S Q A
  have hAf_sum : ∑ v : V, ∑ u ∈ G.neighborFinset v, f u = (k : ℤ) * S :=
    srg_sum_neighborSum hG f
  have hAf_sq : ∑ v : V, (∑ u ∈ G.neighborFinset v, f u) * (∑ u ∈ G.neighborFinset v, f u) =
      (-r * s) * Q + (r + s) * A + (mu : ℤ) * S * S := by
    have h := srg_sum_neighborSum_sq hG f
    change _ = ((k : ℤ) - (mu : ℤ)) * Q + ((lam : ℤ) - (mu : ℤ)) * A + (mu : ℤ) * S * S at h
    rw [h, ← hsum]
    have hkm : (k : ℤ) - (mu : ℤ) = -r * s := by linarith
    rw [hkm]
  have hnmu : n * (mu : ℤ) = ((k : ℤ) - r) * ((k : ℤ) - s) :=
    srg_card_mul_mu_eq hG hne hsum hprod
  have hcard : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
  have hpt : ∀ v : V,
      (n * (r * f v - ∑ u ∈ G.neighborFinset v, f u) + ((k : ℤ) - r) * S) ^ 2 =
        (n * n * r * r) * (f v * f v) +
        (-2 * n * n * r) * (∑ u ∈ G.neighborFinset v, f v * f u) +
        (n * n) * ((∑ u ∈ G.neighborFinset v, f u) * (∑ u ∈ G.neighborFinset v, f u)) +
        (2 * n * ((k : ℤ) - r) * r * S) * f v +
        (-2 * n * ((k : ℤ) - r) * S) * (∑ u ∈ G.neighborFinset v, f u) +
        (((k : ℤ) - r) * ((k : ℤ) - r) * S * S) := by
    intro v
    have hfm : f v * (∑ u ∈ G.neighborFinset v, f u) = ∑ u ∈ G.neighborFinset v, f v * f u :=
      Finset.mul_sum ..
    rw [← hfm]; ring
  simp_rw [hpt, Finset.sum_add_distrib]
  have s1 : ∑ v : V, (n * n * r * r) * (f v * f v) = (n * n * r * r) * Q := (Finset.mul_sum ..).symm
  have s2 : ∑ v : V, (-2 * n * n * r) * (∑ u ∈ G.neighborFinset v, f v * f u) =
      (-2 * n * n * r) * A := (Finset.mul_sum ..).symm
  have s3 : ∑ v : V, (n * n) * ((∑ u ∈ G.neighborFinset v, f u) * (∑ u ∈ G.neighborFinset v, f u)) =
      (n * n) * ((-r * s) * Q + (r + s) * A + (mu : ℤ) * S * S) := by
    rw [← Finset.mul_sum, hAf_sq]
  have s4 : ∑ v : V, (2 * n * ((k : ℤ) - r) * r * S) * f v =
      (2 * n * ((k : ℤ) - r) * r * S) * S := (Finset.mul_sum ..).symm
  have s5 : ∑ v : V, (-2 * n * ((k : ℤ) - r) * S) * (∑ u ∈ G.neighborFinset v, f u) =
      (-2 * n * ((k : ℤ) - r) * S) * ((k : ℤ) * S) := by
    rw [← Finset.mul_sum, hAf_sum]
  have s6 : ∑ _v : V, (((k : ℤ) - r) * ((k : ℤ) - r) * S * S) =
      n * (((k : ℤ) - r) * ((k : ℤ) - r) * S * S) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  rw [s1, s2, s3, s4, s5, s6]
  have hS2 : n * n * ((mu : ℤ) * S * S) = n * (((k : ℤ) - r) * ((k : ℤ) - s)) * (S * S) := by
    calc n * n * ((mu : ℤ) * S * S) = n * (n * (mu : ℤ)) * (S * S) := by ring
    _ = n * (((k : ℤ) - r) * ((k : ℤ) - s)) * (S * S) := by rw [hnmu]
  linear_combination hS2

/-- **Universal Pure-`ℤ` SRG Sum-of-Squares PSD & Global Kernel-Lift Theorem (`M₋` and `M₊`):**
For **ANY** nonempty strongly regular graph `IsStronglyRegular G k lam mu` (`|V| = n`), ANY
integer eigenvalues `r > s` (`r + s = lam - mu`, `r * s = mu - k`), and ANY vector `f : V → ℤ`:
1. `M₋` (`r`-bound): `0 ≤ n (r ∑ f² - ∑ f Af) + (k - r) (∑ f)²`, with equality iff
   `∀ v, n (r f v - (Af) v) + (k - r) (∑ f) = 0`.
2. `M₊` (`s`-bound): `0 ≤ n ((-s) ∑ f² + ∑ f Af) - (k - s) (∑ f)²`, with equality iff
   `∀ v, n ((-s) f v + (Af) v) - (k - s) (∑ f) = 0`. -/
theorem srg_mminus_mplus_sos_psd_int {k lam mu : ℕ} (hG : IsStronglyRegular G k lam mu)
    (hne : 0 < Fintype.card V) {r s : ℤ}
    (hsum : r + s = (lam : ℤ) - (mu : ℤ)) (hprod : r * s = (mu : ℤ) - (k : ℤ)) (hsr : s < r)
    (f : V → ℤ) :
    let n : ℤ := (Fintype.card V : ℤ)
    let S : ℤ := ∑ x : V, f x
    let Q : ℤ := ∑ v : V, f v * f v
    let A : ℤ := ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u
    (∑ v : V, (n * (r * f v - ∑ u ∈ G.neighborFinset v, f u) + ((k : ℤ) - r) * S) ^ 2 =
      n * (r - s) * (n * (r * Q - A) + ((k : ℤ) - r) * S * S)) ∧
    0 ≤ n * (r * Q - A) + ((k : ℤ) - r) * S * S ∧
    (n * (r * Q - A) + ((k : ℤ) - r) * S * S = 0 ↔
      ∀ v : V, n * (r * f v - ∑ u ∈ G.neighborFinset v, f u) + ((k : ℤ) - r) * S = 0) ∧
    (∑ v : V, (n * ((-s) * f v + ∑ u ∈ G.neighborFinset v, f u) - ((k : ℤ) - s) * S) ^ 2 =
      n * (r - s) * (n * ((-s) * Q + A) - ((k : ℤ) - s) * S * S)) ∧
    0 ≤ n * ((-s) * Q + A) - ((k : ℤ) - s) * S * S ∧
    (n * ((-s) * Q + A) - ((k : ℤ) - s) * S * S = 0 ↔
      ∀ v : V, n * ((-s) * f v + ∑ u ∈ G.neighborFinset v, f u) - ((k : ℤ) - s) * S = 0) := by
  intro n S Q A
  have hn_pos : (0 : ℤ) < n := Int.natCast_pos.mpr hne
  have hfac_pos : 0 < n * (r - s) := mul_pos hn_pos (by linarith)
  have hidM := srg_root_sos_identity_int hG hne hsum hprod f
  have hidP_raw := srg_root_sos_identity_int hG hne (r := s) (s := r)
    (by linarith) (by linarith) f
  have hidP :
      ∑ v : V, (n * ((-s) * f v + ∑ u ∈ G.neighborFinset v, f u) - ((k : ℤ) - s) * S) ^ 2 =
        n * (r - s) * (n * ((-s) * Q + A) - ((k : ℤ) - s) * S * S) := by
    have hsq_eq :
        ∑ v : V, (n * ((-s) * f v + ∑ u ∈ G.neighborFinset v, f u) - ((k : ℤ) - s) * S) ^ 2 =
        ∑ v : V, (n * (s * f v - ∑ u ∈ G.neighborFinset v, f u) + ((k : ℤ) - s) * S) ^ 2 := by
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hsq_eq, hidP_raw]; ring
  have hnnM : 0 ≤ n * (r * Q - A) + ((k : ℤ) - r) * S * S := by
    have hsum_nn : 0 ≤ ∑ v : V, (n * (r * f v - ∑ u ∈ G.neighborFinset v, f u) +
        ((k : ℤ) - r) * S) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
    nlinarith
  have hnnP : 0 ≤ n * ((-s) * Q + A) - ((k : ℤ) - s) * S * S := by
    have hsum_nn : 0 ≤ ∑ v : V, (n * ((-s) * f v + ∑ u ∈ G.neighborFinset v, f u) -
        ((k : ℤ) - s) * S) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
    nlinarith
  have hiffM : n * (r * Q - A) + ((k : ℤ) - r) * S * S = 0 ↔
      ∀ v : V, n * (r * f v - ∑ u ∈ G.neighborFinset v, f u) + ((k : ℤ) - r) * S = 0 := by
    constructor
    · intro h0
      have hsum0 : ∑ v : V, (n * (r * f v - ∑ u ∈ G.neighborFinset v, f u) +
          ((k : ℤ) - r) * S) ^ 2 = 0 := by rw [hidM, h0, mul_zero]
      intro v
      have hv0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg _)).mp hsum0 v
        (Finset.mem_univ v)
      exact sq_eq_zero_iff.mp hv0
    · intro hall
      have hsum0 : ∑ v : V, (n * (r * f v - ∑ u ∈ G.neighborFinset v, f u) +
          ((k : ℤ) - r) * S) ^ 2 = 0 :=
        Finset.sum_eq_zero fun v _ => by rw [hall v]; ring
      rw [hidM] at hsum0
      exact (mul_eq_zero.mp hsum0).resolve_left (ne_of_gt hfac_pos)
  have hiffP : n * ((-s) * Q + A) - ((k : ℤ) - s) * S * S = 0 ↔
      ∀ v : V, n * ((-s) * f v + ∑ u ∈ G.neighborFinset v, f u) - ((k : ℤ) - s) * S = 0 := by
    constructor
    · intro h0
      have hsum0 : ∑ v : V, (n * ((-s) * f v + ∑ u ∈ G.neighborFinset v, f u) -
          ((k : ℤ) - s) * S) ^ 2 = 0 := by rw [hidP, h0, mul_zero]
      intro v
      have hv0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg _)).mp hsum0 v
        (Finset.mem_univ v)
      exact sq_eq_zero_iff.mp hv0
    · intro hall
      have hsum0 : ∑ v : V, (n * ((-s) * f v + ∑ u ∈ G.neighborFinset v, f u) -
          ((k : ℤ) - s) * S) ^ 2 = 0 :=
        Finset.sum_eq_zero fun v _ => by rw [hall v]; ring
      rw [hidP] at hsum0
      exact (mul_eq_zero.mp hsum0).resolve_left (ne_of_gt hfac_pos)
  exact ⟨hidM, hnnM, hiffM, hidP, hnnP, hiffP⟩

end GeneralSRGSpec

/-! ### Section 2: General `p = 3` Orbit Frame, `u8` Bitmask Bounds, & `p3_case2` `REC_SPEC_V0` -/

section GeneralP3V0

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {g : G ≃g G}

/-- General `p = 3` orbit decomposition of a finite graph `G` under an order-`3` automorphism
`g` (`g³ = 1`): `a0` fixed vertices `fix : Fin a0 → V` and `m` free `3`-orbits represented by
`rep : Fin m → V`, partitioning all `n = a0 + 3 * m` vertices. -/
structure GeneralP3Frame {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (g : G ≃g G) (a0 m : ℕ) where
  hg3 : g ^ 3 = 1
  fix : Fin a0 → V
  fix_fixed : ∀ f : Fin a0, g (fix f) = fix f
  rep : Fin m → V
  vert_bij : Function.Bijective (fun x : Fin a0 ⊕ (Fin m × Fin 3) =>
    match x with
    | Sum.inl f => fix f
    | Sum.inr (i, s) => (g ^ s.val) (rep i))

/-- Vertex `(i, s)` in free orbit `i : Fin m`, shift `s : Fin 3`. -/
def GeneralP3Frame.orbVert {a0 m : ℕ} (F : GeneralP3Frame G g a0 m) (i : Fin m) (s : Fin 3) : V :=
  (g ^ s.val) (F.rep i)

/-- Coordinate equivalence `Fin a0 ⊕ (Fin m × Fin 3) ≃ V` of a `GeneralP3Frame`. -/
noncomputable def GeneralP3Frame.coordEquiv {a0 m : ℕ} (F : GeneralP3Frame G g a0 m) :
    Fin a0 ⊕ (Fin m × Fin 3) ≃ V :=
  Equiv.ofBijective _ F.vert_bij

omit [DecidableRel G.Adj] in
lemma GeneralP3Frame.card_eq {a0 m : ℕ} (F : GeneralP3Frame G g a0 m) :
    Fintype.card V = a0 + 3 * m := by
  have h := Fintype.card_congr F.coordEquiv
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma g_pow_add_fin3 (hg3 : g ^ 3 = 1) (r s : Fin 3) (v : V) :
    (g ^ r.val) ((g ^ s.val) v) = (g ^ (r + s).val) v := by
  have h : g ^ (r.val + s.val) = g ^ (r + s).val := by
    rw [Fin.val_add, ← Nat.div_add_mod (r.val + s.val) 3, pow_add, pow_mul, hg3, one_pow, one_mul]
    rw [Nat.div_add_mod]
  change (g ^ r.val * g ^ s.val) v = _
  rw [← pow_add, h]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma g_pow_shift_adj_fin3 (hg3 : g ^ 3 = 1) (r s k : Fin 3) (x y : V) :
    G.Adj ((g ^ r.val) x) ((g ^ s.val) y) ↔
      G.Adj ((g ^ (r + k).val) x) ((g ^ (s + k).val) y) := by
  rw [← (g ^ k.val).map_rel_iff, g_pow_add_fin3 hg3, g_pow_add_fin3 hg3, add_comm k r, add_comm k s]

omit [DecidableRel G.Adj] in
private lemma GeneralP3Frame.g_pow_fix {a0 m : ℕ} (F : GeneralP3Frame G g a0 m)
    (f : Fin a0) (s : Fin 3) :
    (g ^ s.val) (F.fix f) = F.fix f := by
  fin_cases s
  · simp
  · simpa using F.fix_fixed f
  · change (g ^ 2) (F.fix f) = F.fix f
    rw [pow_succ', pow_one]
    change g (g (F.fix f)) = F.fix f
    rw [F.fix_fixed f, F.fix_fixed f]

omit [DecidableRel G.Adj] in
private lemma GeneralP3Frame.adj_fix_orbVert_iff {a0 m : ℕ} (F : GeneralP3Frame G g a0 m)
    (f : Fin a0) (i : Fin m) (s : Fin 3) :
    G.Adj (F.fix f) (F.orbVert i s) ↔ G.Adj (F.fix f) (F.rep i) := by
  rw [GeneralP3Frame.orbVert, ← (g ^ s.val).map_rel_iff (a := F.fix f) (b := F.rep i),
    F.g_pow_fix f s]

/-- Fixed-to-fixed adjacency matrix `a_ff[f₁][f₂]` (`Bool`). -/
def GeneralP3Frame.aFF {a0 m : ℕ} (F : GeneralP3Frame G g a0 m) (f₁ f₂ : Fin a0) : Bool :=
  decide (G.Adj (F.fix f₁) (F.fix f₂))

/-- Fixed-to-orbit adjacency matrix `a_fo[f][i]` (`Bool`). -/
def GeneralP3Frame.aFO {a0 m : ℕ} (F : GeneralP3Frame G g a0 m) (f : Fin a0) (i : Fin m) : Bool :=
  decide (G.Adj (F.fix f) (F.rep i))

/-- Orbit cross-degree `Q[i, j] = |{s ∈ Fin 3 | rep i ~ g^s (rep j)}| ∈ {0, 1, 2, 3}`. -/
def GeneralP3Frame.orbQ {a0 m : ℕ} (F : GeneralP3Frame G g a0 m) (i j : Fin m) : ℕ :=
  (Finset.univ.filter fun s : Fin 3 => G.Adj (F.rep i) (F.orbVert j s)).card

lemma GeneralP3Frame.aFF_diag {a0 m : ℕ} (F : GeneralP3Frame G g a0 m) (f : Fin a0) :
    F.aFF f f = false := by
  simp [GeneralP3Frame.aFF]

lemma GeneralP3Frame.aFF_symm {a0 m : ℕ} (F : GeneralP3Frame G g a0 m) (f₁ f₂ : Fin a0) :
    F.aFF f₁ f₂ = F.aFF f₂ f₁ := by
  simp [GeneralP3Frame.aFF, G.adj_comm]

lemma GeneralP3Frame.orbQ_symm {a0 m : ℕ} (F : GeneralP3Frame G g a0 m) (i j : Fin m) :
    F.orbQ i j = F.orbQ j i := by
  dsimp only [GeneralP3Frame.orbQ, GeneralP3Frame.orbVert]
  refine Finset.card_bij (fun s _ => -s) ?_ ?_ ?_
  · intro s hs
    have hadj : G.Adj ((g ^ (0 : Fin 3).val) (F.rep i)) ((g ^ s.val) (F.rep j)) := by
      simpa using (Finset.mem_filter.mp hs).2
    have hshift := (g_pow_shift_adj_fin3 F.hg3 0 s (-s) (F.rep i) (F.rep j)).mp hadj
    simp only [zero_add, add_neg_cancel, Fin.val_zero, pow_zero, RelIso.coe_one, id_eq] at hshift
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hshift.symm⟩
  · intro s₁ _ s₂ _ h; exact neg_inj.mp h
  · intro t ht
    refine ⟨-t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, neg_neg t⟩
    have hadj : G.Adj ((g ^ (0 : Fin 3).val) (F.rep j)) ((g ^ t.val) (F.rep i)) := by
      simpa using (Finset.mem_filter.mp ht).2
    have hshift := (g_pow_shift_adj_fin3 F.hg3 0 t (-t) (F.rep j) (F.rep i)).mp hadj
    simp only [zero_add, add_neg_cancel, Fin.val_zero, pow_zero, RelIso.coe_one, id_eq] at hshift
    exact hshift.symm

lemma GeneralP3Frame.orbQ_le_three {a0 m : ℕ} (F : GeneralP3Frame G g a0 m) (i j : Fin m) :
    F.orbQ i j ≤ 3 := by
  calc F.orbQ i j ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_filter_le _ _
  _ = 3 := by simp

/-- On any free `3`-orbit `i`, the diagonal cross-degree `Q[i, i]` is `2` (triangle orbit) if
`rep i ~ g(rep i)`, and `0` (independent orbit) otherwise. -/
lemma GeneralP3Frame.orbQ_diag_eq {a0 m : ℕ} (F : GeneralP3Frame G g a0 m) (i : Fin m) :
    F.orbQ i i = if G.Adj (F.rep i) (g (F.rep i)) then 2 else 0 := by
  have h2 : G.Adj (F.rep i) (F.orbVert i 2) ↔ G.Adj (F.rep i) (g (F.rep i)) := by
    have hsh := g_pow_shift_adj_fin3 F.hg3 0 2 1 (F.rep i) (F.rep i)
    have h21 : (2 : Fin 3) + 1 = 0 := by decide
    simp only [zero_add, h21, Fin.val_zero, Fin.val_one, pow_zero, pow_one, RelIso.coe_one,
      id_eq] at hsh
    rw [GeneralP3Frame.orbVert, hsh, G.adj_comm]
  have h0 : ¬ G.Adj (F.rep i) (F.orbVert i 0) := by
    simp [GeneralP3Frame.orbVert]
  have h1 : G.Adj (F.rep i) (F.orbVert i 1) ↔ G.Adj (F.rep i) (g (F.rep i)) := by
    simp [GeneralP3Frame.orbVert]
  dsimp only [GeneralP3Frame.orbQ]
  by_cases hadj : G.Adj (F.rep i) (g (F.rep i))
  · rw [ite_eq_left hadj]
    have hset : (Finset.univ.filter fun s : Fin 3 => G.Adj (F.rep i) (F.orbVert i s)) = {1, 2} := by
      ext s; fin_cases s <;> simp [h0, h1, h2, hadj]
    rw [hset]; decide
  · rw [ite_eq_right hadj]
    have hset : (Finset.univ.filter fun s : Fin 3 => G.Adj (F.rep i) (F.orbVert i s)) = ∅ := by
      ext s; fin_cases s <;> simp [h0, h1, h2, hadj]
    rw [hset]; rfl

private lemma GeneralP3Frame.orb_edge_sum {a0 m : ℕ} (F : GeneralP3Frame G g a0 m) (i j : Fin m) :
    ∑ r : Fin 3, ∑ s : Fin 3, (if G.Adj (F.orbVert i r) (F.orbVert j s) then (1 : ℤ) else 0) =
      3 * (F.orbQ i j : ℤ) := by
  have hrow : ∀ r : Fin 3,
      (∑ s : Fin 3, if G.Adj (F.orbVert i r) (F.orbVert j s) then (1 : ℤ) else 0) =
        (F.orbQ i j : ℤ) := by
    intro r
    have hbij : ∑ s : Fin 3, (if G.Adj (F.orbVert i r) (F.orbVert j s) then (1 : ℤ) else 0) =
        ∑ t : Fin 3, (if G.Adj (F.rep i) (F.orbVert j t) then (1 : ℤ) else 0) := by
      refine Fintype.sum_equiv (Equiv.subRight r) _ _ fun s => ?_
      have hsh := g_pow_shift_adj_fin3 F.hg3 r s (-r) (F.rep i) (F.rep j)
      have hr0 : r + -r = 0 := add_neg_cancel r
      have hsr : s + -r = s - r := sub_eq_add_neg s r |>.symm
      rw [hr0, hsr, Fin.val_zero, pow_zero, RelIso.coe_one, id_eq] at hsh
      change (if G.Adj ((g ^ r.val) (F.rep i)) ((g ^ s.val) (F.rep j)) then (1 : ℤ) else 0) =
        if G.Adj (F.rep i) ((g ^ (s - r).val) (F.rep j)) then (1 : ℤ) else 0
      simp only [hsh]
    rw [hbij, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- `V_0` lift of unnormalized orbit weights `(wF, wO)` to a `g`-invariant function `V → ℤ`:
`fix f ↦ wF f`, `orbVert i s ↦ wO i`. -/
noncomputable def GeneralP3Frame.liftV0 {a0 m : ℕ} (F : GeneralP3Frame G g a0 m)
    (wF : Fin a0 → ℤ) (wO : Fin m → ℤ) (v : V) : ℤ :=
  match F.coordEquiv.symm v with
  | Sum.inl f => wF f
  | Sum.inr (i, _) => wO i

omit [DecidableRel G.Adj] in
private lemma GeneralP3Frame.liftV0_fix {a0 m : ℕ} (F : GeneralP3Frame G g a0 m)
    (wF : Fin a0 → ℤ) (wO : Fin m → ℤ) (f : Fin a0) :
    F.liftV0 wF wO (F.fix f) = wF f := by
  dsimp only [GeneralP3Frame.liftV0]
  have h : F.coordEquiv.symm (F.fix f) = Sum.inl f :=
    F.coordEquiv.symm_apply_eq.mpr rfl
  rw [h]

omit [DecidableRel G.Adj] in
private lemma GeneralP3Frame.liftV0_orbVert {a0 m : ℕ} (F : GeneralP3Frame G g a0 m)
    (wF : Fin a0 → ℤ) (wO : Fin m → ℤ) (i : Fin m) (s : Fin 3) :
    F.liftV0 wF wO (F.orbVert i s) = wO i := by
  dsimp only [GeneralP3Frame.liftV0]
  have h : F.coordEquiv.symm (F.orbVert i s) = Sum.inr (i, s) :=
    F.coordEquiv.symm_apply_eq.mpr rfl
  rw [h]

omit [DecidableRel G.Adj] in
private lemma GeneralP3Frame.sum_over_coords {a0 m : ℕ} (F : GeneralP3Frame G g a0 m)
    (h : V → ℤ) :
    ∑ v : V, h v = (∑ f : Fin a0, h (F.fix f)) + ∑ i : Fin m, ∑ s : Fin 3, h (F.orbVert i s) := by
  rw [← Fintype.sum_equiv F.coordEquiv _ h (fun _ => rfl), Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  rfl

omit [DecidableRel G.Adj] in
private lemma GeneralP3Frame.liftV0_sum {a0 m : ℕ} (F : GeneralP3Frame G g a0 m)
    (wF : Fin a0 → ℤ) (wO : Fin m → ℤ) :
    ∑ v : V, F.liftV0 wF wO v = (∑ f : Fin a0, wF f) + 3 * (∑ i : Fin m, wO i) := by
  rw [F.sum_over_coords]
  simp_rw [F.liftV0_fix, F.liftV0_orbVert, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  norm_num

omit [DecidableRel G.Adj] in
private lemma GeneralP3Frame.liftV0_sq_sum {a0 m : ℕ} (F : GeneralP3Frame G g a0 m)
    (wF : Fin a0 → ℤ) (wO : Fin m → ℤ) :
    ∑ v : V, F.liftV0 wF wO v * F.liftV0 wF wO v =
      (∑ f : Fin a0, wF f * wF f) + 3 * (∑ i : Fin m, wO i * wO i) := by
  rw [F.sum_over_coords]
  simp_rw [F.liftV0_fix, F.liftV0_orbVert, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  norm_num

/-- Helper: splitting a symmetric double sum over `Fin k` with zero diagonal into `2 * ∑_{i < j}`. -/
private lemma sum_fin_symm_zero_diag {k : ℕ} (h : Fin k → Fin k → ℤ)
    (hdiag : ∀ i, h i i = 0) (hsym : ∀ i j, h j i = h i j) :
    ∑ i : Fin k, ∑ j : Fin k, h i j =
      2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), h i j := by
  have hsplit : ∀ i : Fin k,
      ∑ j : Fin k, h i j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), h i j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i), h i j) := by
    intro i
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin k => i < j)
        (Finset.univ.filter fun j : Fin k => j < i) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.sum_union hdisj]
    have hsub : (Finset.univ.filter fun j : Fin k => i < j) ∪
        (Finset.univ.filter fun j : Fin k => j < i) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.sum_subset hsub]
    intro j _ hnot
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
    have heq : j = i := le_antisymm (not_lt.mp hnot.1) (not_lt.mp hnot.2)
    subst heq; exact hdiag j
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hrev :
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i), h i j =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j), h i j := by
    trans ∑ i : Fin k, ∑ j : Fin k, if j < i then h i j else 0
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => hsym i j
  rw [hrev]; ring

/-- Exact lifted adjacency quadratic form `x(w)ᵀ A x(w)` on `GeneralP3Frame G g a0 m`, matching
`p3_case2/checker/src/lib.rs` `check_spec_v0` term-for-term. -/
private lemma GeneralP3Frame.liftV0_adj_quad {a0 m : ℕ} (F : GeneralP3Frame G g a0 m)
    (wF : Fin a0 → ℤ) (wO : Fin m → ℤ) :
    ∑ v : V, ∑ u ∈ G.neighborFinset v, F.liftV0 wF wO v * F.liftV0 wF wO u =
      3 * (∑ i : Fin m, (F.orbQ i i : ℤ) * (wO i * wO i)) +
      (∑ f₁ : Fin a0, ∑ f₂ ∈ Finset.univ.filter (fun f₂ : Fin a0 => f₁ < f₂),
        if F.aFF f₁ f₂ then 2 * (wF f₁ * wF f₂) else 0) +
      (∑ f : Fin a0, ∑ i : Fin m, if F.aFO f i then 6 * (wF f * wO i) else 0) +
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        6 * (wO i * wO j) * (F.orbQ i j : ℤ)) := by
  have hfull : ∑ v : V, ∑ u ∈ G.neighborFinset v, F.liftV0 wF wO v * F.liftV0 wF wO u =
      ∑ v : V, ∑ u : V, if G.Adj v u then F.liftV0 wF wO v * F.liftV0 wF wO u else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter]; congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  rw [hfull, F.sum_over_coords]
  simp_rw [F.sum_over_coords]
  simp only [F.liftV0_fix, F.liftV0_orbVert, Finset.sum_add_distrib]
  -- 1. Fixed-Fixed block
  have hFF :
      (∑ f₁ : Fin a0, ∑ f₂ : Fin a0,
        if G.Adj (F.fix f₁) (F.fix f₂) then wF f₁ * wF f₂ else 0) =
      ∑ f₁ : Fin a0, ∑ f₂ ∈ Finset.univ.filter (fun f₂ : Fin a0 => f₁ < f₂),
        if F.aFF f₁ f₂ then 2 * (wF f₁ * wF f₂) else 0 := by
    have h2 := sum_fin_symm_zero_diag
      (fun f₁ f₂ : Fin a0 => if G.Adj (F.fix f₁) (F.fix f₂) then wF f₁ * wF f₂ else 0)
      (fun f => by simp)
      (fun f₁ f₂ => by simp [G.adj_comm, mul_comm])
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f₂ _ => ?_
    dsimp only [GeneralP3Frame.aFF]
    by_cases hadj : G.Adj (F.fix f₁) (F.fix f₂) <;> simp [hadj]
  -- 2. Fixed-Orbit and Orbit-Fixed blocks
  have hFO1 :
      (∑ f : Fin a0, ∑ i : Fin m, ∑ s : Fin 3,
        if G.Adj (F.fix f) (F.orbVert i s) then wF f * wO i else 0) =
      ∑ f : Fin a0, ∑ i : Fin m, if F.aFO f i then 3 * (wF f * wO i) else 0 := by
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun i _ => ?_
    simp_rw [F.adj_fix_orbVert_iff, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp only [GeneralP3Frame.aFO]
    by_cases hadj : G.Adj (F.fix f) (F.rep i) <;> simp [hadj]
  have hOF1 :
      (∑ i : Fin m, ∑ s : Fin 3, ∑ f : Fin a0,
        if G.Adj (F.orbVert i s) (F.fix f) then wO i * wF f else 0) =
      ∑ f : Fin a0, ∑ i : Fin m, if F.aFO f i then 3 * (wF f * wO i) else 0 := by
    calc
      (∑ i : Fin m, ∑ s : Fin 3, ∑ f : Fin a0,
        if G.Adj (F.orbVert i s) (F.fix f) then wO i * wF f else 0)
        = ∑ i : Fin m, ∑ f : Fin a0, ∑ s : Fin 3,
            if G.Adj (F.fix f) (F.orbVert i s) then wF f * wO i else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun s _ => ?_
            simp [G.adj_comm, mul_comm]
      _ = ∑ f : Fin a0, ∑ i : Fin m, ∑ s : Fin 3,
            if G.Adj (F.fix f) (F.orbVert i s) then wF f * wO i else 0 := Finset.sum_comm
      _ = ∑ f : Fin a0, ∑ i : Fin m, if F.aFO f i then 3 * (wF f * wO i) else 0 := hFO1
  have hFO_tot :
      (∑ f : Fin a0, ∑ i : Fin m, if F.aFO f i then 3 * (wF f * wO i) else 0) +
      (∑ f : Fin a0, ∑ i : Fin m, if F.aFO f i then 3 * (wF f * wO i) else 0) =
      ∑ f : Fin a0, ∑ i : Fin m, if F.aFO f i then 6 * (wF f * wO i) else 0 := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : F.aFO f i
    · simp [h]; ring
    · simp [h]
  -- 3. Orbit-Orbit block
  have hOO :
      (∑ i : Fin m, ∑ r : Fin 3, ∑ j : Fin m, ∑ s : Fin 3,
        if G.Adj (F.orbVert i r) (F.orbVert j s) then wO i * wO j else 0) =
      3 * (∑ i : Fin m, (F.orbQ i i : ℤ) * (wO i * wO i)) +
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        6 * (wO i * wO j) * (F.orbQ i j : ℤ)) := by
    have hswap :
        (∑ i : Fin m, ∑ r : Fin 3, ∑ j : Fin m, ∑ s : Fin 3,
          if G.Adj (F.orbVert i r) (F.orbVert j s) then wO i * wO j else 0) =
        ∑ i : Fin m, ∑ j : Fin m, 3 * (F.orbQ i j : ℤ) * (wO i * wO j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfac : (∑ r : Fin 3, ∑ s : Fin 3,
          if G.Adj (F.orbVert i r) (F.orbVert j s) then wO i * wO j else 0) =
          (∑ r : Fin 3, ∑ s : Fin 3,
            if G.Adj (F.orbVert i r) (F.orbVert j s) then (1 : ℤ) else 0) * (wO i * wO j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hadj : G.Adj (F.orbVert i r) (F.orbVert j s) <;> simp [hadj]
      rw [hfac, F.orb_edge_sum i j]
    rw [hswap]
    have hsplit :
        (∑ i : Fin m, ∑ j : Fin m, 3 * (F.orbQ i j : ℤ) * (wO i * wO j)) =
        (∑ i : Fin m, 3 * (F.orbQ i i : ℤ) * (wO i * wO i)) +
        (∑ i : Fin m, ∑ j : Fin m,
          if i = j then (0 : ℤ) else 3 * (F.orbQ i j : ℤ) * (wO i * wO j)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      have h0 : (∑ j : Fin m, if i = j then (0 : ℤ) else 3 * (F.orbQ i j : ℤ) * (wO i * wO j)) =
          ∑ j ∈ Finset.univ.erase i,
            if i = j then (0 : ℤ) else 3 * (F.orbQ i j : ℤ) * (wO i * wO j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp
      rw [h0]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [hne]
    rw [hsplit]
    have hdiag : (∑ i : Fin m, 3 * (F.orbQ i i : ℤ) * (wO i * wO i)) =
        3 * (∑ i : Fin m, (F.orbQ i i : ℤ) * (wO i * wO i)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hoff := sum_fin_symm_zero_diag
      (fun i j : Fin m => if i = j then (0 : ℤ) else 3 * (F.orbQ i j : ℤ) * (wO i * wO j))
      (fun i => by simp)
      (fun i j => by
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp only [hij, hji, ↓reduceIte, F.orbQ_symm j i]
          ring)
    rw [hdiag, hoff]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
    simp only [hne, ↓reduceIte]; ring
  rw [hFF, hFO1, hOF1, hOO]
  linarith [hFO_tot]

/-- Exact `u8::trailing_zeros` lower bound for a non-empty `u8` bitmask `qm` (`0 ≤ q < 8`). -/
def u8MaskLb (qm : ℕ) : ℕ :=
  if qm.testBit 0 then 0
  else if qm.testBit 1 then 1
  else if qm.testBit 2 then 2
  else if qm.testBit 3 then 3
  else if qm.testBit 4 then 4
  else if qm.testBit 5 then 5
  else if qm.testBit 6 then 6
  else 7

/-- Exact `7 - u8::leading_zeros` upper bound for a non-empty `u8` bitmask `qm` (`0 ≤ q < 8`). -/
def u8MaskUb (qm : ℕ) : ℕ :=
  if qm.testBit 7 then 7
  else if qm.testBit 6 then 6
  else if qm.testBit 5 then 5
  else if qm.testBit 4 then 4
  else if qm.testBit 3 then 3
  else if qm.testBit 2 then 2
  else if qm.testBit 1 then 1
  else 0

/-- **Exact `u8` Bitmask Bound Specification (`trailing_zeros` & `7 - leading_zeros`):**
For any bitmask `qm : ℕ` and any index `q < 8` with `qm.testBit q = true`:
1. `qm ≠ 0`;
2. `u8MaskLb qm ≤ q ≤ u8MaskUb qm`;
3. `u8MaskLb qm` is the least set bit `< 8` and `u8MaskUb qm` is the greatest set bit `< 8`. -/
theorem u8MaskLb_u8MaskUb_spec (qm q : ℕ) (hq8 : q < 8) (hbit : qm.testBit q = true) :
    qm ≠ 0 ∧
    u8MaskLb qm ≤ q ∧
    q ≤ u8MaskUb qm ∧
    qm.testBit (u8MaskLb qm) = true ∧
    (∀ t < u8MaskLb qm, qm.testBit t = false) ∧
    qm.testBit (u8MaskUb qm) = true ∧
    (∀ t, u8MaskUb qm < t → t < 8 → qm.testBit t = false) := by
  have hne : qm ≠ 0 := by
    intro h0; subst h0; simp at hbit
  have hlb_all : qm.testBit (u8MaskLb qm) = true ∧ ∀ t < u8MaskLb qm, qm.testBit t = false := by
    by_cases h0 : qm.testBit 0 = true
    · have hv : u8MaskLb qm = 0 := by simp [u8MaskLb, h0]
      rw [hv]; exact ⟨h0, fun t ht => by omega⟩
    · have h0f : qm.testBit 0 = false := Bool.eq_false_iff.mpr h0
      by_cases h1 : qm.testBit 1 = true
      · have hv : u8MaskLb qm = 1 := by simp [u8MaskLb, h0f, h1]
        rw [hv]; refine ⟨h1, fun t ht => ?_⟩; have : t = 0 := by omega
        subst this; exact h0f
      · have h1f : qm.testBit 1 = false := Bool.eq_false_iff.mpr h1
        by_cases h2 : qm.testBit 2 = true
        · have hv : u8MaskLb qm = 2 := by simp [u8MaskLb, h0f, h1f, h2]
          rw [hv]; refine ⟨h2, fun t ht => ?_⟩
          have : t = 0 ∨ t = 1 := by omega
          rcases this with rfl | rfl <;> assumption
        · have h2f : qm.testBit 2 = false := Bool.eq_false_iff.mpr h2
          by_cases h3 : qm.testBit 3 = true
          · have hv : u8MaskLb qm = 3 := by simp [u8MaskLb, h0f, h1f, h2f, h3]
            rw [hv]; refine ⟨h3, fun t ht => ?_⟩
            have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
            rcases this with rfl | rfl | rfl <;> assumption
          · have h3f : qm.testBit 3 = false := Bool.eq_false_iff.mpr h3
            by_cases h4 : qm.testBit 4 = true
            · have hv : u8MaskLb qm = 4 := by simp [u8MaskLb, h0f, h1f, h2f, h3f, h4]
              rw [hv]; refine ⟨h4, fun t ht => ?_⟩
              have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
              rcases this with rfl | rfl | rfl | rfl <;> assumption
            · have h4f : qm.testBit 4 = false := Bool.eq_false_iff.mpr h4
              by_cases h5 : qm.testBit 5 = true
              · have hv : u8MaskLb qm = 5 := by simp [u8MaskLb, h0f, h1f, h2f, h3f, h4f, h5]
                rw [hv]; refine ⟨h5, fun t ht => ?_⟩
                have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption
              · have h5f : qm.testBit 5 = false := Bool.eq_false_iff.mpr h5
                by_cases h6 : qm.testBit 6 = true
                · have hv : u8MaskLb qm = 6 := by simp [u8MaskLb, h0f, h1f, h2f, h3f, h4f, h5f, h6]
                  rw [hv]; refine ⟨h6, fun t ht => ?_⟩
                  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
                  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
                · have h6f : qm.testBit 6 = false := Bool.eq_false_iff.mpr h6
                  have hv : u8MaskLb qm = 7 := by simp [u8MaskLb, h0f, h1f, h2f, h3f, h4f, h5f, h6f]
                  have hq7 : q = 7 := by
                    by_contra hne7
                    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
                    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      exact Bool.false_ne_true (by simp_all)
                  rw [hv]; refine ⟨hq7 ▸ hbit, fun t ht => ?_⟩
                  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
                  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hub_all : qm.testBit (u8MaskUb qm) = true ∧
      ∀ t, u8MaskUb qm < t → t < 8 → qm.testBit t = false := by
    by_cases h7 : qm.testBit 7 = true
    · have hv : u8MaskUb qm = 7 := by simp [u8MaskUb, h7]
      rw [hv]; exact ⟨h7, fun t ht ht8 => by omega⟩
    · have h7f : qm.testBit 7 = false := Bool.eq_false_iff.mpr h7
      by_cases h6 : qm.testBit 6 = true
      · have hv : u8MaskUb qm = 6 := by simp [u8MaskUb, h7f, h6]
        rw [hv]; refine ⟨h6, fun t ht ht8 => ?_⟩; have : t = 7 := by omega
        subst this; exact h7f
      · have h6f : qm.testBit 6 = false := Bool.eq_false_iff.mpr h6
        by_cases h5 : qm.testBit 5 = true
        · have hv : u8MaskUb qm = 5 := by simp [u8MaskUb, h7f, h6f, h5]
          rw [hv]; refine ⟨h5, fun t ht ht8 => ?_⟩
          have : t = 6 ∨ t = 7 := by omega
          rcases this with rfl | rfl <;> assumption
        · have h5f : qm.testBit 5 = false := Bool.eq_false_iff.mpr h5
          by_cases h4 : qm.testBit 4 = true
          · have hv : u8MaskUb qm = 4 := by simp [u8MaskUb, h7f, h6f, h5f, h4]
            rw [hv]; refine ⟨h4, fun t ht ht8 => ?_⟩
            have : t = 5 ∨ t = 6 ∨ t = 7 := by omega
            rcases this with rfl | rfl | rfl <;> assumption
          · have h4f : qm.testBit 4 = false := Bool.eq_false_iff.mpr h4
            by_cases h3 : qm.testBit 3 = true
            · have hv : u8MaskUb qm = 3 := by simp [u8MaskUb, h7f, h6f, h5f, h4f, h3]
              rw [hv]; refine ⟨h3, fun t ht ht8 => ?_⟩
              have : t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
              rcases this with rfl | rfl | rfl | rfl <;> assumption
            · have h3f : qm.testBit 3 = false := Bool.eq_false_iff.mpr h3
              by_cases h2 : qm.testBit 2 = true
              · have hv : u8MaskUb qm = 2 := by simp [u8MaskUb, h7f, h6f, h5f, h4f, h3f, h2]
                rw [hv]; refine ⟨h2, fun t ht ht8 => ?_⟩
                have : t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption
              · have h2f : qm.testBit 2 = false := Bool.eq_false_iff.mpr h2
                by_cases h1 : qm.testBit 1 = true
                · have hv : u8MaskUb qm = 1 := by simp [u8MaskUb, h7f, h6f, h5f, h4f, h3f, h2f, h1]
                  rw [hv]; refine ⟨h1, fun t ht ht8 => ?_⟩
                  have : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
                  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
                · have h1f : qm.testBit 1 = false := Bool.eq_false_iff.mpr h1
                  have hv : u8MaskUb qm = 0 := by simp [u8MaskUb, h7f, h6f, h5f, h4f, h3f, h2f, h1f]
                  have hq0 : q = 0 := by
                    by_contra hne0
                    have : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
                    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      exact Bool.false_ne_true (by simp_all)
                  rw [hv]; refine ⟨hq0 ▸ hbit, fun t ht ht8 => ?_⟩
                  have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
                  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hlb_le : u8MaskLb qm ≤ q := by
    by_contra hlt
    exact Bool.false_ne_true ((hlb_all.2 q (by omega)).symm.trans hbit)
  have hub_ge : q ≤ u8MaskUb qm := by
    by_contra hlt
    exact Bool.false_ne_true ((hub_all.2 q (by omega) hq8).symm.trans hbit)
  exact ⟨hne, hlb_le, hub_ge, hlb_all.1, hlb_all.2, hub_all.1, hub_all.2⟩

/-- Exact adversarial `i128` evaluator of `p3_case2/checker/src/lib.rs` `check_spec_v0` for both
`sign = false` (`0`, `M₋`) and `sign = true` (`1`, `M₊`). -/
def p3V0CheckSpecV0Val {a0 m : ℕ}
    (n k r s : ℤ)
    (aFF : Fin a0 → Fin a0 → Bool)
    (aFO : Fin a0 → Fin m → Bool)
    (qII : Fin m → ℕ)
    (qMask : Fin m → Fin m → ℕ)
    (sign : Bool)
    (wF : Fin a0 → ℤ)
    (wO : Fin m → ℤ) : ℤ :=
  let wGW : ℤ := (∑ f : Fin a0, wF f * wF f) + 3 * (∑ i : Fin m, wO i * wO i)
  let dW : ℤ := (∑ f : Fin a0, wF f) + 3 * (∑ i : Fin m, wO i)
  let xAX : ℤ :=
    3 * (∑ i : Fin m, (qII i : ℤ) * (wO i * wO i)) +
    (∑ f₁ : Fin a0, ∑ f₂ ∈ Finset.univ.filter (fun f₂ : Fin a0 => f₁ < f₂),
      if aFF f₁ f₂ then 2 * (wF f₁ * wF f₂) else 0) +
    (∑ f : Fin a0, ∑ i : Fin m, if aFO f i then 6 * (wF f * wO i) else 0) +
    (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
      let prod : ℤ := wO i * wO j
      let qm : ℕ := qMask i j
      let qv : ℤ :=
        if !sign then
          if 0 < prod then (u8MaskLb qm : ℤ) else (u8MaskUb qm : ℤ)
        else
          if 0 < prod then (u8MaskUb qm : ℤ) else (u8MaskLb qm : ℤ)
      6 * prod * qv)
  if !sign then
    n * (r * wGW - xAX) + (k - r) * dW * dW
  else
    n * ((-s) * wGW + xAX) - (k - s) * dW * dW

/-- **Exact `p3_case2/checker/src/lib.rs` `REC_SPEC_V0` (`0x09`) Soundness (General SRG):**
For **ANY** strongly regular graph `IsStronglyRegular G k lam mu` with a `GeneralP3Frame G g a0 m`
(`|V| = a0 + 3 * m > 0`), ANY integer eigenvalues `r > s` (`r + s = lam - mu`, `r * s = mu - k`),
ANY sound bitmask table `qMask` covering `F.orbQ i j` on every active pair (`i < j`, `wO i ≠ 0`,
`wO j ≠ 0`), and BOTH signs `sign = false` (`0`, `M₋`) and `sign = true` (`1`, `M₊`):
1. `F.aFF` is loopless & symmetric, `F.orbQ i i ∈ {0, 2}`, and `qMask i j ≠ 0` on every active pair;
2. `0 ≤ p3V0CheckSpecV0Val ...`;
3. In particular, **`p3V0CheckSpecV0Val ... < 0` is impossible (`False`)**! -/
theorem srg_p3_rec_spec_v0_sound {k lam mu a0 m : ℕ}
    (hG : IsStronglyRegular G k lam mu) (F : GeneralP3Frame G g a0 m) (hne : 0 < a0 + 3 * m)
    {r s : ℤ} (hsum : r + s = (lam : ℤ) - (mu : ℤ)) (hprod : r * s = (mu : ℤ) - (k : ℤ))
    (hsr : s < r)
    (qMask : Fin m → Fin m → ℕ) (sign : Bool)
    (wF : Fin a0 → ℤ) (wO : Fin m → ℤ)
    (hq : ∀ i j : Fin m, i < j → wO i ≠ 0 → wO j ≠ 0 → (qMask i j).testBit (F.orbQ i j) = true) :
    (∀ f : Fin a0, F.aFF f f = false) ∧
    (∀ f₁ f₂ : Fin a0, F.aFF f₁ f₂ = F.aFF f₂ f₁) ∧
    (∀ i : Fin m, F.orbQ i i = 0 ∨ F.orbQ i i = 2) ∧
    (∀ i j : Fin m, i < j → wO i ≠ 0 → wO j ≠ 0 → qMask i j ≠ 0) ∧
    0 ≤ p3V0CheckSpecV0Val ((a0 + 3 * m : ℕ) : ℤ) (k : ℤ) r s F.aFF F.aFO (fun i => F.orbQ i i)
      qMask sign wF wO ∧
    (p3V0CheckSpecV0Val ((a0 + 3 * m : ℕ) : ℤ) (k : ℤ) r s F.aFF F.aFO (fun i => F.orbQ i i)
      qMask sign wF wO < 0 → False) := by
  have hcard : Fintype.card V = a0 + 3 * m := F.card_eq
  have hneV : 0 < Fintype.card V := hcard ▸ hne
  have hqii : ∀ i : Fin m, F.orbQ i i = 0 ∨ F.orbQ i i = 2 := fun i => by
    rw [F.orbQ_diag_eq i]
    by_cases h : G.Adj (F.rep i) (g (F.rep i))
    · right; simp [h]
    · left; simp [h]
  have hqne : ∀ i j : Fin m, i < j → wO i ≠ 0 → wO j ≠ 0 → qMask i j ≠ 0 := fun i j hij hi hj =>
    (u8MaskLb_u8MaskUb_spec (qMask i j) (F.orbQ i j) (by have := F.orbQ_le_three i j; omega)
      (hq i j hij hi hj)).1
  have hspec := srg_mminus_mplus_sos_psd_int hG hneV hsum hprod hsr (F.liftV0 wF wO)
  have hS := F.liftV0_sum wF wO
  have hQ := F.liftV0_sq_sum wF wO
  have hA := F.liftV0_adj_quad wF wO
  have hn_nonneg : (0 : ℤ) ≤ ((a0 + 3 * m : ℕ) : ℤ) := Int.natCast_nonneg _
  have hval_nonneg :
      0 ≤ p3V0CheckSpecV0Val ((a0 + 3 * m : ℕ) : ℤ) (k : ℤ) r s F.aFF F.aFO (fun i => F.orbQ i i)
        qMask sign wF wO := by
    cases sign
    · -- sign = false (M_-)
      have hpsd : 0 ≤ ((a0 + 3 * m : ℕ) : ℤ) *
          (r * (∑ v : V, F.liftV0 wF wO v * F.liftV0 wF wO v) -
            ∑ v : V, ∑ u ∈ G.neighborFinset v, F.liftV0 wF wO v * F.liftV0 wF wO u) +
          ((k : ℤ) - r) * (∑ v : V, F.liftV0 wF wO v) * (∑ v : V, F.liftV0 wF wO v) := by
        simpa [hcard] using hspec.2.1
      rw [hS, hQ, hA] at hpsd
      have hq_le :
          (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
            6 * (wO i * wO j) *
              (if 0 < wO i * wO j then (u8MaskLb (qMask i j) : ℤ)
               else (u8MaskUb (qMask i j) : ℤ))) ≤
          (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
            6 * (wO i * wO j) * (F.orbQ i j : ℤ)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        have hij : i < j := (Finset.mem_filter.mp hj).2
        by_cases hzero : wO i = 0 ∨ wO j = 0
        · rcases hzero with hi | hj' <;> simp [*]
        · push Not at hzero
          have hsp := u8MaskLb_u8MaskUb_spec (qMask i j) (F.orbQ i j)
            (by have := F.orbQ_le_three i j; omega) (hq i j hij hzero.1 hzero.2)
          have hlb : (u8MaskLb (qMask i j) : ℤ) ≤ (F.orbQ i j : ℤ) := Int.ofNat_le.mpr hsp.2.1
          have hub : (F.orbQ i j : ℤ) ≤ (u8MaskUb (qMask i j) : ℤ) := Int.ofNat_le.mpr hsp.2.2.1
          by_cases hp : 0 < wO i * wO j
          · simp only [hp, ↓reduceIte]; nlinarith
          · simp only [hp, ↓reduceIte]; nlinarith
      dsimp only [p3V0CheckSpecV0Val]
      simp only [Bool.not_false, ↓reduceIte]
      nlinarith
    · -- sign = true (M_+)
      have hpsd : 0 ≤ ((a0 + 3 * m : ℕ) : ℤ) *
          ((-s) * (∑ v : V, F.liftV0 wF wO v * F.liftV0 wF wO v) +
            ∑ v : V, ∑ u ∈ G.neighborFinset v, F.liftV0 wF wO v * F.liftV0 wF wO u) -
          ((k : ℤ) - s) * (∑ v : V, F.liftV0 wF wO v) * (∑ v : V, F.liftV0 wF wO v) := by
        simpa [hcard] using hspec.2.2.2.2.1
      rw [hS, hQ, hA] at hpsd
      have hq_le :
          (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
            6 * (wO i * wO j) * (F.orbQ i j : ℤ)) ≤
          (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
            6 * (wO i * wO j) *
              (if 0 < wO i * wO j then (u8MaskUb (qMask i j) : ℤ)
               else (u8MaskLb (qMask i j) : ℤ))) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        have hij : i < j := (Finset.mem_filter.mp hj).2
        by_cases hzero : wO i = 0 ∨ wO j = 0
        · rcases hzero with hi | hj' <;> simp [*]
        · push Not at hzero
          have hsp := u8MaskLb_u8MaskUb_spec (qMask i j) (F.orbQ i j)
            (by have := F.orbQ_le_three i j; omega) (hq i j hij hzero.1 hzero.2)
          have hlb : (u8MaskLb (qMask i j) : ℤ) ≤ (F.orbQ i j : ℤ) := Int.ofNat_le.mpr hsp.2.1
          have hub : (F.orbQ i j : ℤ) ≤ (u8MaskUb (qMask i j) : ℤ) := Int.ofNat_le.mpr hsp.2.2.1
          by_cases hp : 0 < wO i * wO j
          · simp only [hp, ↓reduceIte]; nlinarith
          · simp only [hp, ↓reduceIte]; nlinarith
      dsimp only [p3V0CheckSpecV0Val]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      nlinarith
  exact ⟨F.aFF_diag, F.aFF_symm, hqii, hqne, hval_nonneg, fun hlt => by linarith⟩

/-- Every Conway-99 `Case2Frame G g` yields a `GeneralP3Frame G g 3 32`. -/
def Case2Frame.toGeneralP3Frame (F : Case2Frame G g) : GeneralP3Frame G g 3 32 where
  hg3 := F.hg3
  fix := F.fix
  fix_fixed := F.fix_fixed
  rep := F.rep
  vert_bij := by
    convert F.vert_bij using 1
    funext x
    rcases x with r | ⟨i, s⟩ <;> rfl

/-- **Exact Conway-99 `p = 3` Case-2 `REC_SPEC_V0` (`0x09`) Soundness (`Case2Frame`):**
Specializes `srg_p3_rec_spec_v0_sound` to ANY Conway-99 `Case2Frame G g` with its concrete
`K₃` `a_ff`, `U_r` `a_fo`, and `T = {12, 13}` `q_ii` header (`n = 99, k = 14, r = 3, s = -4`),
for BOTH `sign = false` (`0`, `M₋`) and `sign = true` (`1`, `M₊`). -/
theorem conway99_case2_rec_spec_v0_sound (F : Case2Frame G g)
    (qMask : Fin 32 → Fin 32 → ℕ) (sign : Bool)
    (wF : Fin 3 → ℤ) (wO : Fin 32 → ℤ)
    (hq : ∀ i j : Fin 32, i < j → wO i ≠ 0 → wO j ≠ 0 →
      (qMask i j).testBit (F.toGeneralP3Frame.orbQ i j) = true) :
    let aFF : Fin 3 → Fin 3 → Bool := fun f₁ f₂ => decide (f₁ ≠ f₂)
    let aFO : Fin 3 → Fin 32 → Bool := fun f i => decide (i.val / 4 = f.val)
    let qII : Fin 32 → ℕ := fun i => if i.val = 12 ∨ i.val = 13 then 2 else 0
    0 ≤ p3V0CheckSpecV0Val 99 14 3 (-4) aFF aFO qII qMask sign wF wO ∧
    (p3V0CheckSpecV0Val 99 14 3 (-4) aFF aFO qII qMask sign wF wO < 0 → False) := by
  intro aFF aFO qII
  have haFF : F.toGeneralP3Frame.aFF = aFF := by
    ext f₁ f₂
    dsimp only [GeneralP3Frame.aFF, Case2Frame.toGeneralP3Frame, aFF]
    by_cases h : f₁ = f₂
    · subst h; simp
    · simp [h, F.fix_adj f₁ f₂ h]
  have haFO : F.toGeneralP3Frame.aFO = aFO := by
    ext f i
    dsimp only [GeneralP3Frame.aFO, Case2Frame.toGeneralP3Frame, aFO]
    simp [F.rep_fix_adj f i]
  have hqII : (fun i => F.toGeneralP3Frame.orbQ i i) = qII := by
    ext i
    rw [F.toGeneralP3Frame.orbQ_diag_eq i]
    dsimp only [Case2Frame.toGeneralP3Frame, qII]
    simp [F.rep_t_iff i]
  have hgen := srg_p3_rec_spec_v0_sound F.hG.toIsStronglyRegular F.toGeneralP3Frame
    (by norm_num : 0 < 3 + 3 * 32) (r := 3) (s := -4) (by norm_num) (by norm_num) (by norm_num)
    qMask sign wF wO hq
  rw [haFF, haFO, hqII] at hgen
  exact ⟨by simpa using hgen.2.2.2.2.1, by simpa using hgen.2.2.2.2.2⟩

end GeneralP3V0

/-! ### Section 3: Exact `p3_case1/checker/src/lib.rs` `REC_SPEC_V0` Soundness (`K_-^{(33)} ⪰ 0`) -/

section Case1RecSpecV0

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {g : G ≃g G}

/-- Bridge a `P3Case1Frame G g` (`6` triangle orbits `T`, `27` independent orbits `I`) to
`GeneralP3Frame G g 0 33` with `0..5 = T` and `6..32 = I`. -/
def P3Case1Frame.toGeneralP3Frame (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1) :
    GeneralP3Frame G g 0 33 where
  hg3 := hg3
  fix := Fin.elim0
  fix_fixed := fun f => f.elim0
  rep := fun o =>
    if h : o.val < 6 then F.tRep ⟨o.val, h⟩
    else F.iRep ⟨o.val - 6, by omega⟩
  vert_bij := by
    let e : (Fin 0 ⊕ (Fin 33 × Fin 3)) ≃ ((Fin 6 ⊕ Fin 27) × Fin 3) :=
      { toFun := fun x => match x with
          | Sum.inl f => f.elim0
          | Sum.inr (o, s) =>
            if h : o.val < 6 then (Sum.inl ⟨o.val, h⟩, s)
            else (Sum.inr ⟨o.val - 6, by omega⟩, s)
        invFun := fun y => match y with
          | (Sum.inl a, s) => Sum.inr (⟨a.val, by omega⟩, s)
          | (Sum.inr u, s) => Sum.inr (⟨6 + u.val, by omega⟩, s)
        left_inv := fun x => by
          rcases x with f | ⟨o, s⟩
          · exact f.elim0
          · by_cases h : o.val < 6
            · simp only [dite_eq_left h]
            · simp only [dite_eq_right h]
              exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)
        right_inv := fun y => by
          rcases y with ⟨a | u, s⟩
          · have ha : a.val < 6 := a.isLt
            simp only [dite_eq_left ha]
          · have hu : ¬ (6 + u.val < 6) := by omega
            simp only [dite_eq_right hu]
            exact Prod.ext (congrArg Sum.inr (Fin.ext (by dsimp only; omega))) rfl }
    convert F.vert_bij.comp e.bijective using 1
    funext x
    rcases x with f | ⟨o, s⟩
    · exact f.elim0
    · dsimp only [Function.comp, e]
      by_cases h : o.val < 6 <;> simp [h]

/-- `T`-to-`I` orbit adjacency predicate `X[t, a]` on a `P3Case1Frame`. -/
def P3Case1Frame.xAdj (F : P3Case1Frame G g) (t : Fin 6) (a : Fin 27) : Prop :=
  ∃ s : Fin 3, G.Adj (F.tVert t 0) (F.iVert a s)

/-- `I`-to-`I` cross-degree `Q[a, b] = |{s ∈ Fin 3 | iVert a 0 ~ iVert b s}| ∈ {0, 1, 2}`. -/
def P3Case1Frame.iOrbQ (F : P3Case1Frame G g) (a b : Fin 27) : ℕ :=
  (Finset.univ.filter fun s : Fin 3 => G.Adj (F.iVert a 0) (F.iVert b s)).card

/-- Exact `i128` evaluator of `p3_case1/checker/src/lib.rs` `check_spec_v0`:
`9 * sum_sq + sum_w * sum_w - 6 * (wt_sq + h_quad + tx_quad + q_worst)`. -/
def p3Case1CheckSpecV0Val
    (hAdj : Fin 6 → Fin 6 → Bool)
    (xAdjB : Fin 6 → Fin 27 → Bool)
    (qMask : Fin 27 → Fin 27 → ℕ)
    (wT : Fin 6 → ℤ)
    (wI : Fin 27 → ℤ) : ℤ :=
  let sumW : ℤ := (∑ t : Fin 6, wT t) + (∑ a : Fin 27, wI a)
  let sumSq : ℤ := (∑ t : Fin 6, wT t * wT t) + (∑ a : Fin 27, wI a * wI a)
  let wtSq : ℤ := ∑ t : Fin 6, wT t * wT t
  let hQuad : ℤ :=
    ∑ t₁ : Fin 6, ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin 6 => t₁ < t₂),
      if hAdj t₁ t₂ then wT t₁ * wT t₂ else 0
  let txQuad : ℤ :=
    ∑ t : Fin 6, ∑ a : Fin 27, if xAdjB t a then wT t * wI a else 0
  let qWorst : ℤ :=
    ∑ a : Fin 27, ∑ b ∈ Finset.univ.filter (fun b : Fin 27 => a < b),
      let prod : ℤ := wI a * wI b
      let qm : ℕ := qMask a b
      let qv : ℤ := if 0 < prod then (u8MaskLb qm : ℤ) else (u8MaskUb qm : ℤ)
      prod * qv
  9 * sumSq + sumW * sumW - 6 * (wtSq + hQuad + txQuad + qWorst)

/-- Helper: split a sum over `Fin 33` into `Fin 6` (`0..5`) and `Fin 27` (`6..32`). -/
private lemma sum_fin33_split (f : Fin 33 → ℤ) :
    ∑ o : Fin 33, f o =
      (∑ t : Fin 6, f ⟨t.val, by omega⟩) + (∑ a : Fin 27, f ⟨6 + a.val, by omega⟩) := by
  let e : Fin 6 ⊕ Fin 27 ≃ Fin 33 :=
    { toFun := fun x => match x with
        | Sum.inl t => ⟨t.val, by omega⟩
        | Sum.inr a => ⟨6 + a.val, by omega⟩
      invFun := fun o =>
        if h : o.val < 6 then Sum.inl ⟨o.val, h⟩
        else Sum.inr ⟨o.val - 6, by omega⟩
      left_inv := fun x => by
        rcases x with t | a
        · have ht : t.val < 6 := t.isLt; simp [ht]
        · have ha : ¬ (6 + a.val < 6) := by omega
          simp only [dite_eq_right ha]; exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
      right_inv := fun o => by
        by_cases h : o.val < 6
        · simp only [dite_eq_left h]
        · simp only [dite_eq_right h]; exact Fin.ext (by dsimp only; omega) }
  rw [← Fintype.sum_equiv e _ f (fun _ => rfl), Fintype.sum_sum_type]
  rfl

/-- Helper: split a strictly-upper-triangular sum over `Fin 33` into `T×T`, `T×I`, and `I×I`. -/
private lemma sum_fin33_lt_split (h : Fin 33 → Fin 33 → ℤ) :
    (∑ i : Fin 33, ∑ j ∈ Finset.univ.filter (fun j : Fin 33 => i < j), h i j) =
      (∑ t₁ : Fin 6, ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin 6 => t₁ < t₂),
        h ⟨t₁.val, by omega⟩ ⟨t₂.val, by omega⟩) +
      (∑ t : Fin 6, ∑ a : Fin 27, h ⟨t.val, by omega⟩ ⟨6 + a.val, by omega⟩) +
      (∑ a : Fin 27, ∑ b ∈ Finset.univ.filter (fun b : Fin 27 => a < b),
        h ⟨6 + a.val, by omega⟩ ⟨6 + b.val, by omega⟩) := by
  have h1 : ∀ i : Fin 33,
      (∑ j ∈ Finset.univ.filter (fun j : Fin 33 => i < j), h i j) =
        ∑ j : Fin 33, if i < j then h i j else 0 := fun i => Finset.sum_filter _ _
  simp_rw [h1]
  rw [sum_fin33_split]
  simp_rw [sum_fin33_split, Finset.sum_add_distrib]
  have hTT :
      (∑ t₁ : Fin 6, ∑ t₂ : Fin 6,
        if (⟨t₁.val, by omega⟩ : Fin 33) < ⟨t₂.val, by omega⟩ then
          h ⟨t₁.val, by omega⟩ ⟨t₂.val, by omega⟩ else 0) =
      ∑ t₁ : Fin 6, ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin 6 => t₁ < t₂),
        h ⟨t₁.val, by omega⟩ ⟨t₂.val, by omega⟩ := by
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext t₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.lt_def]) fun _ _ => rfl
  have hTI :
      (∑ t : Fin 6, ∑ a : Fin 27,
        if (⟨t.val, by omega⟩ : Fin 33) < ⟨6 + a.val, by omega⟩ then
          h ⟨t.val, by omega⟩ ⟨6 + a.val, by omega⟩ else 0) =
      ∑ t : Fin 6, ∑ a : Fin 27, h ⟨t.val, by omega⟩ ⟨6 + a.val, by omega⟩ := by
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => ?_
    have hlt : (⟨t.val, by omega⟩ : Fin 33) < ⟨6 + a.val, by omega⟩ := by
      simp only [Fin.lt_def]; omega
    simp [hlt]
  have hIT :
      (∑ a : Fin 27, ∑ t : Fin 6,
        if (⟨6 + a.val, by omega⟩ : Fin 33) < ⟨t.val, by omega⟩ then
          h ⟨6 + a.val, by omega⟩ ⟨t.val, by omega⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun t _ => ?_
    have hnot : ¬ ((⟨6 + a.val, by omega⟩ : Fin 33) < ⟨t.val, by omega⟩) := by
      simp only [Fin.lt_def]; omega
    simp [hnot]
  have hII :
      (∑ a : Fin 27, ∑ b : Fin 27,
        if (⟨6 + a.val, by omega⟩ : Fin 33) < ⟨6 + b.val, by omega⟩ then
          h ⟨6 + a.val, by omega⟩ ⟨6 + b.val, by omega⟩ else 0) =
      ∑ a : Fin 27, ∑ b ∈ Finset.univ.filter (fun b : Fin 27 => a < b),
        h ⟨6 + a.val, by omega⟩ ⟨6 + b.val, by omega⟩ := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega
  rw [hTT, hTI, hIT, hII, zero_add]

/-- **Exact `p3_case1/checker/src/lib.rs` `REC_SPEC_V0` (`0x09`) Soundness (`K_-^{(33)} ⪰ 0`):**
For **ANY** `P3Case1Frame G g` (`hg3 : g ^ 3 = 1`) of **ANY** Conway-99 graph `hG : IsConway99 G`,
any `hAdj`, `xAdjB` matching `F.h6Graph hg3` and `F.xAdj`, any `qMask` covering `F.iOrbQ a b` on
every active `I × I` pair (`a < b`, `wI a ≠ 0`, `wI b ≠ 0`):
1. Every `I × I` cross-degree satisfies `F.iOrbQ a b ≤ 2` (`Q = 3` never occurs in Case 1, and
   `qMask a b ≠ 0` on every active pair);
2. `0 ≤ 9 * sum_sq + sum_w * sum_w - 6 * (wt_sq + h_quad + tx_quad + q_worst)`;
3. In particular, **`p3Case1CheckSpecV0Val hAdj xAdjB qMask wT wI < 0` is impossible (`False`)**! -/
theorem conway99_case1_rec_spec_v0_sound (hG : IsConway99 G) (F : P3Case1Frame G g)
    (hg3 : g ^ 3 = 1)
    (hAdj : Fin 6 → Fin 6 → Bool) (xAdjB : Fin 6 → Fin 27 → Bool)
    (hh : ∀ t₁ t₂ : Fin 6, t₁ < t₂ → (hAdj t₁ t₂ = true ↔ (F.h6Graph hg3).Adj t₁ t₂))
    (hx : ∀ t : Fin 6, ∀ a : Fin 27, (xAdjB t a = true ↔ F.xAdj t a))
    (qMask : Fin 27 → Fin 27 → ℕ)
    (wT : Fin 6 → ℤ) (wI : Fin 27 → ℤ)
    (hq : ∀ a b : Fin 27, a < b → wI a ≠ 0 → wI b ≠ 0 →
      (qMask a b).testBit (F.iOrbQ a b) = true) :
    (∀ a b : Fin 27, F.iOrbQ a b ≤ 2) ∧
    (∀ a b : Fin 27, a < b → wI a ≠ 0 → wI b ≠ 0 → qMask a b ≠ 0) ∧
    0 ≤ p3Case1CheckSpecV0Val hAdj xAdjB qMask wT wI ∧
    (p3Case1CheckSpecV0Val hAdj xAdjB qMask wT wI < 0 → False) := by
  have hiQ_le2 : ∀ a b : Fin 27, F.iOrbQ a b ≤ 2 := fun a b =>
    F.iVert_adj_card_le_two hG hg3 a b
  have hqne : ∀ a b : Fin 27, a < b → wI a ≠ 0 → wI b ≠ 0 → qMask a b ≠ 0 := fun a b hab ha hb =>
    (u8MaskLb_u8MaskUb_spec (qMask a b) (F.iOrbQ a b) (by have := hiQ_le2 a b; omega)
      (hq a b hab ha hb)).1
  let G33 : GeneralP3Frame G g 0 33 := F.toGeneralP3Frame hg3
  let wO : Fin 33 → ℤ := fun o =>
    if h : o.val < 6 then wT ⟨o.val, h⟩ else wI ⟨o.val - 6, by omega⟩
  have hwO_T : ∀ t : Fin 6, wO ⟨t.val, by omega⟩ = wT t := fun t => by
    have ht : t.val < 6 := t.isLt; simp [wO, ht]
  have hwO_I : ∀ a : Fin 27, wO ⟨6 + a.val, by omega⟩ = wI a := fun a => by
    have ha : ¬ (6 + a.val < 6) := by omega
    simp only [wO, dite_eq_right ha]; exact congrArg wI (Fin.ext (by dsimp only; omega))
  have hrep_T : ∀ t : Fin 6, G33.rep ⟨t.val, by omega⟩ = F.tRep t := fun t => by
    have ht : t.val < 6 := t.isLt; simp [G33, P3Case1Frame.toGeneralP3Frame, ht]
  have hrep_I : ∀ a : Fin 27, G33.rep ⟨6 + a.val, by omega⟩ = F.iRep a := fun a => by
    have ha : ¬ (6 + a.val < 6) := by omega
    simp only [G33, P3Case1Frame.toGeneralP3Frame, dite_eq_right ha]
    exact congrArg F.iRep (Fin.ext (by dsimp only; omega))
  have horbQ_TT_diag : ∀ t : Fin 6, G33.orbQ ⟨t.val, by omega⟩ ⟨t.val, by omega⟩ = 2 := fun t => by
    rw [G33.orbQ_diag_eq, hrep_T t, ite_eq_left (F.t_adj t)]
  have horbQ_II_diag : ∀ a : Fin 27, G33.orbQ ⟨6 + a.val, by omega⟩ ⟨6 + a.val, by omega⟩ = 0 :=
    fun a => by rw [G33.orbQ_diag_eq, hrep_I a, ite_eq_right (F.i_nadj a)]
  have horbQ_TT : ∀ t₁ t₂ : Fin 6, t₁ < t₂ →
      G33.orbQ ⟨t₁.val, by omega⟩ ⟨t₂.val, by omega⟩ = if hAdj t₁ t₂ then 1 else 0 := by
    intro t₁ t₂ hlt
    have hne : t₁ ≠ t₂ := ne_of_lt hlt
    have hle1 : G33.orbQ ⟨t₁.val, by omega⟩ ⟨t₂.val, by omega⟩ ≤ 1 := by
      simpa [GeneralP3Frame.orbQ, GeneralP3Frame.orbVert, hrep_T, P3Case1Frame.tVert] using
        F.tVert_adj_card_le_one hG hg3 t₁ (F.tRep t₂) (F.tVert_notMem_other hne)
    by_cases hA : hAdj t₁ t₂ = true
    · rw [ite_eq_left hA]
      obtain ⟨_, s, hs⟩ := (hh t₁ t₂ hlt).mp hA
      have hpos : 0 < G33.orbQ ⟨t₁.val, by omega⟩ ⟨t₂.val, by omega⟩ :=
        Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, by
          simpa [GeneralP3Frame.orbVert, hrep_T, P3Case1Frame.tVert] using hs⟩⟩
      omega
    · rw [ite_eq_right hA]
      have hnot : ¬ (F.h6Graph hg3).Adj t₁ t₂ := fun h => hA ((hh t₁ t₂ hlt).mpr h)
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun s _ hadj => hnot ?_)
      exact ⟨hne, s, by simpa [GeneralP3Frame.orbVert, hrep_T, P3Case1Frame.tVert] using hadj⟩
  have horbQ_TI : ∀ t : Fin 6, ∀ a : Fin 27,
      G33.orbQ ⟨t.val, by omega⟩ ⟨6 + a.val, by omega⟩ = if xAdjB t a then 1 else 0 := by
    intro t a
    have hnotMem : ∀ s : Fin 3, (g ^ s.val) (F.iRep a) ∉ F.tOrbit t := fun s hm => by
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hm
      exact F.tVert_ne_iVert t a r s hr
    have hle1 : G33.orbQ ⟨t.val, by omega⟩ ⟨6 + a.val, by omega⟩ ≤ 1 := by
      simpa [GeneralP3Frame.orbQ, GeneralP3Frame.orbVert, hrep_T, hrep_I, P3Case1Frame.tVert] using
        F.tVert_adj_card_le_one hG hg3 t (F.iRep a) hnotMem
    by_cases hX : xAdjB t a = true
    · rw [ite_eq_left hX]
      obtain ⟨s, hs⟩ := (hx t a).mp hX
      have hpos : 0 < G33.orbQ ⟨t.val, by omega⟩ ⟨6 + a.val, by omega⟩ :=
        Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, by
          simpa [GeneralP3Frame.orbVert, hrep_T, hrep_I, P3Case1Frame.tVert,
            P3Case1Frame.iVert] using hs⟩⟩
      omega
    · rw [ite_eq_right hX]
      have hnot : ¬ F.xAdj t a := fun h => hX ((hx t a).mpr h)
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun s _ hadj => hnot ?_)
      exact ⟨s, by simpa [GeneralP3Frame.orbVert, hrep_T, hrep_I, P3Case1Frame.tVert,
        P3Case1Frame.iVert] using hadj⟩
  have horbQ_II : ∀ a b : Fin 27,
      G33.orbQ ⟨6 + a.val, by omega⟩ ⟨6 + b.val, by omega⟩ = F.iOrbQ a b := fun a b => by
    simp [GeneralP3Frame.orbQ, GeneralP3Frame.orbVert, P3Case1Frame.iOrbQ, P3Case1Frame.iVert,
      hrep_I]
  -- Apply general SRG M_- PSD to G33.liftV0 Fin.elim0 wO
  have hspec := srg_mminus_mplus_sos_psd_int hG.toIsStronglyRegular (by rw [G33.card_eq]; decide)
    (r := 3) (s := -4) (by norm_num) (by norm_num) (by norm_num) (G33.liftV0 Fin.elim0 wO)
  have hpsd99 : 0 ≤ (99 : ℤ) *
      (3 * (∑ v : V, G33.liftV0 Fin.elim0 wO v * G33.liftV0 Fin.elim0 wO v) -
        ∑ v : V, ∑ u ∈ G.neighborFinset v, G33.liftV0 Fin.elim0 wO v * G33.liftV0 Fin.elim0 wO u) +
      11 * (∑ v : V, G33.liftV0 Fin.elim0 wO v) * (∑ v : V, G33.liftV0 Fin.elim0 wO v) := by
    have hcard : Fintype.card V = 99 := by simpa using G33.card_eq
    simpa [hcard] using hspec.2.1
  have hS : ∑ v : V, G33.liftV0 Fin.elim0 wO v =
      3 * ((∑ t : Fin 6, wT t) + (∑ a : Fin 27, wI a)) := by
    rw [G33.liftV0_sum, Finset.univ_eq_empty, Finset.sum_empty, zero_add, sum_fin33_split]
    simp_rw [hwO_T, hwO_I]
  have hQ : ∑ v : V, G33.liftV0 Fin.elim0 wO v * G33.liftV0 Fin.elim0 wO v =
      3 * ((∑ t : Fin 6, wT t * wT t) + (∑ a : Fin 27, wI a * wI a)) := by
    rw [G33.liftV0_sq_sum, Finset.univ_eq_empty, Finset.sum_empty, zero_add, sum_fin33_split]
    simp_rw [hwO_T, hwO_I]
  have hA : ∑ v : V, ∑ u ∈ G.neighborFinset v,
        G33.liftV0 Fin.elim0 wO v * G33.liftV0 Fin.elim0 wO u =
      6 * ((∑ t : Fin 6, wT t * wT t) +
        (∑ t₁ : Fin 6, ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin 6 => t₁ < t₂),
          if hAdj t₁ t₂ then wT t₁ * wT t₂ else 0) +
        (∑ t : Fin 6, ∑ a : Fin 27, if xAdjB t a then wT t * wI a else 0) +
        (∑ a : Fin 27, ∑ b ∈ Finset.univ.filter (fun b : Fin 27 => a < b),
          (wI a * wI b) * (F.iOrbQ a b : ℤ))) := by
    rw [G33.liftV0_adj_quad]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [sum_fin33_split (fun o => (G33.orbQ o o : ℤ) * (wO o * wO o))]
    simp_rw [horbQ_TT_diag, horbQ_II_diag, hwO_T, hwO_I, Nat.cast_ofNat, Nat.cast_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [sum_fin33_lt_split (fun i j => 6 * (wO i * wO j) * (G33.orbQ i j : ℤ))]
    have hd : 3 * (∑ t : Fin 6, (2 : ℤ) * (wT t * wT t)) = 6 * (∑ t : Fin 6, wT t * wT t) := by
      rw [← Finset.mul_sum]; ring
    have hTT :
        (∑ t₁ : Fin 6, ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin 6 => t₁ < t₂),
          6 * (wO ⟨t₁.val, by omega⟩ * wO ⟨t₂.val, by omega⟩) *
            (G33.orbQ ⟨t₁.val, by omega⟩ ⟨t₂.val, by omega⟩ : ℤ)) =
        6 * (∑ t₁ : Fin 6, ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin 6 => t₁ < t₂),
          if hAdj t₁ t₂ then wT t₁ * wT t₂ else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
      have hlt : t₁ < t₂ := (Finset.mem_filter.mp ht₂).2
      rw [hwO_T, hwO_T, horbQ_TT t₁ t₂ hlt]
      by_cases h : hAdj t₁ t₂ = true <;> simp [h]
    have hTI :
        (∑ t : Fin 6, ∑ a : Fin 27,
          6 * (wO ⟨t.val, by omega⟩ * wO ⟨6 + a.val, by omega⟩) *
            (G33.orbQ ⟨t.val, by omega⟩ ⟨6 + a.val, by omega⟩ : ℤ)) =
        6 * (∑ t : Fin 6, ∑ a : Fin 27, if xAdjB t a then wT t * wI a else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hwO_T, hwO_I, horbQ_TI t a]
      by_cases h : xAdjB t a = true <;> simp [h]
    have hII :
        (∑ a : Fin 27, ∑ b ∈ Finset.univ.filter (fun b : Fin 27 => a < b),
          6 * (wO ⟨6 + a.val, by omega⟩ * wO ⟨6 + b.val, by omega⟩) *
            (G33.orbQ ⟨6 + a.val, by omega⟩ ⟨6 + b.val, by omega⟩ : ℤ)) =
        6 * (∑ a : Fin 27, ∑ b ∈ Finset.univ.filter (fun b : Fin 27 => a < b),
          (wI a * wI b) * (F.iOrbQ a b : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hwO_I, hwO_I, horbQ_II a b]; ring
    rw [hd, hTT, hTI, hII]; ring
  rw [hS, hQ, hA] at hpsd99
  have hq_le :
      (∑ a : Fin 27, ∑ b ∈ Finset.univ.filter (fun b : Fin 27 => a < b),
        (wI a * wI b) *
          (if 0 < wI a * wI b then (u8MaskLb (qMask a b) : ℤ) else (u8MaskUb (qMask a b) : ℤ))) ≤
      (∑ a : Fin 27, ∑ b ∈ Finset.univ.filter (fun b : Fin 27 => a < b),
        (wI a * wI b) * (F.iOrbQ a b : ℤ)) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb => ?_
    have hab : a < b := (Finset.mem_filter.mp hb).2
    by_cases hzero : wI a = 0 ∨ wI b = 0
    · rcases hzero with ha | hb' <;> simp [*]
    · push Not at hzero
      have hsp := u8MaskLb_u8MaskUb_spec (qMask a b) (F.iOrbQ a b)
        (by have := hiQ_le2 a b; omega) (hq a b hab hzero.1 hzero.2)
      have hlb : (u8MaskLb (qMask a b) : ℤ) ≤ (F.iOrbQ a b : ℤ) := Int.ofNat_le.mpr hsp.2.1
      have hub : (F.iOrbQ a b : ℤ) ≤ (u8MaskUb (qMask a b) : ℤ) := Int.ofNat_le.mpr hsp.2.2.1
      by_cases hp : 0 < wI a * wI b
      · simp only [hp, ↓reduceIte]; nlinarith
      · simp only [hp, ↓reduceIte]; nlinarith
  have hval_nonneg : 0 ≤ p3Case1CheckSpecV0Val hAdj xAdjB qMask wT wI := by
    dsimp only [p3Case1CheckSpecV0Val]
    linarith
  exact ⟨hiQ_le2, hqne, hval_nonneg, fun hlt => by linarith⟩

end Case1RecSpecV0

/-! ### Section 4: Pure-`ℤ` `V_ω` Hermitian PSD Forms (`M_-^{(ω)}` & `M_+^{(ω)}`) -/

section VOmegaPSD

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {g : G ≃g G}

/-- Eisenstein norm `N(x - y ω) = x² + x y + y²` in pure `ℤ`. -/
def eisensteinNorm (x y : ℤ) : ℤ :=
  x * x + x * y + y * y

/-- Shift-`t` realified Eisenstein bilinear form `B_t((x_i, y_i), (x_j, y_j)) = 2 Re(z_i^* ω^t z_j)`
where `z = x - y ω` (`t = 0, 1, 2`). -/
def vOmegaShiftForm (t : Fin 3) (xi yi xj yj : ℤ) : ℤ :=
  match t with
  | ⟨0, _⟩ => 2 * xi * xj + xi * yj + yi * xj + 2 * yi * yj
  | ⟨1, _⟩ => -xi * xj + xi * yj - 2 * yi * xj - yi * yj
  | ⟨2, _⟩ => -xi * xj - 2 * xi * yj + yi * xj - yi * yj

/-- `Q = 3` vanishing identity: `B_0 + B_1 + B_2 = 0` identically. -/
lemma vOmegaShiftForm_sum_eq_zero (xi yi xj yj : ℤ) :
    ∑ t : Fin 3, vOmegaShiftForm t xi yi xj yj = 0 := by
  rw [Fin.sum_univ_three]
  dsimp only [vOmegaShiftForm]; ring

/-- Hermitian symmetry: `B_t((x_i, y_i), (x_j, y_j)) = B_{-t}((x_j, y_j), (x_i, y_i))`. -/
lemma vOmegaShiftForm_hermitian (t : Fin 3) (xi yi xj yj : ℤ) :
    vOmegaShiftForm (-t) xj yj xi yi = vOmegaShiftForm t xi yi xj yj := by
  have hneg : ∀ s : Fin 3, -s = match s with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1 := by decide
  rw [hneg t]
  fin_cases t <;> dsimp only [vOmegaShiftForm] <;> ring

/-- Realification lift `liftVOmega F x y : V → ℤ` of an Eisenstein vector `(x, y) : Fin m → ℤ × ℤ`
on a `GeneralP3Frame G g a0 m`: `0` on fixed vertices and `(x i, y i, -(x i + y i))` on orbit `i`. -/
noncomputable def GeneralP3Frame.liftVOmega {a0 m : ℕ} (F : GeneralP3Frame G g a0 m)
    (x y : Fin m → ℤ) (v : V) : ℤ :=
  match F.coordEquiv.symm v with
  | Sum.inl _ => 0
  | Sum.inr (i, ⟨0, _⟩) => x i
  | Sum.inr (i, ⟨1, _⟩) => y i
  | Sum.inr (i, ⟨2, _⟩) => -(x i + y i)

/-- Pure-`ℤ` `V_ω` adjacency quadratic form `2 Re(z^* A_ω z)` on a `GeneralP3Frame`. -/
def GeneralP3Frame.vOmegaAdjQuad {a0 m : ℕ} (F : GeneralP3Frame G g a0 m)
    (x y : Fin m → ℤ) : ℤ :=
  ∑ i : Fin m, ∑ j : Fin m, ∑ t : Fin 3,
    if G.Adj (F.rep i) (F.orbVert j t) then vOmegaShiftForm t (x i) (y i) (x j) (y j) else 0

omit [DecidableRel G.Adj] in
private lemma GeneralP3Frame.liftVOmega_fix {a0 m : ℕ} (F : GeneralP3Frame G g a0 m)
    (x y : Fin m → ℤ) (f : Fin a0) :
    F.liftVOmega x y (F.fix f) = 0 := by
  dsimp only [GeneralP3Frame.liftVOmega]
  have h : F.coordEquiv.symm (F.fix f) = Sum.inl f := F.coordEquiv.symm_apply_eq.mpr rfl
  rw [h]

omit [DecidableRel G.Adj] in
private lemma GeneralP3Frame.liftVOmega_orbVert {a0 m : ℕ} (F : GeneralP3Frame G g a0 m)
    (x y : Fin m → ℤ) (i : Fin m) (s : Fin 3) :
    F.liftVOmega x y (F.orbVert i s) =
      match s with
      | ⟨0, _⟩ => x i
      | ⟨1, _⟩ => y i
      | ⟨2, _⟩ => -(x i + y i) := by
  dsimp only [GeneralP3Frame.liftVOmega]
  have h : F.coordEquiv.symm (F.orbVert i s) = Sum.inr (i, s) := F.coordEquiv.symm_apply_eq.mpr rfl
  rw [h]; fin_cases s <;> rfl

omit [DecidableRel G.Adj] in
private lemma GeneralP3Frame.liftVOmega_sum {a0 m : ℕ} (F : GeneralP3Frame G g a0 m)
    (x y : Fin m → ℤ) :
    ∑ v : V, F.liftVOmega x y v = 0 := by
  rw [F.sum_over_coords]
  simp_rw [F.liftVOmega_fix, Finset.sum_const_zero, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Fin.sum_univ_three]
  simp only [F.liftVOmega_orbVert]; ring

omit [DecidableRel G.Adj] in
private lemma GeneralP3Frame.liftVOmega_sq_sum {a0 m : ℕ} (F : GeneralP3Frame G g a0 m)
    (x y : Fin m → ℤ) :
    ∑ v : V, F.liftVOmega x y v * F.liftVOmega x y v =
      2 * ∑ i : Fin m, eisensteinNorm (x i) (y i) := by
  rw [F.sum_over_coords]
  simp_rw [F.liftVOmega_fix, mul_zero, Finset.sum_const_zero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three]
  simp only [F.liftVOmega_orbVert, eisensteinNorm]; ring

private lemma GeneralP3Frame.liftVOmega_adj_quad {a0 m : ℕ} (F : GeneralP3Frame G g a0 m)
    (x y : Fin m → ℤ) :
    ∑ v : V, ∑ u ∈ G.neighborFinset v, F.liftVOmega x y v * F.liftVOmega x y u =
      F.vOmegaAdjQuad x y := by
  have hfull : ∑ v : V, ∑ u ∈ G.neighborFinset v, F.liftVOmega x y v * F.liftVOmega x y u =
      ∑ v : V, ∑ u : V, if G.Adj v u then F.liftVOmega x y v * F.liftVOmega x y u else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter]; congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  rw [hfull, F.sum_over_coords]
  simp_rw [F.sum_over_coords]
  simp only [F.liftVOmega_fix, zero_mul, mul_zero, ite_self, Finset.sum_const_zero, zero_add,
    add_zero]
  dsimp only [GeneralP3Frame.vOmegaAdjQuad]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- Re-index s = r + t via Equiv.subRight r (s ↦ s - r) for each r : Fin 3
  have hreidx :
      (∑ r : Fin 3, ∑ s : Fin 3,
        if G.Adj (F.orbVert i r) (F.orbVert j s) then
          F.liftVOmega x y (F.orbVert i r) * F.liftVOmega x y (F.orbVert j s) else 0) =
      ∑ r : Fin 3, ∑ t : Fin 3,
        if G.Adj (F.rep i) (F.orbVert j t) then
          F.liftVOmega x y (F.orbVert i r) * F.liftVOmega x y (F.orbVert j (r + t)) else 0 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Fintype.sum_equiv (Equiv.subRight r) _ _ fun s => ?_
    have hsh := g_pow_shift_adj_fin3 F.hg3 r s (-r) (F.rep i) (F.rep j)
    have hr0 : r + -r = 0 := add_neg_cancel r
    have hsr : s + -r = s - r := (sub_eq_add_neg s r).symm
    rw [hr0, hsr, Fin.val_zero, pow_zero, RelIso.coe_one, id_eq] at hsh
    have hrt : r + (s - r) = s := add_sub_cancel r s
    change (if G.Adj ((g ^ r.val) (F.rep i)) ((g ^ s.val) (F.rep j)) then
        F.liftVOmega x y (F.orbVert i r) * F.liftVOmega x y (F.orbVert j s) else 0) =
      if G.Adj (F.rep i) ((g ^ (s - r).val) (F.rep j)) then
        F.liftVOmega x y (F.orbVert i r) * F.liftVOmega x y (F.orbVert j (r + (s - r))) else 0
    simp only [hsh, hrt]
  rw [hreidx, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hadj : G.Adj (F.rep i) (F.orbVert j t)
  · simp only [hadj, ↓reduceIte]
    rw [Fin.sum_univ_three]
    simp only [F.liftVOmega_orbVert]
    match t with
    | ⟨0, _⟩ =>
      change x i * x j + y i * y j + (-(x i + y i)) * (-(x j + y j)) = _
      dsimp only [vOmegaShiftForm]; ring
    | ⟨1, _⟩ =>
      change x i * y j + y i * (-(x j + y j)) + (-(x i + y i)) * x j = _
      dsimp only [vOmegaShiftForm]; ring
    | ⟨2, _⟩ =>
      change x i * (-(x j + y j)) + y i * x j + (-(x i + y i)) * y j = _
      dsimp only [vOmegaShiftForm]; ring
  · simp [hadj]

/-- Pairwise symmetry of the orbit-to-orbit `V_ω` adjacency block (`i, j` vs `j, i`). -/
private lemma GeneralP3Frame.vOmega_block_symm {a0 m : ℕ} (F : GeneralP3Frame G g a0 m)
    (x y : Fin m → ℤ) (i j : Fin m) :
    (∑ t : Fin 3,
      if G.Adj (F.rep j) (F.orbVert i t) then vOmegaShiftForm t (x j) (y j) (x i) (y i) else 0) =
    (∑ s : Fin 3,
      if G.Adj (F.rep i) (F.orbVert j s) then vOmegaShiftForm s (x i) (y i) (x j) (y j) else 0) := by
  refine Fintype.sum_equiv (Equiv.neg (Fin 3)) _ _ fun t => ?_
  have hsh := g_pow_shift_adj_fin3 F.hg3 0 t (-t) (F.rep j) (F.rep i)
  simp only [zero_add, add_neg_cancel, Fin.val_zero, pow_zero, RelIso.coe_one, id_eq] at hsh
  have hadj : G.Adj (F.rep j) (F.orbVert i t) ↔ G.Adj (F.rep i) (F.orbVert j (-t)) := by
    rw [GeneralP3Frame.orbVert, GeneralP3Frame.orbVert, hsh, G.adj_comm]
  have hform : vOmegaShiftForm t (x j) (y j) (x i) (y i) =
      vOmegaShiftForm (-t) (x i) (y i) (x j) (y j) := by
    have := vOmegaShiftForm_hermitian (-t) (x i) (y i) (x j) (y j)
    simpa [neg_neg] using this
  change (if G.Adj (F.rep j) (F.orbVert i t) then vOmegaShiftForm t (x j) (y j) (x i) (y i) else 0) =
    if G.Adj (F.rep i) (F.orbVert j (-t)) then vOmegaShiftForm (-t) (x i) (y i) (x j) (y j) else 0
  simp only [hadj, hform]

/-- **Universal Pure-`ℤ` `V_ω` Hermitian PSD & Global Kernel-Lift Theorem (`M_-^{(ω)}` & `M_+^{(ω)}`):**
For **ANY** nonempty strongly regular graph `IsStronglyRegular G k lam mu` with a
`GeneralP3Frame G g a0 m` (`0 < a0 + 3 * m`), ANY integer eigenvalues `r > s`
(`r + s = lam - mu`, `r * s = mu - k`), and ANY Eisenstein vector `(x, y) : Fin m → ℤ × ℤ`:
1. `∑ v, liftVOmega F x y v = 0` (automatically orthogonal to `1`);
2. `M_-^{(ω)} ⪰ 0`: `0 ≤ 2 * r * ∑ i, N(z_i) - vOmegaAdjQuad F x y`, with equality iff
   `∀ v, r * liftVOmega F x y v = ∑ u ∈ N(v), liftVOmega F x y u`;
3. `M_+^{(ω)} ⪰ 0`: `0 ≤ 2 * (-s) * ∑ i, N(z_i) + vOmegaAdjQuad F x y`, with equality iff
   `∀ v, (-s) * liftVOmega F x y v + ∑ u ∈ N(v), liftVOmega F x y u = 0`;
4. Any `Q = 3` pair (`∀ t : Fin 3, G.Adj (F.rep i) (F.orbVert j t)`) contributes `0` identically
   to `vOmegaAdjQuad F x y`, and any triangle diagonal orbit (`G.Adj (F.rep i) (g (F.rep i))`)
   contributes `-2 * eisensteinNorm (x i) (y i)` (eigenvalue `-1`). -/
theorem srg_p3_vomega_psd_int {k lam mu a0 m : ℕ}
    (hG : IsStronglyRegular G k lam mu) (F : GeneralP3Frame G g a0 m) (hne : 0 < a0 + 3 * m)
    {r s : ℤ} (hsum : r + s = (lam : ℤ) - (mu : ℤ)) (hprod : r * s = (mu : ℤ) - (k : ℤ))
    (hsr : s < r) (x y : Fin m → ℤ) :
    let normSum : ℤ := ∑ i : Fin m, eisensteinNorm (x i) (y i)
    let f : V → ℤ := F.liftVOmega x y
    (∑ v : V, f v = 0) ∧
    0 ≤ 2 * r * normSum - F.vOmegaAdjQuad x y ∧
    (2 * r * normSum - F.vOmegaAdjQuad x y = 0 ↔
      ∀ v : V, r * f v = ∑ u ∈ G.neighborFinset v, f u) ∧
    0 ≤ 2 * (-s) * normSum + F.vOmegaAdjQuad x y ∧
    (2 * (-s) * normSum + F.vOmegaAdjQuad x y = 0 ↔
      ∀ v : V, (-s) * f v + ∑ u ∈ G.neighborFinset v, f u = 0) ∧
    (∀ i j : Fin m, (∀ t : Fin 3, G.Adj (F.rep i) (F.orbVert j t)) →
      (∑ t : Fin 3, if G.Adj (F.rep i) (F.orbVert j t) then
        vOmegaShiftForm t (x i) (y i) (x j) (y j) else 0) = 0) ∧
    (∀ i : Fin m,
      (∑ t : Fin 3, if G.Adj (F.rep i) (F.orbVert i t) then
        vOmegaShiftForm t (x i) (y i) (x i) (y i) else 0) =
      if G.Adj (F.rep i) (g (F.rep i)) then -2 * eisensteinNorm (x i) (y i) else 0) := by
  intro normSum f
  have hcard : Fintype.card V = a0 + 3 * m := F.card_eq
  have hneV : 0 < Fintype.card V := hcard ▸ hne
  have hn_pos : (0 : ℤ) < (Fintype.card V : ℤ) := Int.natCast_pos.mpr hneV
  have hf_sum : ∑ v : V, f v = 0 := F.liftVOmega_sum x y
  have hf_sq : ∑ v : V, f v * f v = 2 * normSum := F.liftVOmega_sq_sum x y
  have hf_adj : ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u = F.vOmegaAdjQuad x y :=
    F.liftVOmega_adj_quad x y
  have hspec := srg_mminus_mplus_sos_psd_int hG hneV hsum hprod hsr f
  have hM_nn : 0 ≤ 2 * r * normSum - F.vOmegaAdjQuad x y := by
    have h0 := hspec.2.1
    rw [hf_sum, hf_sq, hf_adj] at h0
    nlinarith
  have hM_iff : 2 * r * normSum - F.vOmegaAdjQuad x y = 0 ↔
      ∀ v : V, r * f v = ∑ u ∈ G.neighborFinset v, f u := by
    have h0 := hspec.2.2.1
    rw [hf_sum, hf_sq, hf_adj] at h0
    constructor
    · intro heq v
      have hmul : (Fintype.card V : ℤ) * (r * (2 * normSum) - F.vOmegaAdjQuad x y) +
          ((k : ℤ) - r) * 0 * 0 = 0 := by
        have hz : r * (2 * normSum) - F.vOmegaAdjQuad x y = 0 := by linarith
        rw [hz]; ring
      have hv := h0.mp hmul v
      have hv' : (Fintype.card V : ℤ) * (r * f v - ∑ u ∈ G.neighborFinset v, f u) = 0 := by
        linarith
      have hsub := (mul_eq_zero.mp hv').resolve_left (ne_of_gt hn_pos)
      linarith
    · intro hall
      have hmul : (Fintype.card V : ℤ) * (r * (2 * normSum) - F.vOmegaAdjQuad x y) +
          ((k : ℤ) - r) * 0 * 0 = 0 :=
        h0.mpr fun v => by rw [hall v]; ring
      have hprod0 : (Fintype.card V : ℤ) * (2 * r * normSum - F.vOmegaAdjQuad x y) = 0 := by
        linarith
      exact (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt hn_pos)
  have hP_nn : 0 ≤ 2 * (-s) * normSum + F.vOmegaAdjQuad x y := by
    have h0 := hspec.2.2.2.2.1
    rw [hf_sum, hf_sq, hf_adj] at h0
    nlinarith
  have hP_iff : 2 * (-s) * normSum + F.vOmegaAdjQuad x y = 0 ↔
      ∀ v : V, (-s) * f v + ∑ u ∈ G.neighborFinset v, f u = 0 := by
    have h0 := hspec.2.2.2.2.2
    rw [hf_sum, hf_sq, hf_adj] at h0
    constructor
    · intro heq v
      have hmul : (Fintype.card V : ℤ) * ((-s) * (2 * normSum) + F.vOmegaAdjQuad x y) -
          ((k : ℤ) - s) * 0 * 0 = 0 := by
        have hz : (-s) * (2 * normSum) + F.vOmegaAdjQuad x y = 0 := by linarith
        rw [hz]; ring
      have hv := h0.mp hmul v
      have hv' : (Fintype.card V : ℤ) * ((-s) * f v + ∑ u ∈ G.neighborFinset v, f u) = 0 := by
        linarith
      exact (mul_eq_zero.mp hv').resolve_left (ne_of_gt hn_pos)
    · intro hall
      have hmul : (Fintype.card V : ℤ) * ((-s) * (2 * normSum) + F.vOmegaAdjQuad x y) -
          ((k : ℤ) - s) * 0 * 0 = 0 :=
        h0.mpr fun v => by rw [hall v]; ring
      have hprod0 : (Fintype.card V : ℤ) * (2 * (-s) * normSum + F.vOmegaAdjQuad x y) = 0 := by
        linarith
      exact (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt hn_pos)
  have hq3 : ∀ i j : Fin m, (∀ t : Fin 3, G.Adj (F.rep i) (F.orbVert j t)) →
      (∑ t : Fin 3, if G.Adj (F.rep i) (F.orbVert j t) then
        vOmegaShiftForm t (x i) (y i) (x j) (y j) else 0) = 0 := by
    intro i j hall
    simp only [hall, ↓reduceIte]
    exact vOmegaShiftForm_sum_eq_zero (x i) (y i) (x j) (y j)
  have hdiag : ∀ i : Fin m,
      (∑ t : Fin 3, if G.Adj (F.rep i) (F.orbVert i t) then
        vOmegaShiftForm t (x i) (y i) (x i) (y i) else 0) =
      if G.Adj (F.rep i) (g (F.rep i)) then -2 * eisensteinNorm (x i) (y i) else 0 := by
    intro i
    have h0 : ¬ G.Adj (F.rep i) (F.orbVert i 0) := by
      simp [GeneralP3Frame.orbVert]
    have h1 : G.Adj (F.rep i) (F.orbVert i 1) ↔ G.Adj (F.rep i) (g (F.rep i)) := by
      simp [GeneralP3Frame.orbVert]
    have h2 : G.Adj (F.rep i) (F.orbVert i 2) ↔ G.Adj (F.rep i) (g (F.rep i)) := by
      have hsh := g_pow_shift_adj_fin3 F.hg3 0 2 1 (F.rep i) (F.rep i)
      have h21 : (2 : Fin 3) + 1 = 0 := by decide
      simp only [zero_add, h21, Fin.val_zero, Fin.val_one, pow_zero, pow_one, RelIso.coe_one,
        id_eq] at hsh
      rw [GeneralP3Frame.orbVert, hsh, G.adj_comm]
    rw [Fin.sum_univ_three]
    by_cases hadj : G.Adj (F.rep i) (g (F.rep i))
    · simp only [h0, h1, h2, hadj, ↓reduceIte, vOmegaShiftForm, eisensteinNorm]; ring
    · simp only [h0, h1, h2, hadj, ↓reduceIte]; ring
  exact ⟨hf_sum, hM_nn, hM_iff, hP_nn, hP_iff, hq3, hdiag⟩

/-- **Conway-99 `p = 3` Case-1 Pure-`ℤ` `V_ω` Hermitian PSD Theorem (`T ⊕ I` and `I`-Only):**
Specializes `srg_p3_vomega_psd_int` to ANY `P3Case1Frame G g` (`hg3 : g ^ 3 = 1`) of ANY
Conway-99 graph `hG : IsConway99 G` (`r = 3, s = -4`), yielding:
1. Full `33`-orbit `M_-^{(ω)} ⪰ 0` (`0 ≤ 4 tNorm + 3 iNorm - (ttQuad + tiQuad + iiQuad)`) and
   `M_+^{(ω)} ⪰ 0` (`0 ≤ 3 tNorm + 4 iNorm + (ttQuad + tiQuad + iiQuad)`);
2. `27`-orbit `I`-only `M_-^{(ω)}|_I ⪰ 0` (`0 ≤ 3 iNorm - iiQuad`, i.e., `3 I_{27} - A_ω|_I ⪰ 0`,
   the `H#122 X#0` cone) and `M_+^{(ω)}|_I ⪰ 0` (`0 ≤ 4 iNorm + iiQuad`). -/
theorem conway99_case1_vomega_psd_int (hG : IsConway99 G) (F : P3Case1Frame G g)
    (hg3 : g ^ 3 = 1) (xT yT : Fin 6 → ℤ) (xI yI : Fin 27 → ℤ) :
    let tNorm : ℤ := ∑ t : Fin 6, eisensteinNorm (xT t) (yT t)
    let iNorm : ℤ := ∑ a : Fin 27, eisensteinNorm (xI a) (yI a)
    let ttQuad : ℤ :=
      ∑ t₁ : Fin 6, ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin 6 => t₁ < t₂),
        ∑ s : Fin 3, if G.Adj (F.tVert t₁ 0) (F.tVert t₂ s) then
          vOmegaShiftForm s (xT t₁) (yT t₁) (xT t₂) (yT t₂) else 0
    let tiQuad : ℤ :=
      ∑ t : Fin 6, ∑ a : Fin 27,
        ∑ s : Fin 3, if G.Adj (F.tVert t 0) (F.iVert a s) then
          vOmegaShiftForm s (xT t) (yT t) (xI a) (yI a) else 0
    let iiQuad : ℤ :=
      ∑ a : Fin 27, ∑ b ∈ Finset.univ.filter (fun b : Fin 27 => a < b),
        ∑ s : Fin 3, if G.Adj (F.iVert a 0) (F.iVert b s) then
          vOmegaShiftForm s (xI a) (yI a) (xI b) (yI b) else 0
    0 ≤ 4 * tNorm + 3 * iNorm - (ttQuad + tiQuad + iiQuad) ∧
    0 ≤ 3 * tNorm + 4 * iNorm + (ttQuad + tiQuad + iiQuad) ∧
    0 ≤ 3 * iNorm - iiQuad ∧
    0 ≤ 4 * iNorm + iiQuad := by
  intro tNorm iNorm ttQuad tiQuad iiQuad
  let G33 : GeneralP3Frame G g 0 33 := F.toGeneralP3Frame hg3
  have hrep_T : ∀ t : Fin 6, G33.rep ⟨t.val, by omega⟩ = F.tRep t := fun t => by
    have ht : t.val < 6 := t.isLt; simp [G33, P3Case1Frame.toGeneralP3Frame, ht]
  have hrep_I : ∀ a : Fin 27, G33.rep ⟨6 + a.val, by omega⟩ = F.iRep a := fun a => by
    have ha : ¬ (6 + a.val < 6) := by omega
    simp only [G33, P3Case1Frame.toGeneralP3Frame, dite_eq_right ha]
    exact congrArg F.iRep (Fin.ext (by dsimp only; omega))
  have hfull : ∀ (uT vT : Fin 6 → ℤ) (uI vI : Fin 27 → ℤ),
      let uTN : ℤ := ∑ t : Fin 6, eisensteinNorm (uT t) (vT t)
      let uIN : ℤ := ∑ a : Fin 27, eisensteinNorm (uI a) (vI a)
      let uTT : ℤ :=
        ∑ t₁ : Fin 6, ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin 6 => t₁ < t₂),
          ∑ s : Fin 3, if G.Adj (F.tVert t₁ 0) (F.tVert t₂ s) then
            vOmegaShiftForm s (uT t₁) (vT t₁) (uT t₂) (vT t₂) else 0
      let uTI : ℤ :=
        ∑ t : Fin 6, ∑ a : Fin 27,
          ∑ s : Fin 3, if G.Adj (F.tVert t 0) (F.iVert a s) then
            vOmegaShiftForm s (uT t) (vT t) (uI a) (vI a) else 0
      let uII : ℤ :=
        ∑ a : Fin 27, ∑ b ∈ Finset.univ.filter (fun b : Fin 27 => a < b),
          ∑ s : Fin 3, if G.Adj (F.iVert a 0) (F.iVert b s) then
            vOmegaShiftForm s (uI a) (vI a) (uI b) (vI b) else 0
      0 ≤ 4 * uTN + 3 * uIN - (uTT + uTI + uII) ∧
      0 ≤ 3 * uTN + 4 * uIN + (uTT + uTI + uII) := by
    intro uT vT uI vI uTN uIN uTT uTI uII
    let x : Fin 33 → ℤ := fun o => if h : o.val < 6 then uT ⟨o.val, h⟩ else uI ⟨o.val - 6, by omega⟩
    let y : Fin 33 → ℤ := fun o => if h : o.val < 6 then vT ⟨o.val, h⟩ else vI ⟨o.val - 6, by omega⟩
    have hxT : ∀ t : Fin 6, x ⟨t.val, by omega⟩ = uT t := fun t => by
      have ht : t.val < 6 := t.isLt; simp [x, ht]
    have hyT : ∀ t : Fin 6, y ⟨t.val, by omega⟩ = vT t := fun t => by
      have ht : t.val < 6 := t.isLt; simp [y, ht]
    have hxI : ∀ a : Fin 27, x ⟨6 + a.val, by omega⟩ = uI a := fun a => by
      have ha : ¬ (6 + a.val < 6) := by omega
      simp only [x, dite_eq_right ha]; exact congrArg uI (Fin.ext (by dsimp only; omega))
    have hyI : ∀ a : Fin 27, y ⟨6 + a.val, by omega⟩ = vI a := fun a => by
      have ha : ¬ (6 + a.val < 6) := by omega
      simp only [y, dite_eq_right ha]; exact congrArg vI (Fin.ext (by dsimp only; omega))
    have hgen := srg_p3_vomega_psd_int hG.toIsStronglyRegular G33 (by decide)
      (r := 3) (s := -4) (by norm_num) (by norm_num) (by norm_num) x y
    have hnorm : (∑ o : Fin 33, eisensteinNorm (x o) (y o)) = uTN + uIN := by
      rw [sum_fin33_split]
      simp_rw [hxT, hyT, hxI, hyI]
      rfl
    have hadj_eq : G33.vOmegaAdjQuad x y = -2 * uTN + 2 * (uTT + uTI + uII) := by
      dsimp only [GeneralP3Frame.vOmegaAdjQuad]
      let blk : Fin 33 → Fin 33 → ℤ := fun i j =>
        ∑ s : Fin 3, if G.Adj (G33.rep i) (G33.orbVert j s) then
          vOmegaShiftForm s (x i) (y i) (x j) (y j) else 0
      change ∑ i : Fin 33, ∑ j : Fin 33, blk i j = _
      have hsplit : (∑ i : Fin 33, ∑ j : Fin 33, blk i j) =
          (∑ i : Fin 33, blk i i) +
          (∑ i : Fin 33, ∑ j : Fin 33, if i = j then (0 : ℤ) else blk i j) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        have h0 : (∑ j : Fin 33, if i = j then (0 : ℤ) else blk i j) =
            ∑ j ∈ Finset.univ.erase i, if i = j then (0 : ℤ) else blk i j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp
        rw [h0]
        refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1.symm]
      rw [hsplit]
      have hdiag : (∑ i : Fin 33, blk i i) = -2 * uTN := by
        have hd_pt := hgen.2.2.2.2.2.2
        simp_rw [blk, hd_pt]
        rw [sum_fin33_split]
        have hT : (∑ t : Fin 6, if G.Adj (G33.rep ⟨t.val, by omega⟩) (g (G33.rep ⟨t.val, by omega⟩))
            then -2 * eisensteinNorm (x ⟨t.val, by omega⟩) (y ⟨t.val, by omega⟩) else 0) =
            -2 * uTN := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hrep_T t, hxT t, hyT t, ite_eq_left (F.t_adj t)]
        have hI : (∑ a : Fin 27,
            if G.Adj (G33.rep ⟨6 + a.val, by omega⟩) (g (G33.rep ⟨6 + a.val, by omega⟩))
            then -2 * eisensteinNorm (x ⟨6 + a.val, by omega⟩) (y ⟨6 + a.val, by omega⟩) else 0) =
            0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [hrep_I a, ite_eq_right (F.i_nadj a)]
        rw [hT, hI, add_zero]
      have hoff := sum_fin_symm_zero_diag
        (fun i j : Fin 33 => if i = j then (0 : ℤ) else blk i j)
        (fun i => by simp)
        (fun i j => by
          by_cases hij : i = j
          · subst hij; simp
          · have hji : j ≠ i := Ne.symm hij
            simp only [hij, hji, ↓reduceIte, blk, G33.vOmega_block_symm x y i j])
      rw [hdiag, hoff]
      have htri : (∑ i : Fin 33, ∑ j ∈ Finset.univ.filter (fun j : Fin 33 => i < j),
            if i = j then (0 : ℤ) else blk i j) = uTT + uTI + uII := by
        have hsimp : (∑ i : Fin 33, ∑ j ∈ Finset.univ.filter (fun j : Fin 33 => i < j),
            if i = j then (0 : ℤ) else blk i j) =
            ∑ i : Fin 33, ∑ j ∈ Finset.univ.filter (fun j : Fin 33 => i < j), blk i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
          simp [ne_of_lt (Finset.mem_filter.mp hj).2]
        rw [hsimp, sum_fin33_lt_split blk]
        have hTT :
            (∑ t₁ : Fin 6, ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin 6 => t₁ < t₂),
              blk ⟨t₁.val, by omega⟩ ⟨t₂.val, by omega⟩) = uTT := by
          refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ =>
            Finset.sum_congr rfl fun s _ => ?_
          simp [GeneralP3Frame.orbVert, P3Case1Frame.tVert, hrep_T, hxT, hyT]
        have hTI :
            (∑ t : Fin 6, ∑ a : Fin 27,
              blk ⟨t.val, by omega⟩ ⟨6 + a.val, by omega⟩) = uTI := by
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun s _ => ?_
          simp [GeneralP3Frame.orbVert, P3Case1Frame.tVert, P3Case1Frame.iVert, hrep_T, hrep_I,
            hxT, hyT, hxI, hyI]
        have hII :
            (∑ a : Fin 27, ∑ b ∈ Finset.univ.filter (fun b : Fin 27 => a < b),
              blk ⟨6 + a.val, by omega⟩ ⟨6 + b.val, by omega⟩) = uII := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun s _ => ?_
          simp [GeneralP3Frame.orbVert, P3Case1Frame.iVert, hrep_I, hxI, hyI]
        rw [hTT, hTI, hII]
      rw [htri]
    have hM := hgen.2.1
    have hP := hgen.2.2.2.1
    rw [hnorm, hadj_eq] at hM hP
    exact ⟨by linarith, by linarith⟩
  have h1 := hfull xT yT xI yI
  have h2 := hfull (fun _ => 0) (fun _ => 0) xI yI
  have hzeroT : (∑ _t : Fin 6, eisensteinNorm 0 0) = 0 := by simp [eisensteinNorm]
  have hzeroTT : (∑ t₁ : Fin 6, ∑ t₂ ∈ Finset.univ.filter (fun t₂ : Fin 6 => t₁ < t₂),
      ∑ s : Fin 3, if G.Adj (F.tVert t₁ 0) (F.tVert t₂ s) then
        vOmegaShiftForm s 0 0 0 0 else 0) = 0 := by
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun s _ => ?_
    fin_cases s <;> simp [vOmegaShiftForm]
  have hzeroTI : (∑ t : Fin 6, ∑ a : Fin 27,
      ∑ s : Fin 3, if G.Adj (F.tVert t 0) (F.iVert a s) then
        vOmegaShiftForm s 0 0 (xI a) (yI a) else 0) = 0 := by
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun s _ => ?_
    fin_cases s <;> simp [vOmegaShiftForm]
  rw [hzeroT, hzeroTT, hzeroTI] at h2
  exact ⟨h1.1, h1.2, by linarith [h2.1], by linarith [h2.2]⟩

end VOmegaPSD

end Graphs.Conway99
