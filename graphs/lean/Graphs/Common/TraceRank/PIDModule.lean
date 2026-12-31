import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.LinearCombination
import Graphs.Common.TraceRank.PermMatrix

/-!
# `p`-Torsion `ZMod p`-Modules and Permutation-Orbit Cohomology Helpers

Provides the canonical `ZMod p`-module structure on `p`-torsion groups (`zmodModuleOfTorsion`),
`pSubmodule`, the cyclotomic `(1 - X)^k` polynomial decomposition (`cyclotomic_one_sub_decomp`),
orbit cohomology (`exists_sub_permMatrix_of_norm_zero`, `sum_nonfix_invariant_eq_zero`), and
the quotient rank lemma `quot_pSubmodule_equiv_and_finrank`.
-/

namespace Graphs.Common

open scoped Matrix BigOperators

section PIDModule

/-- Any `p`-torsion `AddCommGroup` is canonically a `ZMod p`-module via `a • x = a.val • x`. -/
@[instance_reducible]
def zmodModuleOfTorsion (p : ℕ) [hp : Fact p.Prime] (Q : Type*) [AddCommGroup Q]
    (hQ : ∀ q : Q, p • q = 0) : Module (ZMod p) Q where
  smul a q := a.val • q
  one_smul q := by
    have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    change (1 : ZMod p).val • q = q
    rw [h1, one_nsmul]
  mul_smul a b q := by
    change (a * b).val • q = a.val • (b.val • q)
    rw [← mul_nsmul', ZMod.val_mul]
    have hdiv : a.val * b.val = p * (a.val * b.val / p) + a.val * b.val % p :=
      (Nat.div_add_mod _ _).symm
    conv_rhs => rw [hdiv, add_nsmul, mul_nsmul', hQ, zero_add]
  smul_zero a := by
    change a.val • (0 : Q) = 0
    exact nsmul_zero _
  smul_add a q1 q2 := by
    change a.val • (q1 + q2) = a.val • q1 + a.val • q2
    exact nsmul_add _ _ _
  add_smul a b q := by
    change (a + b).val • q = a.val • q + b.val • q
    rw [← add_nsmul, ZMod.val_add]
    have hdiv : a.val + b.val = p * ((a.val + b.val) / p) + (a.val + b.val) % p :=
      (Nat.div_add_mod _ _).symm
    conv_rhs => rw [hdiv, add_nsmul, mul_nsmul', hQ, zero_add]
  zero_smul q := by
    change (0 : ZMod p).val • q = 0
    simp

/-- Any `AddMonoidHom` between `p`-torsion `AddCommGroup`s is `ZMod p`-linear. -/
def addMonoidHomToZModLinear (p : ℕ) [hp : Fact p.Prime]
    {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [AddCommGroup Q₂]
    (hQ₁ : ∀ q : Q₁, p • q = 0) (hQ₂ : ∀ q : Q₂, p • q = 0)
    (f : Q₁ →+ Q₂) :
    letI := zmodModuleOfTorsion p Q₁ hQ₁
    letI := zmodModuleOfTorsion p Q₂ hQ₂
    Q₁ →ₗ[ZMod p] Q₂ :=
  letI := zmodModuleOfTorsion p Q₁ hQ₁
  letI := zmodModuleOfTorsion p Q₂ hQ₂
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun a q => map_nsmul f a.val q }

/-- Any `AddEquiv` between `p`-torsion `AddCommGroup`s is a `ZMod p`-linear equivalence. -/
def addEquivToZModLinearEquiv (p : ℕ) [hp : Fact p.Prime]
    {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [AddCommGroup Q₂]
    (hQ₁ : ∀ q : Q₁, p • q = 0) (hQ₂ : ∀ q : Q₂, p • q = 0)
    (e : Q₁ ≃+ Q₂) :
    letI := zmodModuleOfTorsion p Q₁ hQ₁
    letI := zmodModuleOfTorsion p Q₂ hQ₂
    Q₁ ≃ₗ[ZMod p] Q₂ :=
  letI := zmodModuleOfTorsion p Q₁ hQ₁
  letI := zmodModuleOfTorsion p Q₂ hQ₂
  { toEquiv := e.toEquiv
    map_add' := e.map_add
    map_smul' := fun a q => map_nsmul e.toAddMonoidHom a.val q }

/-- The submodule `p • L` as the range of multiplication by `p` on an `R`-module `L`. -/
def pSubmodule (R : Type*) [CommRing R] (L : Type*) [AddCommGroup L] [Module R L] (p : ℕ) :
    Submodule R L :=
  LinearMap.range ((p : R) • (LinearMap.id : L →ₗ[R] L))

lemma mem_pSubmodule_iff {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
    (p : ℕ) (x : L) : x ∈ pSubmodule R L p ↔ ∃ y : L, p • y = x := by
  simp only [pSubmodule, LinearMap.mem_range, LinearMap.smul_apply, LinearMap.id_apply,
    Nat.cast_smul_eq_nsmul]

/-- Polynomial identity in `ℤ[X]` for prime `p`:
`∑ k < p, (1 - X)^k = p * (1 + X * g) + (-1)^(p - 1) * X^(p - 1)`. -/
lemma cyclotomic_one_sub_decomp (p : ℕ) [hp : Fact p.Prime] :
    ∃ g : Polynomial ℤ,
      (∑ k ∈ Finset.range p, ((1 : Polynomial ℤ) - Polynomial.X) ^ k) =
        (p : Polynomial ℤ) * (1 + Polynomial.X * g) +
          (-1 : Polynomial ℤ) ^ (p - 1) * Polynomial.X ^ (p - 1) := by
  have hsum_binom :
      (∑ k ∈ Finset.range p, ((1 : Polynomial ℤ) - Polynomial.X) ^ k) =
        ∑ k ∈ Finset.range p,
          (-1 : Polynomial ℤ) ^ k * (Nat.choose p (k + 1) : Polynomial ℤ) * Polynomial.X ^ k := by
    have hX_ne : (Polynomial.X : Polynomial ℤ) ≠ 0 := Polynomial.X_ne_zero
    apply mul_left_cancel₀ hX_ne
    have hLHS :
        Polynomial.X * (∑ k ∈ Finset.range p, ((1 : Polynomial ℤ) - Polynomial.X) ^ k) =
          1 - ((1 : Polynomial ℤ) - Polynomial.X) ^ p := by
      have h1 : (Polynomial.X : Polynomial ℤ) = 1 - (1 - Polynomial.X) := by ring
      conv_lhs => arg 1; rw [h1]
      rw [sub_mul, one_mul, Finset.mul_sum]
      have hshift :
          (∑ k ∈ Finset.range p, ((1 : Polynomial ℤ) - Polynomial.X) * ((1 : Polynomial ℤ) - Polynomial.X) ^ k) =
            ∑ k ∈ Finset.range p, ((1 : Polynomial ℤ) - Polynomial.X) ^ (k + 1) := by
        refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
      rw [hshift]
      have hs1 := Finset.sum_range_succ' (fun k => ((1 : Polynomial ℤ) - Polynomial.X) ^ k) p
      have hs2 := Finset.sum_range_succ (fun k => ((1 : Polynomial ℤ) - Polynomial.X) ^ k) p
      rw [pow_zero] at hs1
      have h3 : (∑ k ∈ Finset.range p, ((1 : Polynomial ℤ) - Polynomial.X) ^ k) +
          ((1 : Polynomial ℤ) - Polynomial.X) ^ p =
          (∑ k ∈ Finset.range p, ((1 : Polynomial ℤ) - Polynomial.X) ^ (k + 1)) + 1 := by
        rw [← hs2, hs1]
      linear_combination h3
    have hRHS :
        Polynomial.X * (∑ k ∈ Finset.range p,
          (-1 : Polynomial ℤ) ^ k * (Nat.choose p (k + 1) : Polynomial ℤ) * Polynomial.X ^ k) =
          1 - ((1 : Polynomial ℤ) - Polynomial.X) ^ p := by
      have hpow : ((1 : Polynomial ℤ) - Polynomial.X) ^ p =
          1 + ∑ k ∈ Finset.range p, (-Polynomial.X : Polynomial ℤ) ^ (k + 1) *
            (Nat.choose p (k + 1) : Polynomial ℤ) := by
        have hcomm : (1 : Polynomial ℤ) - Polynomial.X = -Polynomial.X + 1 := by ring
        rw [hcomm, add_pow]
        have h0 := Finset.sum_range_succ'
          (fun k => (-Polynomial.X : Polynomial ℤ) ^ k * (1 : Polynomial ℤ) ^ (p - k) *
            (Nat.choose p k : Polynomial ℤ)) p
        simpa [one_pow, mul_one, pow_zero, Nat.choose_zero_right, add_comm] using h0
      rw [hpow, sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [neg_eq_neg_one_mul (Polynomial.X : Polynomial ℤ), mul_pow]
      ring
    rw [hLHS, hRHS]
  rw [hsum_binom]
  have hp_pos : 0 < p := hp.out.pos
  have hp_ge2 : 2 ≤ p := hp.out.two_le
  have hpeel :
      (∑ k ∈ Finset.range p,
        (-1 : Polynomial ℤ) ^ k * (Nat.choose p (k + 1) : Polynomial ℤ) * Polynomial.X ^ k) =
      (p : Polynomial ℤ) +
      (∑ k ∈ Finset.Ico 1 (p - 1),
        (-1 : Polynomial ℤ) ^ k * (Nat.choose p (k + 1) : Polynomial ℤ) * Polynomial.X ^ k) +
      (-1 : Polynomial ℤ) ^ (p - 1) * Polynomial.X ^ (p - 1) := by
    have hsplit1 : Finset.range p = insert (p - 1) (Finset.range (p - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp_pos, Finset.range_add_one]
    rw [hsplit1, Finset.sum_insert (by simp)]
    have hlast :
        (-1 : Polynomial ℤ) ^ (p - 1) * (Nat.choose p (p - 1 + 1) : Polynomial ℤ) *
            Polynomial.X ^ (p - 1) =
          (-1 : Polynomial ℤ) ^ (p - 1) * Polynomial.X ^ (p - 1) := by
      rw [Nat.sub_add_cancel hp_pos, Nat.choose_self]
      simp
    rw [hlast]
    have hsplit2 : Finset.range (p - 1) = insert 0 (Finset.Ico 1 (p - 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit2, Finset.sum_insert (by simp)]
    have hfirst :
        (-1 : Polynomial ℤ) ^ 0 * (Nat.choose p (0 + 1) : Polynomial ℤ) * Polynomial.X ^ 0 =
          (p : Polynomial ℤ) := by
      simp [Nat.choose_one_right]
    rw [hfirst]
    ring
  rw [hpeel]
  have hmid :
      ∃ g : Polynomial ℤ,
        (∑ k ∈ Finset.Ico 1 (p - 1),
          (-1 : Polynomial ℤ) ^ k * (Nat.choose p (k + 1) : Polynomial ℤ) * Polynomial.X ^ k) =
          (p : Polynomial ℤ) * (Polynomial.X * g) := by
    refine ⟨∑ k ∈ Finset.Ico 1 (p - 1),
        (-1 : Polynomial ℤ) ^ k * ((Nat.choose p (k + 1) / p : ℕ) : Polynomial ℤ) *
          Polynomial.X ^ (k - 1), ?_⟩
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hdvd : p ∣ Nat.choose p (k + 1) :=
      hp.out.dvd_choose_self (by omega) (by omega)
    have hmul_div : p * (Nat.choose p (k + 1) / p) = Nat.choose p (k + 1) :=
      Nat.mul_div_cancel' hdvd
    have hX : (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (k - 1) = Polynomial.X ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    calc
      (-1 : Polynomial ℤ) ^ k * (Nat.choose p (k + 1) : Polynomial ℤ) * Polynomial.X ^ k
        = (-1 : Polynomial ℤ) ^ k * ((p * (Nat.choose p (k + 1) / p) : ℕ) : Polynomial ℤ) *
            (Polynomial.X * Polynomial.X ^ (k - 1)) := by
          rw [hmul_div, hX]
      _ = (p : Polynomial ℤ) * (Polynomial.X *
            ((-1 : Polynomial ℤ) ^ k * ((Nat.choose p (k + 1) / p : ℕ) : Polynomial ℤ) *
              Polynomial.X ^ (k - 1))) := by
          push_cast; ring
  rcases hmid with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  rw [hg]
  ring

/-- Helper: if `t ^ p = 1` (`p` prime) and `(t ^ a) v = v` with `0 < a < p`, then `t v = v`. -/
lemma perm_fix_of_pow_prime
    {V : Type*} {p : ℕ} [hp : Fact p.Prime]
    (t : Equiv.Perm V) (ht : t ^ p = 1) (v : V) (a : ℕ) (ha0 : 0 < a) (hap : a < p)
    (hta : (t ^ a) v = v) : t v = v := by
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h0
    exact absurd (Nat.le_of_dvd ha0 ((ZMod.natCast_eq_zero_iff a p).mp h0)) (not_le.mpr hap)
  let m : ℕ := ((a : ZMod p)⁻¹).val
  have ham : (a * m) % p = 1 % p := by
    have h1 : ((a * m : ℕ) : ZMod p) = 1 := by
      push_cast; simp [m, mul_inv_cancel₀ ha_ne]
    exact (ZMod.natCast_eq_natCast_iff' (a * m) 1 p).mp (by simpa using h1)
  have hpow_m : ∀ n : ℕ, ((t ^ a) ^ n) v = v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hta]
  have hm := hpow_m m
  rw [← pow_mul] at hm
  have hdiv : a * m = p * ((a * m) / p) + (a * m) % p := (Nat.div_add_mod _ _).symm
  rw [hdiv, ham, Nat.mod_eq_of_lt hp.out.one_lt, pow_add, pow_mul, ht, one_pow,
    one_mul, pow_one] at hm
  exact hm

/-- Orbit telescoping over a domain `R` of characteristic zero: if `t ^ p = 1` (`p` prime)
and `∑_{k < p} T_t^k x = 0`, then `x = y - T_t y` for some `y : V → R`. -/
lemma exists_sub_permMatrix_of_norm_zero
    {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (t : Equiv.Perm V) (ht : t ^ p = 1) (x : V → R)
    (hx : (∑ k ∈ Finset.range p, (permMatrix R t ^ k) *ᵥ x) = 0) :
    ∃ y : V → R, x = y - permMatrix R t *ᵥ y := by
  let s : Setoid V :=
    { r := fun u v => ∃ k : ℕ, k < p ∧ (t ^ k) u = v
      iseqv :=
        { refl := fun u => ⟨0, hp.out.pos, by simp⟩
          symm := by
            rintro u v ⟨k, hkp, rfl⟩
            refine ⟨(p - k) % p, Nat.mod_lt _ hp.out.pos, ?_⟩
            by_cases hk0 : k = 0
            · subst hk0; simp
            · have hsub : (p - k) % p = p - k := Nat.mod_eq_of_lt (by omega)
              rw [hsub, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hkp), ht]
              simp
          trans := by
            rintro u v w ⟨k1, hk1, rfl⟩ ⟨k2, hk2, rfl⟩
            refine ⟨(k2 + k1) % p, Nat.mod_lt _ hp.out.pos, ?_⟩
            rw [← Equiv.Perm.mul_apply, ← pow_add]
            have hdiv : k2 + k1 = p * ((k2 + k1) / p) + (k2 + k1) % p :=
              (Nat.div_add_mod _ _).symm
            conv_rhs => rw [hdiv, pow_add, pow_mul, ht, one_pow, one_mul] } }
  let rep : V → V := fun v => Quotient.out (Quotient.mk s v)
  have hrep_rel : ∀ v : V, s.r (rep v) v := fun v =>
    Quotient.exact (Quotient.out_eq (Quotient.mk s v))
  have hrep_t : ∀ v : V, rep (t v) = rep v := by
    intro v
    have hmk : Quotient.mk s (t v) = Quotient.mk s v :=
      Quotient.sound (s.symm ⟨1, hp.out.one_lt, by simp⟩)
    simp [rep, hmk]
  have hrep_tinv : ∀ v : V, rep (t⁻¹ v) = rep v := by
    intro v
    have := hrep_t (t⁻¹ v)
    simpa using this.symm
  let idx : V → ℕ := fun v => Classical.choose (hrep_rel v)
  have hidx_lt : ∀ v : V, idx v < p := fun v => (Classical.choose_spec (hrep_rel v)).1
  have hidx_eq : ∀ v : V, (t ^ idx v) (rep v) = v := fun v => (Classical.choose_spec (hrep_rel v)).2
  have hidx_unique : ∀ v : V, t v ≠ v → ∀ k : ℕ, k < p → (t ^ k) (rep v) = v → k = idx v := by
    intro v hne k hkp hk
    have hne_rep : t (rep v) ≠ rep v := by
      intro hfix
      apply hne
      rw [← hidx_eq v]
      have hcomm : t * (t ^ idx v) = (t ^ idx v) * t := by rw [← pow_succ', ← pow_succ]
      rw [← Equiv.Perm.mul_apply, hcomm, Equiv.Perm.mul_apply, hfix]
    have hilt := hidx_lt v
    by_contra hkj
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · have h1 : (t ^ (idx v - k)) (rep v) = rep v := by
        apply (t ^ k).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), hidx_eq, hk]
      exact hne_rep (perm_fix_of_pow_prime t ht (rep v) (idx v - k) (by omega) (by omega) h1)
    · have h1 : (t ^ (k - idx v)) (rep v) = rep v := by
        apply (t ^ idx v).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), hk, hidx_eq]
      exact hne_rep (perm_fix_of_pow_prime t ht (rep v) (k - idx v) (by omega) (by omega) h1)
  have hnorm_at : ∀ v : V, (∑ k ∈ Finset.range p, x ((t ^ k) v)) = 0 := by
    intro v
    have h0 : (∑ k ∈ Finset.range p, (permMatrix R t ^ k) *ᵥ x) v = 0 := congrFun hx v
    rw [Finset.sum_apply] at h0
    have hstep : ∀ k : ℕ, ((permMatrix R t ^ k) *ᵥ x) v = x ((t⁻¹ ^ k) v) := by
      intro k
      rw [← permMatrix_pow, permMatrix_mulVec, inv_pow]
    simp_rw [hstep] at h0
    have hreidx :
        (∑ k ∈ Finset.range p, x ((t ^ k) v)) = ∑ k ∈ Finset.range p, x ((t⁻¹ ^ k) v) := by
      refine Finset.sum_bij (fun k _ => (p - k) % p) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp.out.pos)
      · intro k1 hk1 k2 hk2 heq
        rw [Finset.mem_range] at hk1 hk2
        by_cases h1 : k1 = 0 <;> by_cases h2 : k2 = 0
        · rw [h1, h2]
        · subst h1
          rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq
          omega
        · subst h2
          rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq
          omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
          omega
      · intro r hr
        rw [Finset.mem_range] at hr
        refine ⟨(p - r) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp.out.pos), ?_⟩
        by_cases hr0 : r = 0
        · subst hr0; simp
        · have hlt1 : p - r < p := by omega
          rw [Nat.mod_eq_of_lt hlt1, Nat.sub_sub_self (le_of_lt hr), Nat.mod_eq_of_lt hr]
      · intro k hk
        rw [Finset.mem_range] at hk
        congr 1
        by_cases hk0 : k = 0
        · subst hk0; simp
        · rw [Nat.mod_eq_of_lt (by omega)]
          have hpow_inv : t⁻¹ ^ (p - k) = t ^ k := by
            rw [inv_pow]
            apply mul_right_cancel (b := t ^ (p - k))
            rw [inv_mul_cancel, ← pow_add, Nat.add_sub_cancel' (le_of_lt hk), ht]
          rw [hpow_inv]
    rw [hreidx, h0]
  let y : V → R := fun v =>
    if t v = v then 0 else ∑ j ∈ Finset.range (idx v), x ((t ^ (j + 1)) (rep v))
  refine ⟨y, ?_⟩
  funext v
  rw [Pi.sub_apply, permMatrix_mulVec]
  by_cases hv : t v = v
  · have htv : t⁻¹ v = v := by
      have := congrArg (fun u => t⁻¹ u) hv
      simpa using this.symm
    have hxv : x v = 0 := by
      have hsum := hnorm_at v
      have hfixk : ∀ k : ℕ, (t ^ k) v = v := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hv]
      simp_rw [hfixk] at hsum
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hp0 : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      exact (mul_eq_zero.mp hsum).resolve_left hp0
    simp [y, hv, htv, hxv]
  · have htinv_ne : t (t⁻¹ v) ≠ t⁻¹ v := by
      intro h
      apply hv
      have := congrArg t h
      simpa using this
    simp only [y, hv, htinv_ne, ↓reduceIte, hrep_tinv]
    by_cases h0 : idx v = 0
    · have hv_eq : v = rep v := by
        have := hidx_eq v
        rw [h0, pow_zero] at this
        exact this.symm
      have hidx_prev : idx (t⁻¹ v) = p - 1 := by
        symm
        apply hidx_unique (t⁻¹ v) htinv_ne (p - 1) (Nat.sub_lt hp.out.pos zero_lt_one)
        rw [hrep_tinv]
        apply t.injective
        have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
        rw [← Equiv.Perm.mul_apply, ← pow_succ', hsub, ht]
        simpa using hv_eq.symm
      rw [h0, Finset.range_zero, Finset.sum_empty, zero_sub, hidx_prev]
      have hnorm_rep := hnorm_at (rep v)
      have hsplit : (∑ k ∈ Finset.range p, x ((t ^ k) (rep v))) =
          x (rep v) + ∑ j ∈ Finset.range (p - 1), x ((t ^ (j + 1)) (rep v)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hp.out.pos, Finset.sum_range_succ']
        simp [add_comm]
      rw [hsplit] at hnorm_rep
      have hres : x (rep v) = -(∑ j ∈ Finset.range (p - 1), x ((t ^ (j + 1)) (rep v))) :=
        eq_neg_of_add_eq_zero_left hnorm_rep
      conv_lhs => rw [hv_eq]
      exact hres
    · have hpos : 0 < idx v := Nat.pos_of_ne_zero h0
      have hilt := hidx_lt v
      have hidx_prev : idx (t⁻¹ v) = idx v - 1 := by
        symm
        apply hidx_unique (t⁻¹ v) htinv_ne (idx v - 1) (by omega)
        rw [hrep_tinv]
        apply t.injective
        have hsub : idx v - 1 + 1 = idx v := Nat.sub_add_cancel hpos
        rw [← Equiv.Perm.mul_apply, ← pow_succ', hsub, hidx_eq]
        simp
      rw [hidx_prev]
      conv_rhs =>
        arg 1
        rw [← Nat.sub_add_cancel hpos, Finset.sum_range_succ]
      rw [add_sub_cancel_left, Nat.sub_add_cancel hpos, hidx_eq]

/-- Free-orbit sum vanishes in `ZMod p`: if `t ^ p = 1` (`p` prime) and `f : V → ZMod p`
is `t`-invariant, then `∑ v with t v ≠ v, f v = 0`. -/
lemma sum_nonfix_invariant_eq_zero
    {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℕ} [hp : Fact p.Prime]
    (t : Equiv.Perm V) (ht : t ^ p = 1) (f : V → ZMod p) (hf : ∀ v, f (t v) = f v) :
    (∑ v ∈ Finset.univ.filter (fun v : V => t v ≠ v), f v) = 0 := by
  let U : Finset V := Finset.univ.filter (fun v : V => t v ≠ v)
  let s : Setoid V :=
    { r := fun u v => ∃ k : ℕ, k < p ∧ (t ^ k) u = v
      iseqv :=
        { refl := fun u => ⟨0, hp.out.pos, by simp⟩
          symm := by
            rintro u v ⟨k, hkp, rfl⟩
            refine ⟨(p - k) % p, Nat.mod_lt _ hp.out.pos, ?_⟩
            by_cases hk0 : k = 0
            · subst hk0; simp
            · rw [Nat.mod_eq_of_lt (by omega), ← Equiv.Perm.mul_apply, ← pow_add,
                Nat.sub_add_cancel (le_of_lt hkp), ht]
              simp
          trans := by
            rintro u v w ⟨k1, hk1, rfl⟩ ⟨k2, hk2, rfl⟩
            refine ⟨(k2 + k1) % p, Nat.mod_lt _ hp.out.pos, ?_⟩
            rw [← Equiv.Perm.mul_apply, ← pow_add]
            have hdiv : k2 + k1 = p * ((k2 + k1) / p) + (k2 + k1) % p :=
              (Nat.div_add_mod _ _).symm
            conv_rhs => rw [hdiv, pow_add, pow_mul, ht, one_pow, one_mul] } }
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => Quotient.mk s v)
    (t := U.image (fun v => Quotient.mk s v)) (fun v hv => Finset.mem_image_of_mem _ hv)]
  refine Finset.sum_eq_zero fun q hq => ?_
  rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
  have hu_ne : t u ≠ u := (Finset.mem_filter.mp hu).2
  have hfiber :
      U.filter (fun v => Quotient.mk s v = Quotient.mk s u) =
        (Finset.range p).image (fun k => (t ^ k) u) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, U]
    constructor
    · rintro ⟨_, hrel⟩
      have hr : s.r u v := s.symm (Quotient.exact hrel)
      rcases hr with ⟨k, hkp, rfl⟩
      exact ⟨k, hkp, rfl⟩
    · rintro ⟨k, hkp, rfl⟩
      refine ⟨?_, Quotient.sound (s.symm ⟨k, hkp, rfl⟩)⟩
      intro hfix
      apply hu_ne
      apply (t ^ k).injective
      have hcomm : (t ^ k) * t = t * (t ^ k) := by rw [← pow_succ, ← pow_succ']
      rw [← Equiv.Perm.mul_apply, hcomm, Equiv.Perm.mul_apply, hfix]
  rw [hfiber]
  have hinj : Set.InjOn (fun k => (t ^ k) u) (Finset.range p : Set ℕ) := by
    intro k1 hk1 k2 hk2 heq
    rw [Finset.mem_coe, Finset.mem_range] at hk1 hk2
    dsimp only at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (t ^ (k2 - k1)) u = u := by
        apply (t ^ k1).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), heq]
      exact hu_ne (perm_fix_of_pow_prime t ht u (k2 - k1) (by omega) (by omega) h1)
    · have h1 : (t ^ (k1 - k2)) u = u := by
        apply (t ^ k2).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), heq]
      exact hu_ne (perm_fix_of_pow_prime t ht u (k1 - k2) (by omega) (by omega) h1)
  rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
  have hf_pow : ∀ k : ℕ, f ((t ^ k) u) = f u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]
  simp_rw [hf_pow]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp

/-- For a finite free module `L` over any `R` with `IsLocalization.Away N R` (`¬ (p : ℤ) ∣ N`),
`L ⧸ pSubmodule R L p` is `ZMod p`-linearly isomorphic to `Fin (finrank R L) → ZMod p`. -/
lemma quot_pSubmodule_equiv_and_finrank
    {R : Type*} [CommRing R] [Algebra ℤ R]
    {p : ℕ} [hp : Fact p.Prime] {N : ℤ} [IsLocalization.Away N R] (hN : ¬ ((p : ℤ) ∣ N))
    {L : Type*} [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.Free R L] :
    let pL := pSubmodule R L p
    have htor : ∀ q : L ⧸ pL, p • q = 0 := fun q => by
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        change Submodule.Quotient.mk (p • x) = 0
        rw [Submodule.Quotient.mk_eq_zero, mem_pSubmodule_iff]
        exact ⟨x, rfl⟩
    letI : Module (ZMod p) (L ⧸ pL) := zmodModuleOfTorsion p (L ⧸ pL) htor
    FiniteDimensional (ZMod p) (L ⧸ pL) ∧ Module.finrank (ZMod p) (L ⧸ pL) = Module.finrank R L := by
  intro pL htor
  have hN0 : N ≠ 0 := ne_zero_of_not_dvd p N hN
  have : IsDomain R := isDomain_of_isLocalization_away N hN0
  let mQ : Module (ZMod p) (L ⧸ pL) := zmodModuleOfTorsion p (L ⧸ pL) htor
  let n := Module.finrank R L
  let b : Module.Basis (Fin n) R L := Module.finBasis R L
  let φ := awayHomZMod (R := R) p N hN
  have hrepr_sum : ∀ (c : Fin n → R) (i : Fin n), b.repr (∑ j : Fin n, c j • b j) i = c i := by
    intro c i
    have hsum_eval :
        (∑ j : Fin n, b.repr (c j • b j)) i = ∑ j : Fin n, (b.repr (c j • b j)) i :=
      map_sum (FunLike.evalAddMonoidHom (Fin n →₀ R) i) _ _
    rw [map_sum, hsum_eval]
    rw [Finset.sum_eq_single i]
    · simp [map_smul, b.repr_self]
    · intro j _ hji
      simp [map_smul, b.repr_self, hji]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  let f : L →+ (Fin n → ZMod p) :=
    { toFun := fun x i => φ (b.repr x i)
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp }
  have hf_surj : Function.Surjective f := by
    intro v
    have hlift : ∀ i : Fin n, ∃ r : R, φ r = v i := fun i => awayHomZMod_surjective p N hN (v i)
    choose r hr using hlift
    refine ⟨∑ i : Fin n, r i • b i, ?_⟩
    ext i
    change φ (b.repr (∑ j : Fin n, r j • b j) i) = v i
    rw [hrepr_sum r i, hr i]
  have hf_ker : ∀ x : L, f x = 0 ↔ x ∈ pL := by
    intro x
    rw [mem_pSubmodule_iff]
    constructor
    · intro hx
      have hcoord : ∀ i : Fin n, ((p : ℤ) : R) ∣ b.repr x i := fun i =>
        (awayHomZMod_eq_zero_iff p N hN (b.repr x i)).mp (congrFun hx i)
      choose c hc using hcoord
      refine ⟨∑ i : Fin n, c i • b i, ?_⟩
      apply b.repr.injective
      ext i
      rw [map_nsmul, smul_apply, hrepr_sum c i, nsmul_eq_mul, hc i]
      norm_cast
    · rintro ⟨y, rfl⟩
      ext i
      change φ (b.repr (p • y) i) = 0
      rw [map_nsmul, smul_apply, nsmul_eq_mul, map_mul]
      have hp0 : φ (p : R) = 0 := by
        have : (p : R) = algebraMap ℤ R (p : ℤ) := by simp
        rw [this, awayHomZMod_algebraMap]
        simp
      rw [hp0, zero_mul]
  let fbar : (L ⧸ pL) →+ (Fin n → ZMod p) :=
    QuotientAddGroup.lift pL.toAddSubgroup f (fun x hx => (hf_ker x).mpr hx)
  have hfbar_bij : Function.Bijective fbar := by
    constructor
    · intro q1 q2 hq
      induction q1 using QuotientAddGroup.induction_on with
      | H x1 =>
        induction q2 using QuotientAddGroup.induction_on with
        | H x2 =>
          change f x1 = f x2 at hq
          have hsub : f (x1 - x2) = 0 := by rw [map_sub, hq, sub_self]
          exact (Submodule.Quotient.eq pL).mpr ((hf_ker (x1 - x2)).mp hsub)
    · intro v
      rcases hf_surj v with ⟨x, rfl⟩
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  let eAdd : (L ⧸ pL) ≃+ (Fin n → ZMod p) := AddEquiv.ofBijective fbar hfbar_bij
  let eLin : (L ⧸ pL) ≃ₗ[ZMod p] (Fin n → ZMod p) :=
    { toEquiv := eAdd.toEquiv
      map_add' := eAdd.map_add
      map_smul' := fun a q => by
        change eAdd (a.val • q) = a • eAdd q
        rw [map_nsmul]
        ext i
        simp }
  refine ⟨Module.Finite.equiv eLin.symm, ?_⟩
  rw [eLin.finrank_eq, Module.finrank_fin_fun]

end PIDModule

end Graphs.Common
