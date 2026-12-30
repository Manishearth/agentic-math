import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Permutation Matrices and `Localization.Away N` Homomorphisms

Defines `Graphs.Common.permMatrix` and basic properties of the PID `Localization.Away N`,
together with its canonical homomorphisms `awayToRat` (`→+* ℚ`) and `awayToZMod` (`→+* ZMod p`)
for primes `p ∤ N`.
-/

namespace Graphs.Common

open scoped Matrix BigOperators

section PermMatrix

variable {V : Type*} [DecidableEq V]

/-- The permutation matrix of `t : Equiv.Perm V` over a ring `R`: entry `(i, j)` is `1` iff `i = t j`. -/
def permMatrix (R : Type*) [Zero R] [One R] (t : Equiv.Perm V) : Matrix V V R :=
  Matrix.of fun i j => if i = t j then 1 else 0

@[simp]
lemma permMatrix_apply (R : Type*) [Zero R] [One R] (t : Equiv.Perm V) (i j : V) :
    permMatrix R t i j = if i = t j then 1 else 0 := rfl

lemma permMatrix_one (R : Type*) [Zero R] [One R] :
    permMatrix (V := V) R 1 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [permMatrix, Matrix.one_apply, h]

lemma permMatrix_mul [Fintype V] (R : Type*) [Semiring R] (s t : Equiv.Perm V) :
    permMatrix R (s * t) = permMatrix R s * permMatrix R t := by
  ext i k
  simp only [permMatrix, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (t k)]
  · by_cases h : i = s (t k) <;> simp [Equiv.Perm.mul_apply, h]
  · intro j _ hjk
    simp [hjk]
  · intro h
    exact (h (Finset.mem_univ (t k))).elim

lemma permMatrix_pow [Fintype V] (R : Type*) [Semiring R] (t : Equiv.Perm V) (k : ℕ) :
    permMatrix R (t ^ k) = (permMatrix R t) ^ k := by
  induction k with
  | zero => simp [permMatrix_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, permMatrix_mul, ih]

lemma permMatrix_mulVec [Fintype V] (R : Type*) [Semiring R] (t : Equiv.Perm V) (x : V → R) (i : V) :
    (permMatrix R t *ᵥ x) i = x (t⁻¹ i) := by
  simp only [Matrix.mulVec, dotProduct, permMatrix_apply]
  rw [Finset.sum_eq_single (t⁻¹ i)]
  · simp
  · intro j _ hj
    have : i ≠ t j := by
      intro h
      apply hj
      have := congrArg (fun v => t⁻¹ v) h
      simpa using this.symm
    simp [this]
  · intro h
    exact (h (Finset.mem_univ (t⁻¹ i))).elim

lemma permMatrix_mul_apply [Fintype V] (R : Type*) [Semiring R] (t : Equiv.Perm V)
    (A : Matrix V V R) (i j : V) :
    (permMatrix R t * A) i j = A (t⁻¹ i) j := by
  simp only [Matrix.mul_apply, permMatrix_apply]
  rw [Finset.sum_eq_single (t⁻¹ i)]
  · simp
  · intro k _ hk
    have : i ≠ t k := by
      intro h
      apply hk
      have := congrArg (fun v => t⁻¹ v) h
      simpa using this.symm
    simp [this]
  · intro h
    exact (h (Finset.mem_univ (t⁻¹ i))).elim

lemma mul_permMatrix_apply [Fintype V] (R : Type*) [Semiring R] (t : Equiv.Perm V)
    (A : Matrix V V R) (i j : V) :
    (A * permMatrix R t) i j = A i (t j) := by
  simp only [Matrix.mul_apply, permMatrix_apply]
  rw [Finset.sum_eq_single (t j)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact (h (Finset.mem_univ (t j))).elim

lemma permMatrix_comm_iff [Fintype V] {R : Type*} [Semiring R] (t : Equiv.Perm V)
    (A : Matrix V V R) :
    permMatrix R t * A = A * permMatrix R t ↔ ∀ i j, A (t i) (t j) = A i j := by
  constructor
  · intro h i j
    have hij := congrArg (fun M => M (t i) j) h
    rw [permMatrix_mul_apply, mul_permMatrix_apply] at hij
    simpa using hij.symm
  · intro h
    ext i j
    rw [permMatrix_mul_apply, mul_permMatrix_apply]
    have := h (t⁻¹ i) j
    simpa using this.symm

lemma permMatrix_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (t : Equiv.Perm V) :
    (permMatrix R t).map f = permMatrix S t := by
  ext i j
  by_cases h : i = t j <;> simp [permMatrix, h]

lemma trace_permMatrix [Fintype V] (R : Type*) [CommSemiring R] (t : Equiv.Perm V) :
    Matrix.trace (permMatrix R t) = (Fintype.card { v : V // t v = v } : R) := by
  simp only [Matrix.trace, Matrix.diag_apply, permMatrix_apply]
  have hcard :
      (∑ i : V, if i = t i then (1 : R) else 0) =
      ((Finset.univ.filter (fun i : V => t i = i)).card : R) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases h : t i = i
    · simp [h]
    · have h' : i ≠ t i := fun heq => h heq.symm
      simp [h, h']
  rw [hcard, Fintype.card_subtype]

end PermMatrix

section LocalizationHoms

/-- Any localization of `ℤ` away from `N` is a principal ideal ring. -/
lemma isPrincipalIdealRing_of_isLocalization_away
    {R : Type*} [CommRing R] [Algebra ℤ R] (N : ℤ) [IsLocalization.Away N R] :
    IsPrincipalIdealRing R := by
  constructor
  intro I
  let J : Ideal ℤ := I.comap (algebraMap ℤ R)
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal J
  refine ⟨algebraMap ℤ R a, ?_⟩
  apply le_antisymm
  · intro x hx
    obtain ⟨⟨b, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers N) x
    have hb_mem : b ∈ J := by
      change algebraMap ℤ R b ∈ I
      have hspec := IsLocalization.mk'_spec' R b ⟨s, hs⟩
      rw [← hspec]
      exact I.mul_mem_left _ hx
    rw [ha, Ideal.mem_span_singleton] at hb_mem
    rcases hb_mem with ⟨c, rfl⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨IsLocalization.mk' R c ⟨s, hs⟩, ?_⟩
    rw [IsLocalization.mk'_eq_iff_eq_mul]
    have hspec2 := IsLocalization.mk'_spec' R c ⟨s, hs⟩
    calc
      algebraMap ℤ R (a * c)
        = algebraMap ℤ R a * algebraMap ℤ R c := by simp
      _ = algebraMap ℤ R a * (algebraMap ℤ R s * IsLocalization.mk' R c ⟨s, hs⟩) := by
            rw [← hspec2]
      _ = (algebraMap ℤ R a * IsLocalization.mk' R c ⟨s, hs⟩) * algebraMap ℤ R s := by ring
  · rw [Ideal.span_singleton_le_iff_mem]
    have haJ : a ∈ J := by rw [ha]; exact Ideal.subset_span (Set.mem_singleton a)
    exact haJ

/-- Canonical ring homomorphism `R →+* ℚ` for any `IsLocalization.Away N R` with `N ≠ 0`. -/
noncomputable def awayHomRat {R : Type*} [CommRing R] [Algebra ℤ R] (N : ℤ)
    [IsLocalization.Away N R] (hN : N ≠ 0) : R →+* ℚ :=
  IsLocalization.Away.lift N (show IsUnit (algebraMap ℤ ℚ N) by
    rw [isUnit_iff_ne_zero]
    simpa using (Int.cast_ne_zero (α := ℚ)).mpr hN)

lemma awayHomRat_algebraMap {R : Type*} [CommRing R] [Algebra ℤ R] (N : ℤ)
    [IsLocalization.Away N R] (hN : N ≠ 0) (z : ℤ) :
    awayHomRat (R := R) N hN (algebraMap ℤ R z) = (z : ℚ) := by
  simp [awayHomRat]

lemma awayHomRat_injective {R : Type*} [CommRing R] [Algebra ℤ R] (N : ℤ)
    [IsLocalization.Away N R] (hN : N ≠ 0) : Function.Injective (awayHomRat (R := R) N hN) := by
  intro x y hxy
  obtain ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers N) x
  obtain ⟨⟨b, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers N) y
  have hx : (s : ℚ) * awayHomRat (R := R) N hN (IsLocalization.mk' R a ⟨s, hs⟩) = (a : ℚ) := by
    have := congrArg (awayHomRat (R := R) N hN) (IsLocalization.mk'_spec' R a ⟨s, hs⟩)
    simp only [map_mul, awayHomRat_algebraMap] at this
    exact this
  have hy : (t : ℚ) * awayHomRat (R := R) N hN (IsLocalization.mk' R b ⟨t, ht⟩) = (b : ℚ) := by
    have := congrArg (awayHomRat (R := R) N hN) (IsLocalization.mk'_spec' R b ⟨t, ht⟩)
    simp only [map_mul, awayHomRat_algebraMap] at this
    exact this
  have hab : (a : ℚ) * (t : ℚ) = (b : ℚ) * (s : ℚ) := by
    calc
      (a : ℚ) * (t : ℚ) =
          (s : ℚ) * awayHomRat (R := R) N hN (IsLocalization.mk' R a ⟨s, hs⟩) * (t : ℚ) := by
        rw [hx]
      _ = (t : ℚ) * awayHomRat (R := R) N hN (IsLocalization.mk' R b ⟨t, ht⟩) * (s : ℚ) := by
        rw [hxy]; ring
      _ = (b : ℚ) * (s : ℚ) := by rw [hy]
  have habZ : a * t = b * s := by exact_mod_cast hab
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg (algebraMap ℤ R) (by linarith : t * a = s * b)

lemma isDomain_of_isLocalization_away {R : Type*} [CommRing R] [Algebra ℤ R] (N : ℤ)
    [IsLocalization.Away N R] (hN : N ≠ 0) : IsDomain R :=
  Function.Injective.isDomain (awayHomRat (R := R) N hN) (awayHomRat_injective N hN)

lemma charZero_of_isLocalization_away {R : Type*} [CommRing R] [Algebra ℤ R] (N : ℤ)
    [IsLocalization.Away N R] (hN : N ≠ 0) : CharZero R := by
  constructor
  intro m n hmn
  have h1 := congrArg (awayHomRat (R := R) N hN) hmn
  simp only [map_natCast] at h1
  exact Nat.cast_injective h1

/-- Canonical reduction homomorphism `R →+* ZMod p` for `IsLocalization.Away N R`
when `p` is prime and `¬ (p : ℤ) ∣ N`. -/
noncomputable def awayHomZMod {R : Type*} [CommRing R] [Algebra ℤ R]
    (p : ℕ) [Fact p.Prime] (N : ℤ) [IsLocalization.Away N R] (hN : ¬ ((p : ℤ) ∣ N)) :
    R →+* ZMod p :=
  IsLocalization.Away.lift N (show IsUnit (algebraMap ℤ (ZMod p) N) by
    rw [isUnit_iff_ne_zero]
    intro h0
    apply hN
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd N p).mp h0)

lemma awayHomZMod_algebraMap {R : Type*} [CommRing R] [Algebra ℤ R]
    (p : ℕ) [Fact p.Prime] (N : ℤ) [IsLocalization.Away N R] (hN : ¬ ((p : ℤ) ∣ N)) (z : ℤ) :
    awayHomZMod (R := R) p N hN (algebraMap ℤ R z) = (z : ZMod p) := by
  simp [awayHomZMod]

lemma awayHomZMod_surjective {R : Type*} [CommRing R] [Algebra ℤ R]
    (p : ℕ) [Fact p.Prime] (N : ℤ) [IsLocalization.Away N R] (hN : ¬ ((p : ℤ) ∣ N)) :
    Function.Surjective (awayHomZMod (R := R) p N hN) := by
  intro y
  refine ⟨algebraMap ℤ R (y.val : ℤ), ?_⟩
  rw [awayHomZMod_algebraMap]
  simp

lemma ne_zero_of_not_dvd (p : ℕ) (N : ℤ) (hN : ¬ ((p : ℤ) ∣ N)) : N ≠ 0 := by
  intro h0
  subst h0
  exact hN (dvd_zero _)

lemma awayHomZMod_eq_zero_iff {R : Type*} [CommRing R] [Algebra ℤ R]
    (p : ℕ) [Fact p.Prime] (N : ℤ) [IsLocalization.Away N R] (hN : ¬ ((p : ℤ) ∣ N)) (x : R) :
    awayHomZMod (R := R) p N hN x = 0 ↔ ((p : ℤ) : R) ∣ x := by
  constructor
  · intro hx
    obtain ⟨⟨a, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers N) x
    have hspec := congrArg (awayHomZMod (R := R) p N hN) (IsLocalization.mk'_spec' R a ⟨s, hs⟩)
    simp only [map_mul, awayHomZMod_algebraMap] at hspec
    change (s : ZMod p) * awayHomZMod (R := R) p N hN (IsLocalization.mk' R a ⟨s, hs⟩) =
      (a : ZMod p) at hspec
    rw [hx, mul_zero] at hspec
    have hp_dvd : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hspec.symm
    rcases hp_dvd with ⟨b, rfl⟩
    refine ⟨IsLocalization.mk' R b ⟨s, hs⟩, ?_⟩
    change IsLocalization.mk' R ((p : ℤ) * b) ⟨s, hs⟩ = ((p : ℤ) : R) * IsLocalization.mk' R b ⟨s, hs⟩
    rw [IsLocalization.mk'_eq_iff_eq_mul]
    have hspec2 := IsLocalization.mk'_spec' R b ⟨s, hs⟩
    calc
      algebraMap ℤ R ((p : ℤ) * b)
        = ((p : ℤ) : R) * algebraMap ℤ R b := by simp
      _ = ((p : ℤ) : R) * (algebraMap ℤ R s * IsLocalization.mk' R b ⟨s, hs⟩) := by
            rw [← hspec2]
      _ = (((p : ℤ) : R) * IsLocalization.mk' R b ⟨s, hs⟩) * algebraMap ℤ R s := by ring
  · rintro ⟨y, rfl⟩
    rw [map_mul]
    have hp0 : awayHomZMod (R := R) p N hN ((p : ℤ) : R) = 0 := by
      have : ((p : ℤ) : R) = algebraMap ℤ R (p : ℤ) := by simp
      rw [this, awayHomZMod_algebraMap]
      simp
    rw [hp0, zero_mul]

/-- Canonical ring homomorphism `Localization.Away N →+* ℚ` for `N ≠ 0`. -/
noncomputable def awayToRat (N : ℤ) (hN : N ≠ 0) : Localization.Away N →+* ℚ :=
  awayHomRat N hN

/-- Canonical reduction homomorphism `Localization.Away N →+* ZMod p` for prime `p` with `¬ (p : ℤ) ∣ N`. -/
noncomputable def awayToZMod (p : ℕ) [Fact p.Prime] (N : ℤ) (hN : ¬ ((p : ℤ) ∣ N)) :
    Localization.Away N →+* ZMod p :=
  awayHomZMod p N hN

@[simp]
lemma awayToRat_algebraMap (N : ℤ) (hN : N ≠ 0) (z : ℤ) :
    awayToRat N hN (algebraMap ℤ (Localization.Away N) z) = (z : ℚ) :=
  awayHomRat_algebraMap N hN z

@[simp]
lemma awayToZMod_algebraMap (p : ℕ) [Fact p.Prime] (N : ℤ) (hN : ¬ ((p : ℤ) ∣ N)) (z : ℤ) :
    awayToZMod p N hN (algebraMap ℤ (Localization.Away N) z) = (z : ZMod p) :=
  awayHomZMod_algebraMap p N hN z

end LocalizationHoms

end Graphs.Common
