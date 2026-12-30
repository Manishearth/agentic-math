import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Elementary PID Trace–Rank Identity over `Localization.Away N`

This file develops a self-contained, elementary PID proof of the Trace–Rank Identity
for idempotent matrices over `Localization.Away (N : ℤ)` commuting with a
permutation matrix of prime order `p` not dividing `N`.

## Main results

* `Graphs.Common.permMatrix`: permutation matrices `Equiv.Perm V → Matrix V V R`.
* `Graphs.Common.trace_perm_mul_idempotent_int`: for any rational idempotent `E` commuting with
  a permutation `t` of prime order `p`, `trace (permMatrix ℚ t * E)` is an integer.
* `Graphs.Common.trace_perm_pow_mul_idempotent_eq`: Galois invariance of
  `trace (permMatrix ℚ (t ^ k) * E)` for `¬ (p ∣ k)`.
* `Graphs.Common.trace_perm_mul_idempotent_eq_finrank`: the **Trace–Rank Identity**:
  for a prime `p` with `¬ (p : ℤ) ∣ N`, an idempotent `E : Matrix V V (Localization.Away N)`
  commuting with `permMatrix _ t` (`t ^ p = 1`),
  ```
  Matrix.trace (permMatrix ℚ t * E.map (awayToRat N hN0)) =
    (Module.finrank (ZMod p) (LinearMap.range ((E.map (awayToZMod p N hN)).submatrix
      Subtype.val Subtype.val).mulVecLin) : ℚ)
  ```
* `Graphs.Common.trace_perm_mul_idempotent_nat`: non-negative integrality corollary.
* `Graphs.Common.trace_involution_mul_idempotent_eq_finrank`: specialization to `p = 2` and odd `N`.
* `Graphs.Common.finrank_idempotent_zmod_eq_val_trace`: for an idempotent matrix over `ZMod p`
  of size `< p`, its rank equals `(trace M).val`.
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

section RationalPrimeOrderTrace

variable {p : ℕ} [hp : Fact p.Prime]

/-- For an endomorphism `T` of a finite-dimensional `ℚ`-vector space `W` satisfying
`∑ k ∈ Finset.range p, T ^ k = 0` (`p` prime), `dim W = c * (p - 1)` and `trace T = -c`. -/
lemma finrank_and_trace_of_cyclotomic_zero
    {W : Type*} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (T : W →ₗ[ℚ] W) (hsum : (∑ k ∈ Finset.range p, T ^ k) = 0) :
    ∃ c : ℕ, Module.finrank ℚ W = c * (p - 1) ∧ LinearMap.trace ℚ W T = -(c : ℚ) := by
  let Φ : Polynomial ℚ := Polynomial.cyclotomic p ℚ
  have hΦ_eq : Φ = ∑ k ∈ Finset.range p, Polynomial.X ^ k := by
    simpa [Φ, Finset.sum_range_succ] using Polynomial.cyclotomic_prime ℚ p
  have hΦ_irred : Irreducible Φ := Polynomial.cyclotomic.irreducible_rat hp.out.pos
  have : Fact (Irreducible Φ) := ⟨hΦ_irred⟩
  have hΦ_eval : Polynomial.aeval T Φ = 0 := by
    rw [hΦ_eq, map_sum]
    simpa using hsum
  let act : (Polynomial ℚ ⧸ Ideal.span ({Φ} : Set (Polynomial ℚ))) →+* Module.End ℚ W :=
    Ideal.Quotient.lift (Ideal.span ({Φ} : Set (Polynomial ℚ))) (Polynomial.aeval T).toRingHom
      (fun f hf => by
        rw [Ideal.mem_span_singleton] at hf
        rcases hf with ⟨q, rfl⟩
        simp [hΦ_eval])
  let mKW : Module (AdjoinRoot Φ) W := Module.compHom W act
  have hsmul_rat : ∀ (q : ℚ) (w : W), (algebraMap ℚ (AdjoinRoot Φ) q) • w = q • w := by
    intro q w
    change act (Ideal.Quotient.mk (Ideal.span ({Φ} : Set (Polynomial ℚ))) (Polynomial.C q)) w = q • w
    have hmk : act (Ideal.Quotient.mk (Ideal.span ({Φ} : Set (Polynomial ℚ))) (Polynomial.C q)) =
        (Polynomial.aeval T).toRingHom (Polynomial.C q) :=
      Ideal.Quotient.lift_mk (Ideal.span ({Φ} : Set (Polynomial ℚ)))
        (Polynomial.aeval T).toRingHom _
    rw [hmk]
    simp
  let st : IsScalarTower ℚ (AdjoinRoot Φ) W := IsScalarTower.of_algebraMap_smul hsmul_rat
  have hroot_smul : ∀ w : W, (AdjoinRoot.root Φ) • w = T w := by
    intro w
    change act (Ideal.Quotient.mk (Ideal.span ({Φ} : Set (Polynomial ℚ))) Polynomial.X) w = T w
    have hmk : act (Ideal.Quotient.mk (Ideal.span ({Φ} : Set (Polynomial ℚ))) Polynomial.X) =
        (Polynomial.aeval T).toRingHom Polynomial.X :=
      Ideal.Quotient.lift_mk (Ideal.span ({Φ} : Set (Polynomial ℚ)))
        (Polynomial.aeval T).toRingHom _
    rw [hmk]
    simp
  let pb : PowerBasis ℚ (AdjoinRoot Φ) := AdjoinRoot.powerBasis hΦ_irred.ne_zero
  have hpb_dim : pb.dim = p - 1 := by
    simp [pb, AdjoinRoot.powerBasis_dim, Φ, Polynomial.natDegree_cyclotomic,
      Nat.totient_prime hp.out]
  have hfinK : Module.finrank ℚ (AdjoinRoot Φ) = p - 1 := by
    rw [pb.finrank, hpb_dim]
  have : FiniteDimensional (AdjoinRoot Φ) W := FiniteDimensional.right ℚ (AdjoinRoot Φ) W
  let c := Module.finrank (AdjoinRoot Φ) W
  refine ⟨c, ?_, ?_⟩
  · have hmul := Module.finrank_mul_finrank ℚ (AdjoinRoot Φ) W
    rw [hfinK] at hmul
    linarith
  · let bW : Module.Basis (Fin c) (AdjoinRoot Φ) W := Module.finBasis (AdjoinRoot Φ) W
    let bProd : Module.Basis (Fin pb.dim × Fin c) ℚ W := pb.basis.smulTower bW
    rw [LinearMap.trace_eq_matrix_trace ℚ bProd T, Matrix.trace]
    have hdiag : ∀ (j : Fin pb.dim) (i : Fin c),
        LinearMap.toMatrix bProd bProd T (j, i) (j, i) =
          if j.val + 1 = pb.dim then -1 else 0 := by
      intro j i
      rw [LinearMap.toMatrix_apply]
      have hbasis_ji : bProd (j, i) = pb.basis j • bW i := by
        simp [bProd, Module.Basis.smulTower_apply]
      rw [hbasis_ji, ← hroot_smul, ← mul_smul]
      have hpb_j : pb.basis j = (AdjoinRoot.root Φ) ^ j.val := by
        simp [pb, AdjoinRoot.powerBasis_gen]
      by_cases hj : j.val + 1 = pb.dim
      · have hpow_top : AdjoinRoot.root Φ * pb.basis j =
            -(∑ k : Fin pb.dim, pb.basis k) := by
          have hpow1 : AdjoinRoot.root Φ * pb.basis j = (AdjoinRoot.root Φ) ^ (p - 1) := by
            rw [hpb_j, ← pow_succ', hj, hpb_dim]
          rw [hpow1]
          have hroot_zero :
              Polynomial.aeval (AdjoinRoot.root Φ)
                (∑ k ∈ Finset.range p, (Polynomial.X : Polynomial ℚ) ^ k) = 0 := by
            rw [← hΦ_eq]
            exact AdjoinRoot.eval₂_root Φ
          rw [map_sum] at hroot_zero
          simp only [map_pow, Polynomial.aeval_X] at hroot_zero
          have hp_pos : 0 < p := hp.out.pos
          have hsplit : ∑ k ∈ Finset.range p, (AdjoinRoot.root Φ) ^ k =
              (∑ k ∈ Finset.range (p - 1), (AdjoinRoot.root Φ) ^ k) +
              (AdjoinRoot.root Φ) ^ (p - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hp_pos, Finset.sum_range_succ]
          rw [hsplit] at hroot_zero
          have hsum_fin : (∑ k : Fin pb.dim, pb.basis k) =
              ∑ k ∈ Finset.range (p - 1), (AdjoinRoot.root Φ) ^ k := by
            rw [← Fin.sum_univ_eq_sum_range (fun k => (AdjoinRoot.root Φ) ^ k) (p - 1)]
            refine Finset.sum_equiv (finCongr hpb_dim) (by simp) ?_
            intro k _
            simp [pb, AdjoinRoot.powerBasis_gen]
          rw [hsum_fin]
          exact eq_neg_of_add_eq_zero_right hroot_zero
        rw [hpow_top, neg_smul, Finset.sum_smul, map_neg, map_sum, neg_apply]
        have hsum_apply :
            (∑ x : Fin pb.dim, bProd.repr (pb.basis x • bW i)) (j, i) =
              ∑ x : Fin pb.dim, (bProd.repr (pb.basis x • bW i)) (j, i) :=
          map_sum (FunLike.evalAddMonoidHom ((Fin pb.dim × Fin c) →₀ ℚ) (j, i)) _ _
        rw [hsum_apply]
        have hterm : ∀ k : Fin pb.dim,
            bProd.repr (pb.basis k • bW i) (j, i) = if k = j then 1 else 0 := by
          intro k
          have h1 : pb.basis k • bW i = bProd (k, i) := by
            simp [bProd, Module.Basis.smulTower_apply]
          rw [h1, bProd.repr_self, Finsupp.single_apply]
          by_cases hk : k = j
          · simp [hk]
          · have hne : (k, i) ≠ (j, i) := fun h => hk (congrArg Prod.fst h)
            have hne' : (j, i) ≠ (k, i) := hne.symm
            simp [hk, hne']
        simp_rw [hterm]
        simp [hj]
      · have hj_lt : j.val + 1 < pb.dim := lt_of_le_of_ne j.isLt hj
        let j' : Fin pb.dim := ⟨j.val + 1, hj_lt⟩
        have hpow_next : AdjoinRoot.root Φ * pb.basis j = pb.basis j' := by
          rw [hpb_j, ← pow_succ']
          simp [pb, AdjoinRoot.powerBasis_gen, j']
        rw [hpow_next]
        have h1 : pb.basis j' • bW i = bProd (j', i) := by
          simp [bProd, Module.Basis.smulTower_apply]
        rw [h1, bProd.repr_self, Finsupp.single_apply]
        have hne_j : j' ≠ j := by
          intro h
          have : j'.val = j.val := congrArg Fin.val h
          simp [j'] at this
        have hne : (j, i) ≠ (j', i) := fun h => hne_j (congrArg Prod.fst h).symm
        simp [hne, hj]
    simp only [Matrix.diag_apply, Fintype.sum_prod_type]
    have hp_sub_pos : 0 < pb.dim := by
      rw [hpb_dim]
      exact Nat.sub_pos_of_lt hp.out.one_lt
    have hinner : ∀ i : Fin c,
        (∑ j : Fin pb.dim, LinearMap.toMatrix bProd bProd T (j, i) (j, i)) = -1 := by
      intro i
      simp_rw [fun j => hdiag j i]
      rw [Finset.sum_eq_single ⟨pb.dim - 1, Nat.sub_lt hp_sub_pos zero_lt_one⟩]
      · have htop : pb.dim - 1 + 1 = pb.dim := Nat.sub_add_cancel hp_sub_pos
        simp [htop]
      · intro j _ hjne
        have : j.val + 1 ≠ pb.dim := by
          intro heq
          apply hjne
          ext
          change j.val = pb.dim - 1
          omega
        simp [this]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [Finset.sum_comm]
    simp [hinner]

/-- For an endomorphism `T` of a finite-dimensional `ℚ`-vector space `W` with `T ^ p = 1`
(`p` prime), `W` splits into `W_fix = ker (1 - T)` and `W_0 = ker (∑_{k < p} T^k)`,
and `trace T = dim W_fix - dim W_0 / (p - 1)`. -/
lemma trace_prime_order_rat
    {W : Type*} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (T : W →ₗ[ℚ] W) (hTp : T ^ p = 1) :
    ∃ c : ℕ,
      Module.finrank ℚ (LinearMap.ker (∑ k ∈ Finset.range p, T ^ k)) = c * (p - 1) ∧
      LinearMap.trace ℚ W T =
        (Module.finrank ℚ (LinearMap.ker (1 - T)) : ℚ) - (c : ℚ) := by
  let N_t : W →ₗ[ℚ] W := ∑ k ∈ Finset.range p, T ^ k
  let W_fix : Submodule ℚ W := LinearMap.ker (1 - T)
  let W_0 : Submodule ℚ W := LinearMap.ker N_t
  have hT_N : T * N_t = N_t := by
    change T * (∑ k ∈ Finset.range p, T ^ k) = ∑ k ∈ Finset.range p, T ^ k
    rw [Finset.mul_sum]
    have hshift : (∑ k ∈ Finset.range p, T * T ^ k) = ∑ k ∈ Finset.range p, T ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
    rw [hshift]
    have h1 := Finset.sum_range_succ' (fun k => T ^ k) p
    have h2 := Finset.sum_range_succ (fun k => T ^ k) p
    rw [pow_zero] at h1
    rw [hTp] at h2
    have h3 : (∑ k ∈ Finset.range p, T ^ (k + 1)) + 1 = (∑ k ∈ Finset.range p, T ^ k) + 1 := by
      rw [← h1, h2]
    exact add_right_cancel h3
  have hN_pow : ∀ k : ℕ, T ^ k * N_t = N_t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, hT_N]
  have hN_sq : N_t * N_t = (p : ℚ) • N_t := by
    change (∑ k ∈ Finset.range p, T ^ k) * N_t = (p : ℚ) • N_t
    rw [Finset.sum_mul]
    simp_rw [hN_pow]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℚ p N_t]
  have hcomp : IsCompl W_fix W_0 := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro w ⟨hw1, hw0⟩
      rw [Submodule.mem_bot]
      have hTw : T w = w := (sub_eq_zero.mp (LinearMap.mem_ker.mp hw1)).symm
      have hTkw : ∀ k : ℕ, (T ^ k) w = w := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => simp [pow_succ', ih, hTw]
      have hNw : N_t w = (p : ℚ) • w := by
        change (∑ k ∈ Finset.range p, T ^ k) w = (p : ℚ) • w
        rw [LinearMap.sum_apply]
        simp_rw [hTkw]
        rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℚ p w]
      have h0 : (p : ℚ) • w = 0 := by rw [← hNw]; exact LinearMap.mem_ker.mp hw0
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      exact (smul_eq_zero.mp h0).resolve_left hp0
    · rw [codisjoint_iff, eq_top_iff]
      intro w _
      let w1 : W := ((p : ℚ)⁻¹) • N_t w
      let w0 : W := w - w1
      have hw1 : w1 ∈ W_fix := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
        have hTNw : T (N_t w) = N_t w := LinearMap.congr_fun hT_N w
        simp [w1, map_smul, hTNw]
      have hw0 : w0 ∈ W_0 := by
        rw [LinearMap.mem_ker, map_sub]
        have hNNw : N_t (N_t w) = (p : ℚ) • N_t w := LinearMap.congr_fun hN_sq w
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        simp [w1, map_smul, hNNw, smul_smul, inv_mul_cancel₀ hp0]
      have hsum : w = w1 + w0 := by simp [w0]
      rw [hsum]
      exact Submodule.add_mem_sup hw1 hw0
  have hT_fix : ∀ w ∈ W_fix, T w ∈ W_fix := by
    intro w hw
    have hTw : T w = w := (sub_eq_zero.mp (LinearMap.mem_ker.mp hw)).symm
    rw [hTw]; exact hw
  have hT_0 : ∀ w ∈ W_0, T w ∈ W_0 := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    have hcomm : N_t * T = T * N_t := by
      change (∑ k ∈ Finset.range p, T ^ k) * T = T * (∑ k ∈ Finset.range p, T ^ k)
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [← pow_succ, ← pow_succ']
    have : N_t (T w) = T (N_t w) := LinearMap.congr_fun hcomm w
    rw [this, hw, map_zero]
  let T_fix : W_fix →ₗ[ℚ] W_fix := T.restrict hT_fix
  let T_0 : W_0 →ₗ[ℚ] W_0 := T.restrict hT_0
  have hT_fix_id : T_fix = LinearMap.id := by
    ext ⟨w, hw⟩
    exact (sub_eq_zero.mp (LinearMap.mem_ker.mp hw)).symm
  have hT_0_sum : (∑ k ∈ Finset.range p, T_0 ^ k) = 0 := by
    ext ⟨w, hw⟩
    change ((∑ k ∈ Finset.range p, T_0 ^ k) ⟨w, hw⟩ : W) = 0
    have hpow : ∀ k : ℕ, ((T_0 ^ k) ⟨w, hw⟩ : W) = (T ^ k) w := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ']
        change (T_0 ((T_0 ^ k) ⟨w, hw⟩) : W) = T ((T ^ k) w)
        simp [T_0, ih]
    rw [LinearMap.sum_apply, Submodule.coe_sum]
    simp_rw [hpow]
    have hw0 : N_t w = 0 := LinearMap.mem_ker.mp hw
    simpa [N_t, LinearMap.sum_apply] using hw0
  obtain ⟨c, hdim0, htr0⟩ := finrank_and_trace_of_cyclotomic_zero (p := p) T_0 hT_0_sum
  refine ⟨c, hdim0, ?_⟩
  let e : (W_fix × W_0) ≃ₗ[ℚ] W := Submodule.prodEquivOfIsCompl W_fix W_0 hcomp
  have hconj : (e.symm.toLinearMap ∘ₗ T) ∘ₗ e.toLinearMap = LinearMap.prodMap T_fix T_0 := by
    apply LinearMap.ext
    rintro ⟨⟨w1, hw1⟩, ⟨w0, hw0⟩⟩
    apply e.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.prodMap_apply]
    change T (w1 + w0) = T w1 + T w0
    exact map_add T w1 w0
  have htr_eq : LinearMap.trace ℚ W T =
      LinearMap.trace ℚ (W_fix × W_0) (LinearMap.prodMap T_fix T_0) := by
    rw [← hconj]
    simpa [LinearEquiv.conj_apply] using (LinearMap.trace_conj' T e.symm).symm
  rw [htr_eq]
  have htr_prod :
      LinearMap.trace ℚ (W_fix × W_0) (LinearMap.prodMap T_fix T_0) =
        LinearMap.trace ℚ W_fix T_fix + LinearMap.trace ℚ W_0 T_0 := by
    let b1 := Module.finBasis ℚ W_fix
    let b2 := Module.finBasis ℚ W_0
    let b := b1.prod b2
    rw [LinearMap.trace_eq_matrix_trace ℚ b, LinearMap.trace_eq_matrix_trace ℚ b1,
      LinearMap.trace_eq_matrix_trace ℚ b2]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [b, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [b, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
  rw [htr_prod, hT_fix_id, LinearMap.trace_id, htr0]
  ring

/-- Trace of `permMatrix ℚ t * E` for an idempotent `E` commuting with `permMatrix ℚ t` equals
the trace of `permMatrix ℚ t` restricted to `range E.mulVecLin`. -/
lemma trace_perm_mul_idempotent_eq_trace_range {V : Type*} [Fintype V] [DecidableEq V]
    (t : Equiv.Perm V) (E : Matrix V V ℚ)
    (hE_idem : E * E = E) (hE_comm : permMatrix ℚ t * E = E * permMatrix ℚ t) :
    let M := LinearMap.range E.mulVecLin
    have hTM : ∀ x ∈ M, (permMatrix ℚ t).mulVecLin x ∈ M := by
      rintro _ ⟨v, rfl⟩
      refine ⟨(permMatrix ℚ t).mulVecLin v, ?_⟩
      change E *ᵥ (permMatrix ℚ t *ᵥ v) = permMatrix ℚ t *ᵥ (E *ᵥ v)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hE_comm]
    Matrix.trace (permMatrix ℚ t * E) =
      LinearMap.trace ℚ M ((permMatrix ℚ t).mulVecLin.restrict hTM) := by
  intro M hTM
  let K := LinearMap.ker E.mulVecLin
  have hcomp : IsCompl M K := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨⟨v, rfl⟩, hx⟩
      rw [Submodule.mem_bot]
      have hx0 : E *ᵥ (E *ᵥ v) = 0 := LinearMap.mem_ker.mp hx
      rw [Matrix.mulVec_mulVec, hE_idem] at hx0
      exact hx0
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have h1 : E *ᵥ x ∈ M := ⟨x, rfl⟩
      have h2 : x - E *ᵥ x ∈ K := by
        rw [LinearMap.mem_ker]
        change E *ᵥ (x - E *ᵥ x) = 0
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hE_idem, sub_self]
      have : x = E *ᵥ x + (x - E *ᵥ x) := by abel
      rw [this]
      exact Submodule.add_mem_sup h1 h2
  let F_lin : (V → ℚ) →ₗ[ℚ] (V → ℚ) := (permMatrix ℚ t * E).mulVecLin
  have hF_M : ∀ x ∈ M, F_lin x = (permMatrix ℚ t).mulVecLin x := by
    rintro _ ⟨v, rfl⟩
    change (permMatrix ℚ t * E) *ᵥ (E *ᵥ v) = permMatrix ℚ t *ᵥ (E *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hE_idem, Matrix.mulVec_mulVec]
  have hF_K : ∀ x ∈ K, F_lin x = 0 := by
    intro x hx
    change (permMatrix ℚ t * E) *ᵥ x = 0
    rw [← Matrix.mulVec_mulVec, show E *ᵥ x = 0 from LinearMap.mem_ker.mp hx, Matrix.mulVec_zero]
  let e : (M × K) ≃ₗ[ℚ] (V → ℚ) := Submodule.prodEquivOfIsCompl M K hcomp
  let T_M : M →ₗ[ℚ] M := (permMatrix ℚ t).mulVecLin.restrict hTM
  have hconj : (e.symm.toLinearMap ∘ₗ F_lin) ∘ₗ e.toLinearMap =
      LinearMap.prodMap T_M (0 : K →ₗ[ℚ] K) := by
    apply LinearMap.ext
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    apply e.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.prodMap_apply, LinearMap.zero_apply]
    change F_lin (x + y) = (permMatrix ℚ t).mulVecLin x + 0
    rw [map_add, hF_M x hx, hF_K y hy]
  rw [← Matrix.trace_mulVecLin_eq]
  change LinearMap.trace ℚ (V → ℚ) F_lin = LinearMap.trace ℚ M T_M
  have htr_eq : LinearMap.trace ℚ (V → ℚ) F_lin =
      LinearMap.trace ℚ (M × K) (LinearMap.prodMap T_M (0 : K →ₗ[ℚ] K)) := by
    rw [← hconj]
    simpa [LinearEquiv.conj_apply] using (LinearMap.trace_conj' F_lin e.symm).symm
  rw [htr_eq]
  let b1 := Module.finBasis ℚ M
  let b2 := Module.finBasis ℚ K
  let b := b1.prod b2
  rw [LinearMap.trace_eq_matrix_trace ℚ b, LinearMap.trace_eq_matrix_trace ℚ b1]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
  have hleft :
      (∑ i, LinearMap.toMatrix b b (LinearMap.prodMap T_M (0 : K →ₗ[ℚ] K))
        (Sum.inl i) (Sum.inl i)) =
      ∑ i, LinearMap.toMatrix b1 b1 T_M i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [b, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
  have hright :
      (∑ j, LinearMap.toMatrix b b (LinearMap.prodMap T_M (0 : K →ₗ[ℚ] K))
        (Sum.inr j) (Sum.inr j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [b, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
  rw [hleft, hright, add_zero]

/-- Rational integrality: for any prime `p`, permutation `t` with `t ^ p = 1`, and rational
idempotent `E` commuting with `permMatrix ℚ t`, `trace (permMatrix ℚ t * E)` is an integer. -/
theorem trace_perm_mul_idempotent_int {V : Type*} [Fintype V] [DecidableEq V]
    (t : Equiv.Perm V) (ht : t ^ p = 1) (E : Matrix V V ℚ)
    (hE_idem : E * E = E) (hE_comm : permMatrix ℚ t * E = E * permMatrix ℚ t) :
    ∃ z : ℤ, Matrix.trace (permMatrix ℚ t * E) = (z : ℚ) := by
  let M := LinearMap.range E.mulVecLin
  have hTM : ∀ x ∈ M, (permMatrix ℚ t).mulVecLin x ∈ M := by
    rintro _ ⟨v, rfl⟩
    refine ⟨(permMatrix ℚ t).mulVecLin v, ?_⟩
    change E *ᵥ (permMatrix ℚ t *ᵥ v) = permMatrix ℚ t *ᵥ (E *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hE_comm]
  let T_M : M →ₗ[ℚ] M := (permMatrix ℚ t).mulVecLin.restrict hTM
  have hTp : T_M ^ p = 1 := by
    ext ⟨x, hx⟩ v
    have hpow : ∀ k : ℕ, ((T_M ^ k) ⟨x, hx⟩ : V → ℚ) = (permMatrix ℚ (t ^ k)) *ᵥ x := by
      intro k
      induction k with
      | zero => simp [permMatrix_one]
      | succ k ih =>
        rw [pow_succ']
        change permMatrix ℚ t *ᵥ ((T_M ^ k) ⟨x, hx⟩ : V → ℚ) = _
        rw [ih, Matrix.mulVec_mulVec, ← permMatrix_mul, ← pow_succ']
    change ((T_M ^ p) ⟨x, hx⟩ : V → ℚ) v = x v
    rw [hpow p, ht, permMatrix_one, Matrix.one_mulVec]
  obtain ⟨c, _, htr⟩ := trace_prime_order_rat (p := p) T_M hTp
  rw [trace_perm_mul_idempotent_eq_trace_range t E hE_idem hE_comm]
  refine ⟨(Module.finrank ℚ (LinearMap.ker (1 - T_M)) : ℤ) - (c : ℤ), ?_⟩
  rw [htr]
  push_cast
  rfl

/-- Galois invariance: for prime `p`, `t ^ p = 1`, `¬ (p ∣ k)`, and rational idempotent `E`
commuting with `permMatrix ℚ t`, `trace (permMatrix ℚ (t ^ k) * E) = trace (permMatrix ℚ t * E)`. -/
theorem trace_perm_pow_mul_idempotent_eq {V : Type*} [Fintype V] [DecidableEq V]
    (t : Equiv.Perm V) (ht : t ^ p = 1) (k : ℕ) (hk : ¬ (p ∣ k))
    (E : Matrix V V ℚ) (hE_idem : E * E = E) (hE_comm : permMatrix ℚ t * E = E * permMatrix ℚ t) :
    Matrix.trace (permMatrix ℚ (t ^ k) * E) = Matrix.trace (permMatrix ℚ t * E) := by
  have hE_comm_k : permMatrix ℚ (t ^ k) * E = E * permMatrix ℚ (t ^ k) := by
    rw [permMatrix_pow]
    exact Commute.pow_left hE_comm k
  have hk_ne : (k : ZMod p) ≠ 0 := by
    intro h0
    exact hk ((ZMod.natCast_eq_zero_iff k p).mp h0)
  let m : ℕ := ((k : ZMod p)⁻¹).val
  have hkm : (k * m) % p = 1 % p := by
    have h1 : ((k * m : ℕ) : ZMod p) = 1 := by
      push_cast
      simp [m, mul_inv_cancel₀ hk_ne]
    exact (ZMod.natCast_eq_natCast_iff' (k * m) 1 p).mp (by simpa using h1)
  have htkm : (t ^ k) ^ m = t := by
    rw [← pow_mul]
    have hdiv : k * m = p * ((k * m) / p) + (k * m) % p := (Nat.div_add_mod (k * m) p).symm
    rw [hdiv, hkm, Nat.mod_eq_of_lt hp.out.one_lt, pow_add, pow_mul, ht, one_pow, one_mul, pow_one]
  let M := LinearMap.range E.mulVecLin
  have hTM : ∀ x ∈ M, (permMatrix ℚ t).mulVecLin x ∈ M := by
    rintro _ ⟨v, rfl⟩
    refine ⟨(permMatrix ℚ t).mulVecLin v, ?_⟩
    change E *ᵥ (permMatrix ℚ t *ᵥ v) = permMatrix ℚ t *ᵥ (E *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hE_comm]
  have hTMk : ∀ x ∈ M, (permMatrix ℚ (t ^ k)).mulVecLin x ∈ M := by
    rintro _ ⟨v, rfl⟩
    refine ⟨(permMatrix ℚ (t ^ k)).mulVecLin v, ?_⟩
    change E *ᵥ (permMatrix ℚ (t ^ k) *ᵥ v) = permMatrix ℚ (t ^ k) *ᵥ (E *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hE_comm_k]
  let T : M →ₗ[ℚ] M := (permMatrix ℚ t).mulVecLin.restrict hTM
  let Tk : M →ₗ[ℚ] M := (permMatrix ℚ (t ^ k)).mulVecLin.restrict hTMk
  have hT_pow : ∀ n : ℕ, ∀ x : M, ((T ^ n) x : V → ℚ) = (permMatrix ℚ (t ^ n)) *ᵥ (x : V → ℚ) := by
    intro n x
    induction n with
    | zero => simp [permMatrix_one]
    | succ n ih =>
      rw [pow_succ']
      change permMatrix ℚ t *ᵥ ((T ^ n) x : V → ℚ) = _
      rw [ih, Matrix.mulVec_mulVec, ← permMatrix_mul, ← pow_succ']
  have hTk_eq : Tk = T ^ k := by
    ext x v
    change (permMatrix ℚ (t ^ k) *ᵥ (x : V → ℚ)) v = ((T ^ k) x : V → ℚ) v
    rw [hT_pow k x]
  have hTp : T ^ p = 1 := by
    ext x v
    change ((T ^ p) x : V → ℚ) v = (x : V → ℚ) v
    rw [hT_pow p x, ht, permMatrix_one, Matrix.one_mulVec]
  have hTkp : Tk ^ p = 1 := by rw [hTk_eq, ← pow_mul, mul_comm, pow_mul, hTp, one_pow]
  have hTkm : Tk ^ m = T := by
    ext x v
    rw [hTk_eq, ← pow_mul, hT_pow (k * m) x]
    have h1 := hT_pow 1 x
    rw [pow_one, pow_one] at h1
    rw [h1]
    have hpow_eq : t ^ (k * m) = t := by simpa [pow_mul] using htkm
    rw [hpow_eq]
  have hfix_eq : LinearMap.ker (1 - Tk) = LinearMap.ker (1 - T) := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
    constructor
    · intro hx
      have h1 : ∀ n : ℕ, (Tk ^ n) x = x := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => simp [pow_succ', ih, hx.symm]
      rw [← hTkm, h1 m]
    · intro hx
      have h1 : ∀ n : ℕ, (T ^ n) x = x := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => simp [pow_succ', ih, hx.symm]
      rw [hTk_eq, h1 k]
  have hsum_eq : (∑ j ∈ Finset.range p, Tk ^ j) = ∑ j ∈ Finset.range p, T ^ j := by
    have hpow_mod : ∀ n : ℕ, T ^ n = T ^ (n % p) := by
      intro n
      conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hTp, one_pow, one_mul]
    calc
      (∑ j ∈ Finset.range p, Tk ^ j)
        = ∑ j ∈ Finset.range p, T ^ ((k * j) % p) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hTk_eq, ← pow_mul, hpow_mod]
      _ = ∑ j ∈ Finset.range p, T ^ j := by
          refine Finset.sum_bij (fun j _ => (k * j) % p) ?_ ?_ ?_ ?_
          · intro j _
            exact Finset.mem_range.mpr (Nat.mod_lt _ hp.out.pos)
          · intro j1 hj1 j2 hj2 heq
            have h1 : (k : ZMod p) * (j1 : ZMod p) = (k : ZMod p) * (j2 : ZMod p) := by
              have := (ZMod.natCast_eq_natCast_iff' (k * j1) (k * j2) p).mpr heq
              simpa [Nat.cast_mul] using this
            have h2 : (j1 : ZMod p) = (j2 : ZMod p) := mul_left_cancel₀ hk_ne h1
            have h3 := (ZMod.natCast_eq_natCast_iff' j1 j2 p).mp h2
            rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hj1),
                Nat.mod_eq_of_lt (Finset.mem_range.mp hj2)] at h3
            exact h3
          · intro r hr
            refine ⟨(m * r) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp.out.pos), ?_⟩
            have h1 : ((k * ((m * r) % p) : ℕ) : ZMod p) = (r : ZMod p) := by
              push_cast
              rw [ZMod.natCast_mod]
              push_cast
              rw [← mul_assoc]
              have hkm' : (k : ZMod p) * (m : ZMod p) = 1 := by
                simp [m, mul_inv_cancel₀ hk_ne]
              rw [hkm', one_mul]
            have h2 := (ZMod.natCast_eq_natCast_iff' (k * ((m * r) % p)) r p).mp h1
            rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hr)] at h2
            exact h2
          · intro j _
            rfl
  obtain ⟨c1, hdim1, htr1⟩ := trace_prime_order_rat (p := p) T hTp
  obtain ⟨c2, hdim2, htr2⟩ := trace_prime_order_rat (p := p) Tk hTkp
  rw [hsum_eq] at hdim2
  have hc_eq : c2 = c1 := by
    have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
    have : c2 * (p - 1) = c1 * (p - 1) := hdim2.symm.trans hdim1
    exact Nat.eq_of_mul_eq_mul_right hpos this
  rw [trace_perm_mul_idempotent_eq_trace_range (t ^ k) E hE_idem hE_comm_k,
      trace_perm_mul_idempotent_eq_trace_range t E hE_idem hE_comm]
  change LinearMap.trace ℚ M Tk = LinearMap.trace ℚ M T
  rw [htr2, htr1, hfix_eq, hc_eq]

end RationalPrimeOrderTrace

section PIDTraceRank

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

/-- Telescoping PID lemma on an abstract finite free `R`-module `W`:
if `Δ₀ : W →ₗ[R] W` is injective and `∑_{k < p} (1 - Δ₀)^k = 0`, then
`Δ₀^(p - 1)(W) = p • W` and `finrank R W = (p - 1) * finrank (ZMod p) (W ⧸ range Δ₀)`. -/
lemma finrank_eq_pred_mul_quot_of_cyclotomic_zero
    {R : Type*} [CommRing R] [Algebra ℤ R]
    {p : ℕ} [hp : Fact p.Prime] {N : ℤ} [IsLocalization.Away N R] (hN : ¬ ((p : ℤ) ∣ N))
    {W : Type*} [AddCommGroup W] [Module R W] [Module.Finite R W] [Module.Free R W]
    (Δ₀ : W →ₗ[R] W) (hΔ₀_inj : Function.Injective Δ₀)
    (hsum_zero : (∑ k ∈ Finset.range p, ((1 : W →ₗ[R] W) - Δ₀) ^ k) = 0) :
    LinearMap.range (Δ₀ ^ (p - 1)) = pSubmodule R W p ∧
    ∃ htor : ∀ q : W ⧸ LinearMap.range Δ₀, p • q = 0,
      letI : Module (ZMod p) (W ⧸ LinearMap.range Δ₀) := zmodModuleOfTorsion p _ htor
      Module.finrank R W = (p - 1) * Module.finrank (ZMod p) (W ⧸ LinearMap.range Δ₀) := by
  have hΔ₀_top : LinearMap.range (Δ₀ ^ (p - 1)) = pSubmodule R W p := by
    obtain ⟨g, hg⟩ := cyclotomic_one_sub_decomp p
    let G : W →ₗ[R] W := Polynomial.aeval Δ₀ g
    have heval := congrArg (Polynomial.aeval Δ₀) hg
    simp only [map_sum, map_pow, map_sub, map_one, map_add, map_mul, map_neg,
      Polynomial.aeval_X, map_natCast] at heval
    rw [hsum_zero] at heval
    have hrel : Δ₀ ^ (p - 1) =
        (-1 : W →ₗ[R] W) ^ p * ((p : W →ₗ[R] W) * (1 + Δ₀ * G)) := by
      have h1 : (-1 : W →ₗ[R] W) ^ (p - 1) * Δ₀ ^ (p - 1) =
          -((p : W →ₗ[R] W) * (1 + Δ₀ * G)) :=
        eq_neg_of_add_eq_zero_right heval.symm
      have h2 := congrArg (fun f => (-1 : W →ₗ[R] W) ^ (p - 1) * f) h1
      have hsq : (-1 : W →ₗ[R] W) ^ (p - 1) * (-1 : W →ₗ[R] W) ^ (p - 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [← mul_assoc, hsq, one_mul] at h2
      rw [h2, mul_neg, ← neg_mul]
      congr 1
      have hp_pos : 0 < p := hp.out.pos
      conv_rhs => rw [← Nat.sub_add_cancel hp_pos, pow_succ']
      simp
    have hcomm_G : Commute Δ₀ G := by
      have hX : Polynomial.aeval Δ₀ (Polynomial.X : Polynomial ℤ) = Δ₀ := Polynomial.aeval_X Δ₀
      rw [← hX]
      exact (Commute.all (Polynomial.X : Polynomial ℤ) g).map (Polynomial.aeval Δ₀)
    have hcomm_p_all : ∀ f : W →ₗ[R] W, f * (p : W →ₗ[R] W) = (p : W →ₗ[R] W) * f := fun f => by
      ext x
      change f ((p : W →ₗ[R] W) x) = (p : W →ₗ[R] W) (f x)
      simp [natCast_apply_eq_smul, map_nsmul]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [mem_pSubmodule_iff, hrel]
      have hcomm_p :
          (-1 : W →ₗ[R] W) ^ p * ((p : W →ₗ[R] W) * (1 + Δ₀ * G)) =
          (p : W →ₗ[R] W) * ((-1 : W →ₗ[R] W) ^ p * (1 + Δ₀ * G)) := by
        rw [← mul_assoc, ← mul_assoc, hcomm_p_all]
      rw [hcomm_p]
      refine ⟨((-1 : W →ₗ[R] W) ^ p * (1 + Δ₀ * G)) x, ?_⟩
      change p • (((-1 : W →ₗ[R] W) ^ p * (1 + Δ₀ * G)) x) =
        ((p : W →ₗ[R] W) (((-1 : W →ₗ[R] W) ^ p * (1 + Δ₀ * G)) x))
      rw [natCast_apply_eq_smul]
    · rintro _ hx
      rcases (mem_pSubmodule_iff p _).mp hx with ⟨x, rfl⟩
      let S : W →ₗ[R] W := Δ₀ * G
      let H : W →ₗ[R] W := ∑ j ∈ Finset.range (p - 1), (-S) ^ j
      have hSH : (1 + S) * H = 1 - (-S) ^ (p - 1) := by
        have h1 : (1 : W →ₗ[R] W) + S = 1 - (-S) := by abel
        rw [h1, sub_mul, one_mul, Finset.mul_sum]
        have hshift :
            (∑ j ∈ Finset.range (p - 1), (-S) * (-S) ^ j) =
              ∑ j ∈ Finset.range (p - 1), (-S) ^ (j + 1) :=
          Finset.sum_congr rfl fun j _ => by rw [pow_succ']
        rw [hshift]
        have hs1 := Finset.sum_range_succ' (fun j => (-S) ^ j) (p - 1)
        have hs2 := Finset.sum_range_succ (fun j => (-S) ^ j) (p - 1)
        rw [pow_zero] at hs1
        have h3 : (∑ j ∈ Finset.range (p - 1), (-S) ^ j) + (-S) ^ (p - 1) =
            (∑ j ∈ Finset.range (p - 1), (-S) ^ (j + 1)) + 1 := by
          rw [← hs2, hs1]
        have h4 : (∑ j ∈ Finset.range (p - 1), (-S) ^ j) -
            (∑ j ∈ Finset.range (p - 1), (-S) ^ (j + 1)) = 1 - (-S) ^ (p - 1) := by
          apply eq_sub_of_add_eq
          rw [sub_add_eq_add_sub]
          apply sub_eq_of_eq_add
          rw [add_comm (1 : W →ₗ[R] W)]
          exact h3
        exact h4
      have hSpow : (-S) ^ (p - 1) = Δ₀ ^ (p - 1) * (-G) ^ (p - 1) := by
        have h1 : -S = Δ₀ * (-G) := by simp [S]
        rw [h1]
        exact (hcomm_G.neg_right).mul_pow (p - 1)
      have hp_id :
          (p : W →ₗ[R] W) =
            Δ₀ ^ (p - 1) *
              ((-1 : W →ₗ[R] W) ^ p * H + (p : W →ₗ[R] W) * (-G) ^ (p - 1)) := by
        have hleft : Δ₀ ^ (p - 1) * ((-1 : W →ₗ[R] W) ^ p * H) =
            (p : W →ₗ[R] W) * ((1 + S) * H) := by
          rw [hrel]
          have hsq : (-1 : W →ₗ[R] W) ^ p * (-1 : W →ₗ[R] W) ^ p = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]
            norm_num
          have hcomm_neg1 : ((p : W →ₗ[R] W) * (1 + S)) * (-1 : W →ₗ[R] W) ^ p =
              (-1 : W →ₗ[R] W) ^ p * ((p : W →ₗ[R] W) * (1 + S)) :=
            ((Commute.neg_one_left _).pow_left p).symm.eq
          calc
            (-1 : W →ₗ[R] W) ^ p * ((p : W →ₗ[R] W) * (1 + S)) *
                ((-1 : W →ₗ[R] W) ^ p * H)
              = (-1 : W →ₗ[R] W) ^ p * (((p : W →ₗ[R] W) * (1 + S)) * (-1 : W →ₗ[R] W) ^ p) * H := by
                simp only [mul_assoc]
            _ = (((-1 : W →ₗ[R] W) ^ p * (-1 : W →ₗ[R] W) ^ p) *
                  ((p : W →ₗ[R] W) * (1 + S))) * H := by
                rw [hcomm_neg1]; simp only [mul_assoc]
            _ = (p : W →ₗ[R] W) * ((1 + S) * H) := by rw [hsq, one_mul, mul_assoc]
        rw [mul_add, hleft, hSH, mul_sub, mul_one, hSpow]
        have hcomm_p :
            Δ₀ ^ (p - 1) * ((p : W →ₗ[R] W) * (-G) ^ (p - 1)) =
            (p : W →ₗ[R] W) * (Δ₀ ^ (p - 1) * (-G) ^ (p - 1)) := by
          rw [← mul_assoc, ← mul_assoc, hcomm_p_all]
        rw [hcomm_p, sub_add_cancel]
      refine ⟨((-1 : W →ₗ[R] W) ^ p * H + (p : W →ₗ[R] W) * (-G) ^ (p - 1)) x, ?_⟩
      have := LinearMap.congr_fun hp_id x
      simpa [natCast_apply_eq_smul] using this.symm
  have htor_k : ∀ k : ℕ, k ≤ p - 1 → ∀ q : W ⧸ LinearMap.range (Δ₀ ^ k), p • q = 0 := by
    intro k hk q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      change Submodule.Quotient.mk (p • x) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have hmem : p • x ∈ LinearMap.range (Δ₀ ^ (p - 1)) := by
        rw [hΔ₀_top, mem_pSubmodule_iff]
        exact ⟨x, rfl⟩
      rcases hmem with ⟨y, hy⟩
      refine ⟨(Δ₀ ^ (p - 1 - k)) y, ?_⟩
      change (Δ₀ ^ k * Δ₀ ^ (p - 1 - k)) y = p • x
      rw [← pow_add, Nat.add_sub_cancel' hk]
      exact hy
  refine ⟨hΔ₀_top, htor_k 1 (Nat.sub_pos_of_lt hp.out.one_lt), ?_⟩
  let _ : Module (ZMod p) (W ⧸ LinearMap.range Δ₀) :=
    zmodModuleOfTorsion p _ (htor_k 1 (Nat.sub_pos_of_lt hp.out.one_lt))
  let c : ℕ := Module.finrank (ZMod p) (W ⧸ LinearMap.range Δ₀)
  obtain ⟨hW_quot_fin, hW_quot_rank⟩ :=
    quot_pSubmodule_equiv_and_finrank (R := R) (p := p) hN (L := W)
  have hfin_k : ∀ k : ℕ, (hk : k ≤ p - 1) →
      @Module.finrank (ZMod p) (W ⧸ LinearMap.range (Δ₀ ^ k)) _ _
        (zmodModuleOfTorsion p _ (htor_k k hk)) = k * c := by
    intro k
    induction k with
    | zero =>
      intro hk
      let _ : Module (ZMod p) (W ⧸ LinearMap.range (Δ₀ ^ 0)) :=
        zmodModuleOfTorsion p _ (htor_k 0 hk)
      have htop : LinearMap.range (Δ₀ ^ 0) = ⊤ := by
        ext x
        simp only [pow_zero, LinearMap.mem_range, one_apply_eq_self, Submodule.mem_top, iff_true]
        exact ⟨x, rfl⟩
      have : Subsingleton (W ⧸ LinearMap.range (Δ₀ ^ 0)) := by
        rw [htop]
        infer_instance
      simp [Module.finrank_zero_of_subsingleton]
    | succ k ih =>
      intro hk
      have hk' : k ≤ p - 1 := Nat.le_of_succ_le hk
      let Q1 := W ⧸ LinearMap.range (Δ₀ ^ (k + 1))
      let Q0 := W ⧸ LinearMap.range (Δ₀ ^ k)
      let mQ1 : Module (ZMod p) Q1 := zmodModuleOfTorsion p Q1 (htor_k (k + 1) hk)
      let mQ0 : Module (ZMod p) Q0 := zmodModuleOfTorsion p Q0 (htor_k k hk')
      have hle : LinearMap.range (Δ₀ ^ (k + 1)) ≤ LinearMap.range (Δ₀ ^ k) := by
        rintro _ ⟨x, rfl⟩
        refine ⟨Δ₀ x, ?_⟩
        rw [pow_succ]; rfl
      let π_add : Q1 →+ Q0 :=
        QuotientAddGroup.lift (LinearMap.range (Δ₀ ^ (k + 1))).toAddSubgroup
          (Submodule.mkQ (LinearMap.range (Δ₀ ^ k))).toAddMonoidHom
          (fun x hx => (Submodule.Quotient.mk_eq_zero _).mpr (hle hx))
      let π : Q1 →ₗ[ZMod p] Q0 :=
        addMonoidHomToZModLinear p (htor_k (k + 1) hk) (htor_k k hk') π_add
      have hπ_surj : Function.Surjective π := by
        intro q
        induction q using QuotientAddGroup.induction_on with
        | H x => exact ⟨Submodule.Quotient.mk x, rfl⟩
      let ι_add : (W ⧸ LinearMap.range Δ₀) →+ LinearMap.ker π :=
        QuotientAddGroup.lift (LinearMap.range Δ₀).toAddSubgroup
          { toFun := fun x =>
              ⟨Submodule.Quotient.mk ((Δ₀ ^ k) x), by
                rw [LinearMap.mem_ker]
                change Submodule.Quotient.mk ((Δ₀ ^ k) x) = (0 : Q0)
                rw [Submodule.Quotient.mk_eq_zero]
                exact ⟨x, rfl⟩⟩
            map_zero' := by ext; simp
            map_add' := fun x y => by ext; simp [map_add] }
          (fun x hx => by
            rcases hx with ⟨y, rfl⟩
            apply Subtype.ext
            change Submodule.Quotient.mk ((Δ₀ ^ k) (Δ₀ y)) = (0 : Q1)
            rw [Submodule.Quotient.mk_eq_zero]
            refine ⟨y, ?_⟩
            rw [pow_succ]; rfl)
      have hι_bij : Function.Bijective ι_add := by
        constructor
        · intro q1 q2 hq
          induction q1 using QuotientAddGroup.induction_on with
          | H x1 =>
            induction q2 using QuotientAddGroup.induction_on with
            | H x2 =>
              have hmk : (Submodule.Quotient.mk ((Δ₀ ^ k) x1) : Q1) =
                  Submodule.Quotient.mk ((Δ₀ ^ k) x2) := congrArg Subtype.val hq
              have hdiff : (Δ₀ ^ k) (x1 - x2) ∈ LinearMap.range (Δ₀ ^ (k + 1)) := by
                rw [map_sub]
                exact (Submodule.Quotient.eq _).mp hmk
              rcases hdiff with ⟨y, hy⟩
              have hinj_k : Function.Injective (Δ₀ ^ k) := by
                clear hy hmk hq ih hk hk' Q1 Q0 mQ1 mQ0 hle π_add π hπ_surj ι_add
                induction k with
                | zero => exact Function.injective_id
                | succ n ihn =>
                  rw [pow_succ]
                  exact ihn.comp hΔ₀_inj
              have hxy : x1 - x2 = Δ₀ y := by
                apply hinj_k
                rw [← hy, pow_succ]; rfl
              exact (Submodule.Quotient.eq _).mpr ⟨y, hxy.symm⟩
        · rintro ⟨q, hq⟩
          induction q using QuotientAddGroup.induction_on with
          | H z =>
            have hz : z ∈ LinearMap.range (Δ₀ ^ k) :=
              (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hq)
            rcases hz with ⟨x, rfl⟩
            exact ⟨Submodule.Quotient.mk x, rfl⟩
      let eKer : (W ⧸ LinearMap.range Δ₀) ≃ₗ[ZMod p] LinearMap.ker π :=
        { toEquiv := (AddEquiv.ofBijective ι_add hι_bij).toEquiv
          map_add' := (AddEquiv.ofBijective ι_add hι_bij).map_add
          map_smul' := fun a q => by
            apply Subtype.ext
            exact map_nsmul
              (AddMonoidHom.comp (Submodule.subtype (LinearMap.ker π)).toAddMonoidHom ι_add)
              a.val q }
      have hQ1_fin : FiniteDimensional (ZMod p) Q1 := by
        have hle_p : pSubmodule R W p ≤ LinearMap.range (Δ₀ ^ (k + 1)) := by
          rw [← hΔ₀_top]
          rintro _ ⟨x, rfl⟩
          refine ⟨(Δ₀ ^ (p - 1 - (k + 1))) x, ?_⟩
          change (Δ₀ ^ (k + 1) * Δ₀ ^ (p - 1 - (k + 1))) x = (Δ₀ ^ (p - 1)) x
          rw [← pow_add, Nat.add_sub_cancel' hk]
        let _ : Module (ZMod p) (W ⧸ pSubmodule R W p) := zmodModuleOfTorsion p _ (fun q => by
          induction q using QuotientAddGroup.induction_on with
          | H x =>
            change Submodule.Quotient.mk (p • x) = 0
            rw [Submodule.Quotient.mk_eq_zero, mem_pSubmodule_iff]
            exact ⟨x, rfl⟩)
        let proj : (W ⧸ pSubmodule R W p) →ₗ[ZMod p] Q1 :=
          addMonoidHomToZModLinear p _ (htor_k (k + 1) hk)
            (QuotientAddGroup.lift (pSubmodule R W p).toAddSubgroup
              (Submodule.mkQ (LinearMap.range (Δ₀ ^ (k + 1)))).toAddMonoidHom
              (fun x hx => (Submodule.Quotient.mk_eq_zero _).mpr (hle_p hx)))
        have hproj_surj : Function.Surjective proj := by
          intro q
          induction q using QuotientAddGroup.induction_on with
          | H x => exact ⟨Submodule.Quotient.mk x, rfl⟩
        exact Module.Finite.of_surjective proj hproj_surj
      have hrn := LinearMap.finrank_range_add_finrank_ker π
      have hrange_top : LinearMap.range π = ⊤ := LinearMap.range_eq_top.mpr hπ_surj
      rw [hrange_top, finrank_top, ← eKer.finrank_eq] at hrn
      have ih_k := ih hk'
      change Module.finrank (ZMod p) Q0 = k * c at ih_k
      change Module.finrank (ZMod p) Q1 = (k + 1) * c
      rw [← hrn, ih_k]
      ring
  have h1 := hfin_k (p - 1) le_rfl
  let htor_pW : ∀ q : W ⧸ pSubmodule R W p, p • q = 0 := fun q => by
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      change Submodule.Quotient.mk (p • x) = 0
      rw [Submodule.Quotient.mk_eq_zero, mem_pSubmodule_iff]
      exact ⟨x, rfl⟩
  let mTop1 : Module (ZMod p) (W ⧸ LinearMap.range (Δ₀ ^ (p - 1))) :=
    zmodModuleOfTorsion p _ (htor_k (p - 1) le_rfl)
  let mTop2 : Module (ZMod p) (W ⧸ pSubmodule R W p) :=
    zmodModuleOfTorsion p _ htor_pW
  let e_top : (W ⧸ LinearMap.range (Δ₀ ^ (p - 1))) ≃+ (W ⧸ pSubmodule R W p) :=
    (Submodule.quotEquivOfEq _ _ hΔ₀_top).toAddEquiv
  let e_lin : (W ⧸ LinearMap.range (Δ₀ ^ (p - 1))) ≃ₗ[ZMod p] (W ⧸ pSubmodule R W p) :=
    addEquivToZModLinearEquiv p (htor_k (p - 1) le_rfl) htor_pW e_top
  have hfin_eq :
      Module.finrank (ZMod p) (W ⧸ LinearMap.range (Δ₀ ^ (p - 1))) =
      Module.finrank (ZMod p) (W ⧸ pSubmodule R W p) := e_lin.finrank_eq
  rw [← hW_quot_rank, ← hfin_eq, h1]

/-- Abstract PID module rank relation: for any finite free `R`-module `M` with an endomorphism `T`
satisfying `T ^ p = 1` and `range (1 - T) = ker (∑_{k < p} T^k)`, and any `ZMod p`-vector space `Y`
with an additive map `Ψ : ker (1 - T) →+ Y` whose kernel is `comap _ (range N_t)` and whose range is
a subspace `S ≤ Y`, there exists `c : ℕ` such that
`finrank R (ker N_t) = (p - 1) * c` and `finrank (ZMod p) S + c = finrank R (ker (1 - T))`. -/
lemma pid_cyclic_rank_relation
    {R : Type*} [CommRing R] [Algebra ℤ R]
    {p : ℕ} [hp : Fact p.Prime] {N : ℤ} [IsLocalization.Away N R] (hN : ¬ ((p : ℤ) ∣ N))
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]
    (T : M →ₗ[R] M) (hTp : T ^ p = 1)
    (hrange_Δ : LinearMap.range ((1 : M →ₗ[R] M) - T) = LinearMap.ker (∑ k ∈ Finset.range p, T ^ k))
    {Y : Type*} [AddCommGroup Y] [Module (ZMod p) Y]
    (S : Submodule (ZMod p) Y)
    (Ψ : LinearMap.ker ((1 : M →ₗ[R] M) - T) →+ Y)
    (hΨ_ker : ∀ x, Ψ x = 0 ↔ x.1 ∈ LinearMap.range (∑ k ∈ Finset.range p, T ^ k))
    (hΨ_range : Set.range Ψ = (S : Set Y)) :
    ∃ c : ℕ,
      Module.finrank R (LinearMap.ker (∑ k ∈ Finset.range p, T ^ k)) = (p - 1) * c ∧
      Module.finrank (ZMod p) S + c = Module.finrank R (LinearMap.ker ((1 : M →ₗ[R] M) - T)) := by
  let Δ : M →ₗ[R] M := 1 - T
  let N_t : M →ₗ[R] M := ∑ k ∈ Finset.range p, T ^ k
  let M_fix : Submodule R M := LinearMap.ker Δ
  let M_0 : Submodule R M := LinearMap.ker N_t
  let N_M : Submodule R M_fix := Submodule.comap M_fix.subtype (LinearMap.range N_t)
  have hrange_Δ' : LinearMap.range Δ = M_0 := hrange_Δ
  have hN0 : N ≠ 0 := ne_zero_of_not_dvd p N hN
  have : IsPrincipalIdealRing R := isPrincipalIdealRing_of_isLocalization_away N
  have : IsDomain R := isDomain_of_isLocalization_away N hN0
  have : CharZero R := charZero_of_isLocalization_away N hN0
  have : Module.Finite R M_fix := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian M_fix)
  have : Module.Free R M_fix := Module.free_of_finite_type_torsion_free'
  have : Module.Finite R M_0 := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian M_0)
  have : Module.Free R M_0 := Module.free_of_finite_type_torsion_free'
  have hT_N : T * N_t = N_t := by
    change T * (∑ k ∈ Finset.range p, T ^ k) = ∑ k ∈ Finset.range p, T ^ k
    rw [Finset.mul_sum]
    have hshift : (∑ k ∈ Finset.range p, T * T ^ k) = ∑ k ∈ Finset.range p, T ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ => by rw [pow_succ']
    rw [hshift]
    have h1 := Finset.sum_range_succ' (fun k => T ^ k) p
    have h2 := Finset.sum_range_succ (fun k => T ^ k) p
    rw [pow_zero] at h1
    rw [hTp] at h2
    exact add_right_cancel (by rw [← h1, h2])
  have hN_T : N_t * T = N_t := by
    have hcomm : N_t * T = T * N_t := by
      change (∑ k ∈ Finset.range p, T ^ k) * T = T * (∑ k ∈ Finset.range p, T ^ k)
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [← pow_succ, ← pow_succ']
    rw [hcomm, hT_N]
  have hΔ_N : Δ * N_t = 0 := by
    change (1 - T) * N_t = 0
    rw [sub_mul, one_mul, hT_N, sub_self]
  have hN_on_fix : ∀ x ∈ M_fix, N_t x = p • x := by
    intro x hx
    have hTx : T x = x := (sub_eq_zero.mp (LinearMap.mem_ker.mp hx)).symm
    have hTk : ∀ k : ℕ, (T ^ k) x = x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ']; change T ((T ^ k) x) = x; rw [ih, hTx]
    change (∑ k ∈ Finset.range p, T ^ k) x = p • x
    rw [LinearMap.sum_apply]
    simp_rw [hTk]
    rw [Finset.sum_const, Finset.card_range]
  have hdisj : M_fix ⊓ M_0 = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx1, hx0⟩
    rw [Submodule.mem_bot]
    have hpx : p • x = 0 := by rw [← hN_on_fix x hx1]; exact LinearMap.mem_ker.mp hx0
    have hpxR : (p : R) • x = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact hpx
    have hp0 : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    exact (smul_eq_zero.mp hpxR).resolve_left hp0
  have hΔ_M0 : ∀ x ∈ M_0, Δ x ∈ M_0 := fun x _ => by rw [← hrange_Δ']; exact ⟨x, rfl⟩
  let Δ₀ : M_0 →ₗ[R] M_0 := Δ.restrict hΔ_M0
  have hΔ₀_inj : Function.Injective Δ₀ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨x, hx0⟩ hker
    rw [Submodule.mem_bot]
    have hx1 : x ∈ M_fix := by
      rw [LinearMap.mem_ker]
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hker)
    have hxbot : x ∈ (⊥ : Submodule R M) := hdisj ▸ ⟨hx1, hx0⟩
    exact Subtype.ext ((Submodule.mem_bot R).mp hxbot)
  have hsum_zero : (∑ k ∈ Finset.range p, ((1 : M_0 →ₗ[R] M_0) - Δ₀) ^ k) = 0 := by
    ext ⟨x, hx⟩
    have hpow : ∀ k : ℕ, ((((1 : M_0 →ₗ[R] M_0) - Δ₀) ^ k) ⟨x, hx⟩ : M) = (T ^ k) x := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ']
        change (((1 : M_0 →ₗ[R] M_0) - Δ₀) ((((1 : M_0 →ₗ[R] M_0) - Δ₀) ^ k) ⟨x, hx⟩) : M) =
          T ((T ^ k) x)
        have hstep : ∀ y : M_0, (((1 : M_0 →ₗ[R] M_0) - Δ₀) y : M) = T y.1 := by
          intro y
          change y.1 - (y.1 - T y.1) = T y.1
          abel
        rw [hstep, ih]
    change ((∑ k ∈ Finset.range p, ((1 : M_0 →ₗ[R] M_0) - Δ₀) ^ k) ⟨x, hx⟩ : M) = 0
    rw [LinearMap.sum_apply, Submodule.coe_sum]
    simp_rw [hpow]
    have hx0 : N_t x = 0 := LinearMap.mem_ker.mp hx
    simpa [N_t, LinearMap.sum_apply] using hx0
  obtain ⟨_, htorΔ, hb_eq⟩ :=
    finrank_eq_pred_mul_quot_of_cyclotomic_zero (p := p) hN Δ₀ hΔ₀_inj hsum_zero
  let mΔ : Module (ZMod p) (M_0 ⧸ LinearMap.range Δ₀) := zmodModuleOfTorsion p _ htorΔ
  let c : ℕ := Module.finrank (ZMod p) (M_0 ⧸ LinearMap.range Δ₀)
  have hN_in_fix : ∀ x : M, N_t x ∈ M_fix := fun x => by
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun hΔ_N x
  have hp_le_NM : pSubmodule R M_fix p ≤ N_M := by
    intro y hy
    rcases (mem_pSubmodule_iff p y).mp hy with ⟨z, rfl⟩
    change p • z.1 ∈ LinearMap.range N_t
    exact ⟨z.1, hN_on_fix z.1 z.2⟩
  have htor_fix_p : ∀ q : M_fix ⧸ pSubmodule R M_fix p, p • q = 0 := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      change Submodule.Quotient.mk (p • x) = 0
      rw [Submodule.Quotient.mk_eq_zero, mem_pSubmodule_iff]
      exact ⟨x, rfl⟩
  have htor_NM : ∀ q : M_fix ⧸ N_M, p • q = 0 := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      change Submodule.Quotient.mk (p • x) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact hp_le_NM ((mem_pSubmodule_iff p _).mpr ⟨x, rfl⟩)
  refine ⟨c, hb_eq, ?_⟩
  let mFixP : Module (ZMod p) (M_fix ⧸ pSubmodule R M_fix p) :=
    zmodModuleOfTorsion p _ htor_fix_p
  let mFixNM : Module (ZMod p) (M_fix ⧸ N_M) := zmodModuleOfTorsion p _ htor_NM
  obtain ⟨hMfix_quot_fin, hMfix_quot_rank⟩ :=
    quot_pSubmodule_equiv_and_finrank (R := R) (p := p) hN (L := M_fix)
  let qProj : (M_fix ⧸ pSubmodule R M_fix p) →ₗ[ZMod p] (M_fix ⧸ N_M) :=
    addMonoidHomToZModLinear p htor_fix_p htor_NM
      (QuotientAddGroup.lift (pSubmodule R M_fix p).toAddSubgroup
        (Submodule.mkQ N_M).toAddMonoidHom
        (fun x hx => (Submodule.Quotient.mk_eq_zero N_M).mpr (hp_le_NM hx)))
  have hqProj_surj : Function.Surjective qProj := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H x => exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hΔ_mem : ∀ x : M, Δ x ∈ M_0 := fun x => by rw [← hrange_Δ']; exact ⟨x, rfl⟩
  let mapΔ_add : (M ⧸ (M_fix ⊔ M_0)) →+ (M_0 ⧸ LinearMap.range Δ₀) :=
    QuotientAddGroup.lift (M_fix ⊔ M_0).toAddSubgroup
      { toFun := fun x => Submodule.Quotient.mk ⟨Δ x, hΔ_mem x⟩
        map_zero' := by
          change Submodule.Quotient.mk (⟨Δ 0, hΔ_mem 0⟩ : M_0) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨0, ?_⟩
          apply Subtype.ext
          simp
        map_add' := fun x y => by
          change Submodule.Quotient.mk (⟨Δ (x + y), hΔ_mem (x + y)⟩ : M_0) =
            Submodule.Quotient.mk (⟨Δ x, hΔ_mem x⟩ : M_0) +
              Submodule.Quotient.mk (⟨Δ y, hΔ_mem y⟩ : M_0)
          rw [← Submodule.Quotient.mk_add]
          congr 1
          apply Subtype.ext
          exact map_add Δ x y }
      (fun x hx => by
        rcases Submodule.mem_sup.mp hx with ⟨x1, hx1, x0, hx0, rfl⟩
        change Submodule.Quotient.mk (⟨Δ (x1 + x0), hΔ_mem (x1 + x0)⟩ : M_0) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨⟨x0, hx0⟩, ?_⟩
        apply Subtype.ext
        change Δ x0 = Δ (x1 + x0)
        rw [map_add, LinearMap.mem_ker.mp hx1, zero_add])
  have hmapΔ_bij : Function.Bijective mapΔ_add := by
    constructor
    · intro q1 q2 hq
      induction q1 using Submodule.Quotient.induction_on with
      | H x1 =>
        induction q2 using Submodule.Quotient.induction_on with
        | H x2 =>
          have hmem : (⟨Δ (x1 - x2), hΔ_mem (x1 - x2)⟩ : M_0) ∈ LinearMap.range Δ₀ := by
            have h1 : Submodule.Quotient.mk (⟨Δ x1, hΔ_mem x1⟩ : M_0) =
                Submodule.Quotient.mk ⟨Δ x2, hΔ_mem x2⟩ := hq
            have h2 := (Submodule.Quotient.eq _).mp h1
            have hsub : (⟨Δ x1, hΔ_mem x1⟩ : M_0) - ⟨Δ x2, hΔ_mem x2⟩ =
                ⟨Δ (x1 - x2), hΔ_mem (x1 - x2)⟩ := Subtype.ext (map_sub Δ x1 x2).symm
            rw [← hsub]
            exact h2
          rcases hmem with ⟨⟨z, hz0⟩, hz⟩
          have hΔeq : Δ (x1 - x2 - z) = 0 := by
            have h1 : Δ z = Δ (x1 - x2) := congrArg Subtype.val hz
            rw [map_sub, h1, sub_self]
          have hdiff : x1 - x2 = (x1 - x2 - z) + z := by abel
          rw [Submodule.Quotient.eq, hdiff]
          exact Submodule.add_mem_sup (LinearMap.mem_ker.mpr hΔeq) hz0
    · intro q
      induction q using Submodule.Quotient.induction_on with
      | H y =>
        have hy_rng : y.1 ∈ LinearMap.range Δ := by rw [hrange_Δ']; exact y.2
        rcases hy_rng with ⟨x, hx⟩
        refine ⟨Submodule.Quotient.mk x, ?_⟩
        change Submodule.Quotient.mk (⟨Δ x, hΔ_mem x⟩ : M_0) = Submodule.Quotient.mk y
        congr 1
        exact Subtype.ext hx
  let mapN_add : (M ⧸ (M_fix ⊔ M_0)) →+ LinearMap.ker qProj :=
    QuotientAddGroup.lift (M_fix ⊔ M_0).toAddSubgroup
      { toFun := fun x =>
          ⟨Submodule.Quotient.mk ⟨N_t x, hN_in_fix x⟩, by
            rw [LinearMap.mem_ker]
            change Submodule.Quotient.mk (⟨N_t x, hN_in_fix x⟩ : M_fix) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact ⟨x, rfl⟩⟩
        map_zero' := by
          apply Subtype.ext
          change Submodule.Quotient.mk (⟨N_t 0, hN_in_fix 0⟩ : M_fix) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          have h0 : (⟨N_t 0, hN_in_fix 0⟩ : M_fix) = 0 := Subtype.ext (map_zero N_t)
          rw [h0]
          exact Submodule.zero_mem _
        map_add' := fun x y => by
          apply Subtype.ext
          change Submodule.Quotient.mk (⟨N_t (x + y), hN_in_fix (x + y)⟩ : M_fix) =
            Submodule.Quotient.mk (⟨N_t x, hN_in_fix x⟩ : M_fix) +
              Submodule.Quotient.mk (⟨N_t y, hN_in_fix y⟩ : M_fix)
          rw [← Submodule.Quotient.mk_add]
          congr 1
          exact Subtype.ext (map_add N_t x y) }
      (fun x hx => by
        rcases Submodule.mem_sup.mp hx with ⟨x1, hx1, x0, hx0, rfl⟩
        apply Subtype.ext
        change Submodule.Quotient.mk (⟨N_t (x1 + x0), hN_in_fix (x1 + x0)⟩ : M_fix) = 0
        rw [Submodule.Quotient.mk_eq_zero, mem_pSubmodule_iff]
        refine ⟨⟨x1, hx1⟩, ?_⟩
        apply Subtype.ext
        change p • x1 = N_t (x1 + x0)
        rw [map_add, hN_on_fix x1 hx1, LinearMap.mem_ker.mp hx0, add_zero])
  have hmapN_bij : Function.Bijective mapN_add := by
    constructor
    · intro q1 q2 hq
      induction q1 using Submodule.Quotient.induction_on with
      | H x1 =>
        induction q2 using Submodule.Quotient.induction_on with
        | H x2 =>
          have hmk : (Submodule.Quotient.mk (⟨N_t x1, hN_in_fix x1⟩ : M_fix) :
              M_fix ⧸ pSubmodule R M_fix p) =
              Submodule.Quotient.mk ⟨N_t x2, hN_in_fix x2⟩ := congrArg Subtype.val hq
          have hmem := (Submodule.Quotient.eq _).mp hmk
          rcases (mem_pSubmodule_iff p _).mp hmem with ⟨⟨z, hz1⟩, hz⟩
          have hNz : N_t (x1 - x2 - z) = 0 := by
            have h1 : p • z = N_t x1 - N_t x2 := congrArg Subtype.val hz
            rw [map_sub, map_sub, hN_on_fix z hz1, h1, sub_self]
          have hdiff : x1 - x2 = z + (x1 - x2 - z) := by abel
          rw [Submodule.Quotient.eq, hdiff]
          exact Submodule.add_mem_sup hz1 (LinearMap.mem_ker.mpr hNz)
    · rintro ⟨q, hq⟩
      induction q using Submodule.Quotient.induction_on with
      | H y =>
        have hy : y ∈ N_M := (Submodule.Quotient.mk_eq_zero N_M).mp (LinearMap.mem_ker.mp hq)
        rcases hy with ⟨x, hx⟩
        refine ⟨Submodule.Quotient.mk x, ?_⟩
        apply Subtype.ext
        change Submodule.Quotient.mk (⟨N_t x, hN_in_fix x⟩ : M_fix) = Submodule.Quotient.mk y
        congr 1
        exact Subtype.ext hx
  let eKerQ : (M_0 ⧸ LinearMap.range Δ₀) ≃ₗ[ZMod p] LinearMap.ker qProj :=
    let eAdd := (AddEquiv.ofBijective mapΔ_add hmapΔ_bij).symm.trans
      (AddEquiv.ofBijective mapN_add hmapN_bij)
    { toEquiv := eAdd.toEquiv
      map_add' := eAdd.map_add
      map_smul' := fun a q => by
        apply Subtype.ext
        exact map_nsmul (AddMonoidHom.comp (Submodule.subtype (LinearMap.ker qProj)).toAddMonoidHom
          eAdd.toAddMonoidHom) a.val q }
  let Ψ_quot : (M_fix ⧸ N_M) →+ S :=
    QuotientAddGroup.lift N_M.toAddSubgroup
      { toFun := fun x => ⟨Ψ x, by
          have : Ψ x ∈ Set.range Ψ := ⟨x, rfl⟩
          rw [hΨ_range] at this
          exact this⟩
        map_zero' := Subtype.ext (map_zero Ψ)
        map_add' := fun x y => Subtype.ext (map_add Ψ x y) }
      (fun x hx => Subtype.ext ((hΨ_ker x).mpr hx))
  have hΨ_bij : Function.Bijective Ψ_quot := by
    constructor
    · intro q1 q2 hq
      induction q1 using Submodule.Quotient.induction_on with
      | H x1 =>
        induction q2 using Submodule.Quotient.induction_on with
        | H x2 =>
          have hdiff : Ψ (x1 - x2) = 0 := by
            rw [map_sub]
            exact sub_eq_zero.mpr (congrArg Subtype.val hq)
          exact (Submodule.Quotient.eq N_M).mpr ((hΨ_ker (x1 - x2)).mp hdiff)
    · rintro ⟨w, hw⟩
      have hw' : w ∈ Set.range Ψ := by rw [hΨ_range]; exact hw
      rcases hw' with ⟨x, rfl⟩
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  let eFix : (M_fix ⧸ N_M) ≃ₗ[ZMod p] S :=
    let eAdd := AddEquiv.ofBijective Ψ_quot hΨ_bij
    { toEquiv := eAdd.toEquiv
      map_add' := eAdd.map_add
      map_smul' := fun a q => by
        change eAdd (a.val • q) = a • eAdd q
        rw [map_nsmul]
        apply Subtype.ext
        change a.val • (eAdd q : Y) = a • (eAdd q : Y)
        rw [← Nat.cast_smul_eq_nsmul (ZMod p) a.val, ZMod.natCast_zmod_val] }
  have hrn := LinearMap.finrank_range_add_finrank_ker qProj
  rw [LinearMap.range_eq_top.mpr hqProj_surj, finrank_top, ← eKerQ.finrank_eq] at hrn
  rw [← eFix.finrank_eq, hrn, hMfix_quot_rank]

/-- For a submodule `L` of `V → R` (`IsLocalization.Away N R`, `N ≠ 0`), its rational span
in `V → ℚ` has `finrank ℚ = finrank R L`. -/
lemma finrank_ratSpan_eq_finrank
    {V : Type*} [Fintype V] [DecidableEq V]
    {R : Type*} [CommRing R] [Algebra ℤ R] {N : ℤ} [IsLocalization.Away N R] (hN0 : N ≠ 0)
    (L : Submodule R (V → R)) :
    let φ := awayHomRat (R := R) N hN0
    let L_Q : Submodule ℚ (V → ℚ) :=
      Submodule.span ℚ (Set.range (fun x : L => fun v : V => φ (x.1 v)))
    Module.finrank ℚ L_Q = Module.finrank R L := by
  intro φ L_Q
  have : IsPrincipalIdealRing R := isPrincipalIdealRing_of_isLocalization_away N
  have : IsDomain R := isDomain_of_isLocalization_away N hN0
  have : Module.Finite R L := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L)
  have : Module.Free R L := Module.free_of_finite_type_torsion_free'
  let n := Module.finrank R L
  let b : Module.Basis (Fin n) R L := Module.finBasis R L
  let v_Q : Fin n → L_Q := fun i =>
    ⟨fun v => φ ((b i).1 v), Submodule.subset_span ⟨b i, rfl⟩⟩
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
  have hv_li : LinearIndependent ℚ v_Q := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let D : ℕ := ∏ j : Fin n, (g j).den
    have hD_pos : 0 < D := Finset.prod_pos fun j _ => (g j).pos
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hmul_int : ∀ j : Fin n, ∃ z : ℤ, (D : ℚ) * g j = (z : ℚ) := by
      intro j
      have hdvd : (g j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      rcases hdvd with ⟨k, hk⟩
      refine ⟨(k : ℤ) * (g j).num, ?_⟩
      have hrat : (g j) * ((g j).den : ℚ) = ((g j).num : ℚ) := Rat.mul_den_eq_num (g j)
      calc
        (D : ℚ) * g j = (k : ℚ) * ((g j).den : ℚ) * g j := by rw [hk]; push_cast; ring
        _ = (k : ℚ) * (g j * ((g j).den : ℚ)) := by ring
        _ = (k : ℚ) * ((g j).num : ℚ) := by rw [hrat]
        _ = (((k : ℤ) * (g j).num : ℤ) : ℚ) := by push_cast; ring
    choose z hz using hmul_int
    have hsum0 : ∑ j : Fin n, ((z j : ℤ) : R) • b j = 0 := by
      apply Subtype.ext
      funext u
      apply awayHomRat_injective (R := R) N hN0
      have hzero : φ ((0 : L).1 u) = 0 := by simp
      rw [hzero]
      have hgu : (∑ j : Fin n, g j • (v_Q j).1) u = 0 := by
        have := congrArg (fun x : L_Q => x.1 u) hg
        simpa [Finset.sum_apply] using this
      have hDu : (D : ℚ) * (∑ j : Fin n, g j • (v_Q j).1) u = 0 := by rw [hgu, mul_zero]
      rw [Finset.sum_apply, Finset.mul_sum] at hDu
      calc
        φ ((∑ j : Fin n, ((z j : ℤ) : R) • b j).1 u)
          = ∑ j : Fin n, (z j : ℚ) * φ ((b j).1 u) := by
            rw [Submodule.coe_sum, Finset.sum_apply, map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            change φ (((z j : ℤ) : R) * (b j).1 u) = _
            rw [map_mul]
            have hcast : φ ((z j : ℤ) : R) = (z j : ℚ) := by
              have : ((z j : ℤ) : R) = algebraMap ℤ R (z j) := by simp
              rw [this, awayHomRat_algebraMap]
            rw [hcast]
        _ = ∑ j : Fin n, (D : ℚ) * (g j • (v_Q j).1) u := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Pi.smul_apply, smul_eq_mul, v_Q, ← mul_assoc, hz j]
        _ = 0 := hDu
    have hz0 : ((z i : ℤ) : R) = 0 := by
      have hrepr := congrArg (fun x : L => b.repr x i) hsum0
      rw [hrepr_sum (fun j => ((z j : ℤ) : R)) i, map_zero, zero_apply] at hrepr
      exact hrepr
    have hzi : (z i : ℚ) = 0 := by
      have := congrArg φ hz0
      have hcast : φ ((z i : ℤ) : R) = (z i : ℚ) := by
        have : ((z i : ℤ) : R) = algebraMap ℤ R (z i) := by simp
        rw [this, awayHomRat_algebraMap]
      rw [hcast, map_zero] at this
      exact this
    have hDgi : (D : ℚ) * g i = 0 := (hz i).trans hzi
    exact (mul_eq_zero.mp hDgi).resolve_left hD_ne
  have hv_span : ⊤ ≤ Submodule.span ℚ (Set.range v_Q) := by
    intro y _
    have hy : y.1 ∈ L_Q := y.2
    have hmem : ∀ w : V → ℚ, w ∈ L_Q →
        ∃ c : Fin n → ℚ, w = ∑ i : Fin n, c i • (v_Q i).1 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨x, rfl⟩
        refine ⟨fun i => φ (b.repr x i), ?_⟩
        funext u
        change φ (x.1 u) = (∑ i : Fin n, φ (b.repr x i) • (v_Q i).1) u
        have hx : x = ∑ i : Fin n, b.repr x i • b i := (b.sum_repr x).symm
        conv_lhs => rw [hx]
        rw [Submodule.coe_sum, Finset.sum_apply, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        change φ (b.repr x i * (b i).1 u) = φ (b.repr x i) * φ ((b i).1 u)
        exact map_mul φ _ _
      · exact ⟨0, by simp⟩
      · rintro w1 w2 _ _ ⟨c1, rfl⟩ ⟨c2, rfl⟩
        refine ⟨c1 + c2, ?_⟩
        simp [add_smul, Finset.sum_add_distrib]
      · rintro a w1 _ ⟨c1, rfl⟩
        refine ⟨a • c1, ?_⟩
        simp [Finset.smul_sum, mul_smul]
    rcases hmem y.1 hy with ⟨c, hc⟩
    have hy_eq : y = ∑ i : Fin n, c i • v_Q i := by
      apply Subtype.ext
      simpa [Submodule.coe_sum] using hc
    rw [hy_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bQ : Module.Basis (Fin n) ℚ L_Q := Module.Basis.mk hv_li hv_span
  rw [Module.finrank_eq_card_basis bQ, Fintype.card_fin]

/-- General Trace–Rank Identity for any `CommRing R` with `[Algebra ℤ R]` and `[IsLocalization.Away N R]`. -/
theorem trace_perm_mul_idempotent_eq_finrank_away
    {V : Type*} [Fintype V] [DecidableEq V]
    {R : Type*} [CommRing R] [Algebra ℤ R]
    {p : ℕ} [hp : Fact p.Prime] {N : ℤ} [IsLocalization.Away N R] (hN : ¬ ((p : ℤ) ∣ N))
    (t : Equiv.Perm V) (ht : t ^ p = 1)
    (E : Matrix V V R)
    (hE_idem : E * E = E)
    (hE_comm : permMatrix R t * E = E * permMatrix R t) :
    Matrix.trace (permMatrix ℚ t * E.map (awayHomRat (R := R) N (ne_zero_of_not_dvd p N hN))) =
      (Module.finrank (ZMod p)
        (LinearMap.range ((E.map (awayHomZMod (R := R) p N hN)).submatrix
          (Subtype.val : { v : V // t v = v } → V)
          (Subtype.val : { v : V // t v = v } → V)).mulVecLin) : ℚ) := by
  have hN0 : N ≠ 0 := ne_zero_of_not_dvd p N hN
  have : IsPrincipalIdealRing R := isPrincipalIdealRing_of_isLocalization_away N
  have : IsDomain R := isDomain_of_isLocalization_away N hN0
  have : CharZero R := charZero_of_isLocalization_away N hN0
  let φQ := awayHomRat (R := R) N hN0
  let φp := awayHomZMod (R := R) p N hN
  let E_Q : Matrix V V ℚ := E.map φQ
  let E_p : Matrix V V (ZMod p) := E.map φp
  let E_p_Fix : Matrix { v : V // t v = v } { v : V // t v = v } (ZMod p) :=
    E_p.submatrix Subtype.val Subtype.val
  have hE_Q_idem : E_Q * E_Q = E_Q := by
    simpa [E_Q, Matrix.map_mul] using congrArg (Matrix.map · φQ) hE_idem
  have hE_Q_comm : permMatrix ℚ t * E_Q = E_Q * permMatrix ℚ t := by
    simpa [E_Q, Matrix.map_mul, permMatrix_map] using congrArg (Matrix.map · φQ) hE_comm
  let M : Submodule R (V → R) := LinearMap.range E.mulVecLin
  have : Module.Finite R M := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian M)
  have : Module.Free R M := Module.free_of_finite_type_torsion_free'
  have hTM : ∀ x ∈ M, (permMatrix R t).mulVecLin x ∈ M := by
    rintro _ ⟨v, rfl⟩
    refine ⟨(permMatrix R t).mulVecLin v, ?_⟩
    change E *ᵥ (permMatrix R t *ᵥ v) = permMatrix R t *ᵥ (E *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hE_comm]
  let T : M →ₗ[R] M := (permMatrix R t).mulVecLin.restrict hTM
  have hT_pow : ∀ k : ℕ, ∀ x : M, ((T ^ k) x : V → R) = (permMatrix R (t ^ k)) *ᵥ (x : V → R) := by
    intro k x
    induction k with
    | zero => simp [permMatrix_one]
    | succ k ih =>
      rw [pow_succ']
      change permMatrix R t *ᵥ ((T ^ k) x : V → R) = _
      rw [ih, Matrix.mulVec_mulVec, ← permMatrix_mul, ← pow_succ']
  have hTp : T ^ p = 1 := by
    ext x v
    change ((T ^ p) x : V → R) v = (x : V → R) v
    rw [hT_pow p x, ht, permMatrix_one, Matrix.one_mulVec]
  let Δ : M →ₗ[R] M := 1 - T
  let N_t : M →ₗ[R] M := ∑ k ∈ Finset.range p, T ^ k
  let M_fix : Submodule R M := LinearMap.ker Δ
  let M_0 : Submodule R M := LinearMap.ker N_t
  let N_M : Submodule R M_fix := Submodule.comap M_fix.subtype (LinearMap.range N_t)
  have hrange_Δ : LinearMap.range Δ = M_0 := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      funext v
      have hN_apply : ∀ y : M, (N_t y : V → R) v = ∑ k ∈ Finset.range p, y.1 ((t⁻¹ ^ k) v) := by
        intro y
        change ((∑ k ∈ Finset.range p, T ^ k) y : V → R) v = _
        rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hT_pow k y, permMatrix_mulVec, inv_pow]
      change (N_t (Δ x) : V → R) v = 0
      rw [hN_apply (Δ x)]
      have hΔ_val : ∀ u : V, (Δ x : V → R) u = x.1 u - x.1 (t⁻¹ u) := fun u => by
        change x.1 u - (permMatrix R t *ᵥ x.1) u = _
        rw [permMatrix_mulVec]
      simp_rw [hΔ_val]
      rw [Finset.sum_sub_distrib]
      have hshift :
          (∑ k ∈ Finset.range p, x.1 (t⁻¹ ((t⁻¹ ^ k) v))) =
            ∑ k ∈ Finset.range p, x.1 ((t⁻¹ ^ (k + 1)) v) :=
        Finset.sum_congr rfl fun k _ => by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hshift]
      have hs1 := Finset.sum_range_succ' (fun k => x.1 ((t⁻¹ ^ k) v)) p
      have hs2 := Finset.sum_range_succ (fun k => x.1 ((t⁻¹ ^ k) v)) p
      have htp_inv : t⁻¹ ^ p = 1 := by rw [inv_pow, ht, inv_one]
      rw [pow_zero] at hs1
      rw [htp_inv] at hs2
      have h3 : (∑ k ∈ Finset.range p, x.1 ((t⁻¹ ^ k) v)) + x.1 v =
          (∑ k ∈ Finset.range p, x.1 ((t⁻¹ ^ (k + 1)) v)) + x.1 v := by
        simpa using hs2.symm.trans hs1
      exact sub_eq_zero.mpr (add_right_cancel h3)
    · intro x hx
      have hNx : (∑ k ∈ Finset.range p, (permMatrix R t ^ k) *ᵥ (x : V → R)) = 0 := by
        have h0 : (N_t x : V → R) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
        have h1 : (N_t x : V → R) = ∑ k ∈ Finset.range p, (permMatrix R t ^ k) *ᵥ (x : V → R) := by
          change ((∑ k ∈ Finset.range p, T ^ k) x : V → R) = _
          rw [LinearMap.sum_apply, Submodule.coe_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hT_pow k x, permMatrix_pow]
        rw [← h1, h0]
      obtain ⟨y, hy⟩ := exists_sub_permMatrix_of_norm_zero (p := p) t ht x.1 hNx
      let Ey : M := ⟨E *ᵥ y, ⟨y, rfl⟩⟩
      refine ⟨Ey, ?_⟩
      apply Subtype.ext
      change (E *ᵥ y) - permMatrix R t *ᵥ (E *ᵥ y) = x.1
      rcases x.2 with ⟨v, hv⟩
      have hEx : E *ᵥ x.1 = x.1 := by
        rw [← hv]
        change E *ᵥ (E *ᵥ v) = E *ᵥ v
        rw [Matrix.mulVec_mulVec, hE_idem]
      calc
        E *ᵥ y - permMatrix R t *ᵥ (E *ᵥ y)
          = E *ᵥ y - E *ᵥ (permMatrix R t *ᵥ y) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hE_comm]
        _ = E *ᵥ (y - permMatrix R t *ᵥ y) := (Matrix.mulVec_sub _ _ _).symm
        _ = E *ᵥ x.1 := by rw [← hy]
        _ = x.1 := hEx
  let Ψ : M_fix →+ ({ v : V // t v = v } → ZMod p) :=
    { toFun := fun x v => φp (x.1.1 v.1)
      map_zero' := by ext v; simp
      map_add' := fun x y => by ext v; simp }
  have hΨ_ker : ∀ x : M_fix, Ψ x = 0 ↔ x.1 ∈ LinearMap.range N_t := by
    intro x
    constructor
    · intro hx
      have hfix_div : ∀ v : V, t v = v → ∃ r : R, x.1.1 v = ((p : ℤ) : R) * r := by
        intro v hv
        have h0 : φp (x.1.1 v) = 0 := congrFun hx ⟨v, hv⟩
        exact (awayHomZMod_eq_zero_iff p N hN (x.1.1 v)).mp h0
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
      let rep : V → V := fun v => Quotient.out (Quotient.mk s v)
      have hrep_rel : ∀ v : V, s.r (rep v) v := fun v =>
        Quotient.exact (Quotient.out_eq (Quotient.mk s v))
      have hrep_t : ∀ v : V, rep (t v) = rep v := by
        intro v
        have hmk : Quotient.mk s (t v) = Quotient.mk s v :=
          Quotient.sound (s.symm ⟨1, hp.out.one_lt, by simp⟩)
        simp [rep, hmk]
      have hrep_pow : ∀ (k : ℕ) (v : V), rep ((t ^ k) v) = rep v := by
        intro k v
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hrep_t, ih]
      have hx_inv : ∀ v : V, x.1.1 (t v) = x.1.1 v := by
        intro v
        have hTx : T x.1 = x.1 := (sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)).symm
        have h1 : x.1.1 (t⁻¹ (t v)) = x.1.1 (t v) := by
          have := congrArg (fun z : M => z.1 (t v)) hTx
          simpa [T, permMatrix_mulVec] using this
        simpa using h1.symm
      have hx_pow : ∀ (k : ℕ) (v : V), x.1.1 ((t ^ k) v) = x.1.1 v := by
        intro k v
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hx_inv, ih]
      let y : V → R := fun v =>
        if hv : t v = v then Classical.choose (hfix_div v hv)
        else if v = rep v then x.1.1 v else 0
      have hNy : (∑ k ∈ Finset.range p, (permMatrix R t ^ k) *ᵥ y) = x.1.1 := by
        funext v
        rw [Finset.sum_apply]
        have hstep : ∀ k : ℕ, ((permMatrix R t ^ k) *ᵥ y) v = y ((t⁻¹ ^ k) v) := by
          intro k
          rw [← permMatrix_pow, permMatrix_mulVec, inv_pow]
        simp_rw [hstep]
        by_cases hv : t v = v
        · have htv : ∀ k : ℕ, (t⁻¹ ^ k) v = v := by
            have htinv : t⁻¹ v = v := by
              have := congrArg (fun u => t⁻¹ u) hv; simpa using this.symm
            intro k
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, htinv]
          simp_rw [htv]
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hc := Classical.choose_spec (hfix_div v hv)
          simp only [y, hv, ↓reduceDIte]
          simpa using hc.symm
        · rcases hrep_rel v with ⟨k0, hk0, htk0⟩
          have htinv_k0 : (t⁻¹ ^ k0) v = rep v := by
            conv_lhs => rw [← htk0]
            rw [inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel]; simp
          have hrep_ne : t (rep v) ≠ rep v := by
            intro hfix
            apply hv
            rw [← htk0]
            have hcomm : t * (t ^ k0) = (t ^ k0) * t := by rw [← pow_succ', ← pow_succ]
            rw [← Equiv.Perm.mul_apply, hcomm, Equiv.Perm.mul_apply, hfix]
          have hrep_idem : rep (rep v) = rep v := by
            rw [← hrep_pow k0 (rep v), htk0]
          rw [Finset.sum_eq_single k0]
          · simp only [htinv_k0, y, hrep_ne, ↓reduceDIte, hrep_idem, ↓reduceIte]
            conv_rhs => rw [← htk0, hx_pow]
          · intro k hk hkne
            rw [Finset.mem_range] at hk
            have hk_ne_fix : t ((t⁻¹ ^ k) v) ≠ (t⁻¹ ^ k) v := by
              intro hfix
              apply hv
              apply (t⁻¹ ^ k).injective
              have hcomm : (t⁻¹ ^ k) * t = t * (t⁻¹ ^ k) := by
                have hc : Commute t⁻¹ t := by simp [Commute, SemiconjBy]
                exact (hc.pow_left k).eq
              rw [← Equiv.Perm.mul_apply, hcomm, Equiv.Perm.mul_apply, hfix]
            have hnot_rep : (t⁻¹ ^ k) v ≠ rep ((t⁻¹ ^ k) v) := by
              intro heq
              have hrep_eq : rep ((t⁻¹ ^ k) v) = rep v := by
                have htk_inv : (t ^ k) ((t⁻¹ ^ k) v) = v := by
                  rw [inv_pow, ← Equiv.Perm.mul_apply, mul_inv_cancel]; simp
                rw [← hrep_pow k ((t⁻¹ ^ k) v), htk_inv]
              rw [hrep_eq] at heq
              have htk : (t ^ k) (rep v) = v := by
                rw [← heq, inv_pow, ← Equiv.Perm.mul_apply, mul_inv_cancel]; simp
              rcases lt_or_gt_of_ne hkne with hlt | hgt
              · have h1 : (t ^ (k0 - k)) (rep v) = rep v := by
                  apply (t ^ k).injective
                  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), htk0, htk]
                exact hrep_ne (perm_fix_of_pow_prime t ht (rep v) (k0 - k) (by omega) (by omega) h1)
              · have h1 : (t ^ (k - k0)) (rep v) = rep v := by
                  apply (t ^ k0).injective
                  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), htk, htk0]
                exact hrep_ne (perm_fix_of_pow_prime t ht (rep v) (k - k0) (by omega) (by omega) h1)
            dsimp only [y]
            rw [dite_eq_right_iff.mpr (fun h => (hk_ne_fix h).elim),
                ite_eq_right_iff.mpr (fun h => (hnot_rep h).elim)]
          · intro h; exact (h (Finset.mem_range.mpr hk0)).elim
      refine ⟨⟨E *ᵥ y, ⟨y, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change ((∑ k ∈ Finset.range p, T ^ k) ⟨E *ᵥ y, ⟨y, rfl⟩⟩ : V → R) = x.1.1
      rw [LinearMap.sum_apply, Submodule.coe_sum]
      have hterm : ∀ k : ℕ,
          ((T ^ k) ⟨E *ᵥ y, ⟨y, rfl⟩⟩ : V → R) = E *ᵥ ((permMatrix R t ^ k) *ᵥ y) := by
        intro k
        rw [hT_pow k, permMatrix_pow, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          (Commute.pow_left hE_comm k).eq]
      simp_rw [hterm]
      rw [← Matrix.mulVec_sum, hNy]
      rcases x.1.2 with ⟨v, hv⟩
      rw [← hv]
      change E *ᵥ (E *ᵥ v) = E *ᵥ v
      rw [Matrix.mulVec_mulVec, hE_idem]
    · rintro ⟨z, hz⟩
      ext ⟨v, hv⟩
      change φp (x.1.1 v) = 0
      have hx_eq : x.1.1 v = (N_t z : V → R) v := congrArg (fun w : M => w.1 v) hz.symm
      rw [hx_eq]
      have hsum : (N_t z : V → R) v = (p : R) * z.1 v := by
        change ((∑ k ∈ Finset.range p, T ^ k) z : V → R) v = _
        rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
        have hterm : ∀ k : ℕ, ((T ^ k) z : V → R) v = z.1 v := by
          intro k
          rw [hT_pow k, permMatrix_mulVec]
          have htinv : (t ^ k)⁻¹ v = v := by
            have htk : (t ^ k) v = v := by
              induction k with
              | zero => simp
              | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hv]
            have := congrArg (fun u => (t ^ k)⁻¹ u) htk
            simpa using this.symm
          rw [htinv]
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum, map_mul]
      have hp0 : φp (p : R) = 0 := by
        have : (p : R) = algebraMap ℤ R (p : ℤ) := by simp
        rw [this, awayHomZMod_algebraMap]; simp
      rw [hp0, zero_mul]
  have hΨ_range :
      Set.range Ψ = (LinearMap.range E_p_Fix.mulVecLin : Set ({ v : V // t v = v } → ZMod p)) := by
    ext w
    simp only [Set.mem_range, SetLike.mem_coe, LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨Ψ x, ?_⟩
      ext ⟨v, hv⟩
      change (∑ u : { u : V // t u = u }, E_p v u.1 * φp (x.1.1 u.1)) = φp (x.1.1 v)
      rcases x.1.2 with ⟨z, hz⟩
      have hEx : E *ᵥ x.1.1 = x.1.1 := by
        rw [← hz]; change E *ᵥ (E *ᵥ z) = E *ᵥ z; rw [Matrix.mulVec_mulVec, hE_idem]
      have hxv : φp (x.1.1 v) = ∑ u : V, E_p v u * φp (x.1.1 u) := by
        conv_lhs => rw [← hEx]
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, E_p, Matrix.map_apply]
      rw [hxv]
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : V => t u = u)
        (fun u : V => E_p v u * φp (x.1.1 u))
      rw [← hsplit]
      have hnonfix :
          (∑ u ∈ Finset.univ.filter (fun u : V => ¬ t u = u), E_p v u * φp (x.1.1 u)) = 0 := by
        apply sum_nonfix_invariant_eq_zero (p := p) t ht (fun u => E_p v u * φp (x.1.1 u))
        intro u
        have hE_inv : E (t v) (t u) = E v u := (permMatrix_comm_iff t E).mp hE_comm v u
        rw [hv] at hE_inv
        have hEp_inv : E_p v (t u) = E_p v u := by simp [E_p, hE_inv]
        have hx_inv : x.1.1 (t u) = x.1.1 u := by
          have hTx : T x.1 = x.1 := (sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)).symm
          have h1 := congrArg (fun m : M => m.1 (t u)) hTx
          simpa [T, permMatrix_mulVec] using h1.symm
        rw [hEp_inv, hx_inv]
      rw [hnonfix, add_zero]
      exact (Finset.sum_subtype (Finset.univ.filter (fun u : V => t u = u)) (p := fun u => t u = u)
        (fun u => by simp) (fun u => E_p v u * φp (x.1.1 u))).symm
    · rintro ⟨u, rfl⟩
      have hlift : ∀ v : { v : V // t v = v }, ∃ r : R, φp r = u v :=
        fun v => awayHomZMod_surjective p N hN (u v)
      choose r hr using hlift
      let wR : V → R := fun v => if hv : t v = v then r ⟨v, hv⟩ else 0
      have hwR_inv : permMatrix R t *ᵥ wR = wR := by
        funext v
        rw [permMatrix_mulVec]
        by_cases hv : t v = v
        · have htinv : t⁻¹ v = v := by
            have := congrArg (fun z => t⁻¹ z) hv; simpa using this.symm
          rw [htinv]
        · have htinv : t (t⁻¹ v) ≠ t⁻¹ v := by
            intro h; apply hv; have := congrArg t h; simpa using this
          dsimp only [wR]
          rw [dite_eq_right_iff.mpr (fun h => (htinv h).elim),
              dite_eq_right_iff.mpr (fun h => (hv h).elim)]
      let xM : M := ⟨E *ᵥ wR, ⟨wR, rfl⟩⟩
      have hxM_fix : xM ∈ M_fix := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
        apply Subtype.ext
        symm
        change permMatrix R t *ᵥ (E *ᵥ wR) = E *ᵥ wR
        rw [Matrix.mulVec_mulVec, hE_comm, ← Matrix.mulVec_mulVec, hwR_inv]
      refine ⟨⟨xM, hxM_fix⟩, ?_⟩
      ext ⟨v, hv⟩
      change φp ((E *ᵥ wR) v) = ∑ z : { z : V // t z = z }, E_p v z.1 * u z
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : V => t z = z)
        (fun z : V => φp (E v z) * φp (wR z))
      rw [← hsplit]
      have hzero :
          (∑ z ∈ Finset.univ.filter (fun z : V => ¬ t z = z), φp (E v z) * φp (wR z)) = 0 :=
        Finset.sum_eq_zero fun z hz => by
          have hnz : ¬ t z = z := (Finset.mem_filter.mp hz).2
          simp [wR, hnz]
      rw [hzero, add_zero]
      have hsub :
          (∑ z ∈ Finset.univ.filter (fun z : V => t z = z), φp (E v z) * φp (wR z)) =
            ∑ z : { z : V // t z = z }, φp (E v z.1) * φp (wR z.1) :=
        Finset.sum_subtype (Finset.univ.filter (fun z : V => t z = z)) (p := fun z => t z = z)
          (fun z => by simp) (fun z => φp (E v z) * φp (wR z))
      rw [hsub]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp [wR, z.2, hr z, E_p]
  obtain ⟨c, hb_eq, hrank_eq⟩ :=
    pid_cyclic_rank_relation (p := p) hN (M := M) T hTp hrange_Δ
      (LinearMap.range E_p_Fix.mulVecLin) Ψ hΨ_ker hΨ_range
  let M_Q : Submodule ℚ (V → ℚ) := LinearMap.range E_Q.mulVecLin
  have hTM_Q : ∀ x ∈ M_Q, (permMatrix ℚ t).mulVecLin x ∈ M_Q := by
    rintro _ ⟨v, rfl⟩
    refine ⟨(permMatrix ℚ t).mulVecLin v, ?_⟩
    change E_Q *ᵥ (permMatrix ℚ t *ᵥ v) = permMatrix ℚ t *ᵥ (E_Q *ᵥ v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hE_Q_comm]
  let T_Q : M_Q →ₗ[ℚ] M_Q := (permMatrix ℚ t).mulVecLin.restrict hTM_Q
  have hT_Q_pow : ∀ k : ℕ, ∀ x : M_Q, ((T_Q ^ k) x : V → ℚ) = (permMatrix ℚ (t ^ k)) *ᵥ (x : V → ℚ) := by
    intro k x
    induction k with
    | zero => simp [permMatrix_one]
    | succ k ih =>
      rw [pow_succ']
      change permMatrix ℚ t *ᵥ ((T_Q ^ k) x : V → ℚ) = _
      rw [ih, Matrix.mulVec_mulVec, ← permMatrix_mul, ← pow_succ']
  have hT_Qp : T_Q ^ p = 1 := by
    ext x v
    change ((T_Q ^ p) x : V → ℚ) v = (x : V → ℚ) v
    rw [hT_Q_pow p x, ht, permMatrix_one, Matrix.one_mulVec]
  obtain ⟨cQ, hdimQ0, htrQ⟩ := trace_prime_order_rat (p := p) T_Q hT_Qp
  let L_fix : Submodule R (V → R) := M_fix.map M.subtype
  let L_0 : Submodule R (V → R) := M_0.map M.subtype
  have hLfix_rank : Module.finrank R L_fix = Module.finrank R M_fix :=
    (Submodule.equivMapOfInjective M.subtype Subtype.val_injective M_fix).symm.finrank_eq
  have hL0_rank : Module.finrank R L_0 = Module.finrank R M_0 :=
    (Submodule.equivMapOfInjective M.subtype Subtype.val_injective M_0).symm.finrank_eq
  have hclear : ∀ w : V → ℚ, w ∈ M_Q →
      ∃ (D : ℕ) (x : M), 0 < D ∧ (D : ℚ) • w = fun v => φQ (x.1 v) := by
    rintro w ⟨u, rfl⟩
    let D : ℕ := ∏ v : V, (u v).den
    have hD_pos : 0 < D := Finset.prod_pos fun v _ => (u v).pos
    have hmul_int : ∀ v : V, ∃ z : ℤ, (D : ℚ) * u v = (z : ℚ) := by
      intro v
      rcases Finset.dvd_prod_of_mem (fun v : V => (u v).den) (Finset.mem_univ v) with ⟨k, hk⟩
      refine ⟨(k : ℤ) * (u v).num, ?_⟩
      have hrat : u v * ((u v).den : ℚ) = ((u v).num : ℚ) := Rat.mul_den_eq_num (u v)
      calc
        (D : ℚ) * u v = (k : ℚ) * (u v * ((u v).den : ℚ)) := by
          dsimp only [D]; rw [hk]; push_cast; ring
        _ = (((k : ℤ) * (u v).num : ℤ) : ℚ) := by rw [hrat]; push_cast; ring
    choose z hz using hmul_int
    let uR : V → R := fun v => algebraMap ℤ R (z v)
    refine ⟨D, ⟨E *ᵥ uR, ⟨uR, rfl⟩⟩, hD_pos, ?_⟩
    funext v
    change (D : ℚ) * (E_Q *ᵥ u) v = φQ ((E *ᵥ uR) v)
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, map_sum, map_mul, E_Q, Matrix.map_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [awayHomRat_algebraMap, ← hz j]
    ring
  have hspan_fix :
      Submodule.span ℚ (Set.range (fun x : L_fix => fun v : V => φQ (x.1 v))) =
        (LinearMap.ker (1 - T_Q)).map M_Q.subtype := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨w, hw⟩, rfl⟩
      rcases hw with ⟨x, hx, rfl⟩
      have hmemQ : (fun v => φQ (x.1 v)) ∈ M_Q := by
        rcases x.2 with ⟨u, hu⟩
        refine ⟨fun v => φQ (u v), ?_⟩
        funext v
        change (E_Q *ᵥ fun v => φQ (u v)) v = φQ (x.1 v)
        rw [← hu]
        simp [Matrix.mulVec, dotProduct, E_Q, map_sum, map_mul]
      refine ⟨⟨fun v => φQ (x.1 v), hmemQ⟩, ?_, rfl⟩
      change ⟨fun v => φQ (x.1 v), hmemQ⟩ ∈ LinearMap.ker (1 - T_Q)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
      apply Subtype.ext
      funext v
      have hTx : T x = x := (sub_eq_zero.mp (LinearMap.mem_ker.mp hx)).symm
      have h1 := congrArg (fun m : M => φQ (m.1 v)) hTx
      simpa [T, T_Q, permMatrix_mulVec] using h1.symm
    · rintro w ⟨⟨w', hwQ⟩, hw_ker, rfl⟩
      obtain ⟨D, x, hD_pos, hDx⟩ := hclear w' hwQ
      have hx_fix : x ∈ M_fix := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
        apply Subtype.ext
        funext v
        apply awayHomRat_injective (R := R) N hN0
        have hTw : T_Q ⟨w', hwQ⟩ = ⟨w', hwQ⟩ :=
          (sub_eq_zero.mp (LinearMap.mem_ker.mp hw_ker)).symm
        have h1 : w' (t⁻¹ v) = w' v := by
          have := congrArg (fun m : M_Q => m.1 v) hTw
          simpa [T_Q, permMatrix_mulVec] using this
        have h2 := congrFun hDx v
        have h3 := congrFun hDx (t⁻¹ v)
        simp only [Pi.smul_apply, smul_eq_mul] at h2 h3
        have hTx_v : (T x).1 v = x.1 (t⁻¹ v) := permMatrix_mulVec R t x.1 v
        rw [hTx_v]
        change φQ (x.1 v) = φQ (x.1 (t⁻¹ v))
        rw [← h2, ← h3, h1]
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      have hw_eq : w' = (D : ℚ)⁻¹ • (fun v => φQ (x.1 v)) := by
        rw [← hDx, smul_smul, inv_mul_cancel₀ hD_ne, one_smul]
      change w' ∈ Submodule.span ℚ (Set.range (fun x : L_fix => fun v : V => φQ (x.1 v)))
      rw [hw_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x.1, ⟨x, hx_fix, rfl⟩⟩, rfl⟩)
  have hspan_0 :
      Submodule.span ℚ (Set.range (fun x : L_0 => fun v : V => φQ (x.1 v))) =
        (LinearMap.ker (∑ k ∈ Finset.range p, T_Q ^ k)).map M_Q.subtype := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨w, hw⟩, rfl⟩
      rcases hw with ⟨x, hx, rfl⟩
      have hmemQ : (fun v => φQ (x.1 v)) ∈ M_Q := by
        rcases x.2 with ⟨u, hu⟩
        refine ⟨fun v => φQ (u v), ?_⟩
        funext v
        change (E_Q *ᵥ fun v => φQ (u v)) v = φQ (x.1 v)
        rw [← hu]
        simp [Matrix.mulVec, dotProduct, E_Q, map_sum, map_mul]
      refine ⟨⟨fun v => φQ (x.1 v), hmemQ⟩, ?_, rfl⟩
      change ⟨fun v => φQ (x.1 v), hmemQ⟩ ∈ LinearMap.ker (∑ k ∈ Finset.range p, T_Q ^ k)
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      funext v
      have hNx : (N_t x).1 v = 0 := congrArg (fun m : M => m.1 v) (LinearMap.mem_ker.mp hx)
      have h1 := congrArg φQ hNx
      rw [map_zero] at h1
      change ((∑ k ∈ Finset.range p, T_Q ^ k) ⟨fun v => φQ (x.1 v), hmemQ⟩ : V → ℚ) v = 0
      rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
      have h2 : (N_t x).1 v = ∑ k ∈ Finset.range p, x.1 ((t ^ k)⁻¹ v) := by
        change ((∑ k ∈ Finset.range p, T ^ k) x : V → R) v = _
        rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hT_pow k x, permMatrix_mulVec]
      rw [h2, map_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hT_Q_pow k, permMatrix_mulVec]
    · rintro w ⟨⟨w', hwQ⟩, hw_ker, rfl⟩
      obtain ⟨D, x, hD_pos, hDx⟩ := hclear w' hwQ
      have hx_0 : x ∈ M_0 := by
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        funext v
        apply awayHomRat_injective (R := R) N hN0
        change φQ ((N_t x).1 v) = φQ 0
        rw [map_zero]
        have hNw : ((∑ k ∈ Finset.range p, T_Q ^ k) ⟨w', hwQ⟩ : V → ℚ) v = 0 :=
          congrArg (fun m : M_Q => m.1 v) (LinearMap.mem_ker.mp hw_ker)
        rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply] at hNw
        have h2 : (N_t x).1 v = ∑ k ∈ Finset.range p, x.1 ((t ^ k)⁻¹ v) := by
          change ((∑ k ∈ Finset.range p, T ^ k) x : V → R) v = _
          rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hT_pow k x, permMatrix_mulVec]
        rw [h2, map_sum]
        have hD_sum : (∑ k ∈ Finset.range p, φQ (x.1 ((t ^ k)⁻¹ v))) =
            (D : ℚ) * ∑ k ∈ Finset.range p, ((T_Q ^ k) ⟨w', hwQ⟩ : V → ℚ) v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hT_Q_pow k, permMatrix_mulVec]
          have := congrFun hDx ((t ^ k)⁻¹ v)
          simpa [Pi.smul_apply, smul_eq_mul] using this.symm
        rw [hD_sum, hNw, mul_zero]
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      have hw_eq : w' = (D : ℚ)⁻¹ • (fun v => φQ (x.1 v)) := by
        rw [← hDx, smul_smul, inv_mul_cancel₀ hD_ne, one_smul]
      change w' ∈ Submodule.span ℚ (Set.range (fun x : L_0 => fun v : V => φQ (x.1 v)))
      rw [hw_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x.1, ⟨x, hx_0, rfl⟩⟩, rfl⟩)
  have hfin_fix_Q : Module.finrank ℚ (LinearMap.ker (1 - T_Q)) = Module.finrank R M_fix := by
    have h1 := finrank_ratSpan_eq_finrank (R := R) hN0 L_fix
    dsimp only at h1
    change Module.finrank ℚ
        (Submodule.span ℚ (Set.range (fun x : L_fix => fun v : V => φQ (x.1 v)))) =
        Module.finrank R L_fix at h1
    rw [hspan_fix, hLfix_rank] at h1
    have h2 : Module.finrank ℚ ((LinearMap.ker (1 - T_Q)).map M_Q.subtype) =
        Module.finrank ℚ (LinearMap.ker (1 - T_Q)) :=
      (Submodule.equivMapOfInjective M_Q.subtype Subtype.val_injective _).symm.finrank_eq
    rw [← h2, h1]
  have hfin_0_Q : Module.finrank ℚ (LinearMap.ker (∑ k ∈ Finset.range p, T_Q ^ k)) =
      Module.finrank R M_0 := by
    have h1 := finrank_ratSpan_eq_finrank (R := R) hN0 L_0
    dsimp only at h1
    change Module.finrank ℚ
        (Submodule.span ℚ (Set.range (fun x : L_0 => fun v : V => φQ (x.1 v)))) =
        Module.finrank R L_0 at h1
    rw [hspan_0, hL0_rank] at h1
    have h2 : Module.finrank ℚ ((LinearMap.ker (∑ k ∈ Finset.range p, T_Q ^ k)).map M_Q.subtype) =
        Module.finrank ℚ (LinearMap.ker (∑ k ∈ Finset.range p, T_Q ^ k)) :=
      (Submodule.equivMapOfInjective M_Q.subtype Subtype.val_injective _).symm.finrank_eq
    rw [← h2, h1]
  have hc_eq : cQ = c := by
    have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
    have hmul : cQ * (p - 1) = c * (p - 1) := by
      calc
        cQ * (p - 1) = Module.finrank ℚ (LinearMap.ker (∑ k ∈ Finset.range p, T_Q ^ k)) := hdimQ0.symm
        _ = Module.finrank R M_0 := hfin_0_Q
        _ = (p - 1) * c := hb_eq
        _ = c * (p - 1) := mul_comm _ _
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  rw [trace_perm_mul_idempotent_eq_trace_range t E_Q hE_Q_idem hE_Q_comm]
  change LinearMap.trace ℚ M_Q T_Q = _
  rw [htrQ, hfin_fix_Q, hc_eq, ← hrank_eq]
  push_cast
  ring

/-- **The Trace–Rank Identity over `Localization.Away N`**:
For any prime `p`, integer `N` with `¬ (p : ℤ) ∣ N`, permutation `t` of `V` with `t ^ p = 1`,
and idempotent matrix `E` over `Localization.Away N` commuting with `permMatrix _ t`,
the rational trace `trace (permMatrix ℚ t * E_Q)` equals the `ZMod p`-rank of the reduction
of `E` restricted to `Fix t = { v : V // t v = v }`. -/
theorem trace_perm_mul_idempotent_eq_finrank
    {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℕ} [Fact p.Prime] {N : ℤ} (hN : ¬ ((p : ℤ) ∣ N))
    (t : Equiv.Perm V) (ht : t ^ p = 1)
    (E : Matrix V V (Localization.Away N))
    (hE_idem : E * E = E)
    (hE_comm : permMatrix (Localization.Away N) t * E = E * permMatrix (Localization.Away N) t) :
    Matrix.trace (permMatrix ℚ t * E.map (awayToRat N (ne_zero_of_not_dvd p N hN))) =
      (Module.finrank (ZMod p)
        (LinearMap.range ((E.map (awayToZMod p N hN)).submatrix
          (Subtype.val : { v : V // t v = v } → V)
          (Subtype.val : { v : V // t v = v } → V)).mulVecLin) : ℚ) :=
  trace_perm_mul_idempotent_eq_finrank_away (R := Localization.Away N) hN t ht E hE_idem hE_comm

/-- Non-negative integrality corollary of the Trace–Rank Identity. -/
theorem trace_perm_mul_idempotent_nat
    {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℕ} [Fact p.Prime] {N : ℤ} (hN : ¬ ((p : ℤ) ∣ N))
    (t : Equiv.Perm V) (ht : t ^ p = 1)
    (E : Matrix V V (Localization.Away N))
    (hE_idem : E * E = E)
    (hE_comm : permMatrix (Localization.Away N) t * E = E * permMatrix (Localization.Away N) t) :
    ∃ r : ℕ,
      r ≤ Fintype.card { v : V // t v = v } ∧
      Matrix.trace (permMatrix ℚ t * E.map (awayToRat N (ne_zero_of_not_dvd p N hN))) = (r : ℚ) := by
  let E_p_Fix : Matrix { v : V // t v = v } { v : V // t v = v } (ZMod p) :=
    (E.map (awayToZMod p N hN)).submatrix Subtype.val Subtype.val
  refine ⟨Module.finrank (ZMod p) (LinearMap.range E_p_Fix.mulVecLin), ?_,
    trace_perm_mul_idempotent_eq_finrank hN t ht E hE_idem hE_comm⟩
  calc
    Module.finrank (ZMod p) (LinearMap.range E_p_Fix.mulVecLin)
      ≤ Module.finrank (ZMod p) ({ v : V // t v = v } → ZMod p) := Submodule.finrank_le _
    _ = Fintype.card { v : V // t v = v } := Module.finrank_fintype_fun_eq_card (ZMod p)

/-- Involution (`p = 2`) specialization of the Trace–Rank Identity for odd `N`. -/
theorem trace_involution_mul_idempotent_eq_finrank
    {V : Type*} [Fintype V] [DecidableEq V]
    {N : ℤ} (hN : Odd N)
    (t : Equiv.Perm V) (ht : t ^ 2 = 1)
    (E : Matrix V V (Localization.Away N))
    (hE_idem : E * E = E)
    (hE_comm : permMatrix (Localization.Away N) t * E = E * permMatrix (Localization.Away N) t) :
    have h2 : ¬ ((2 : ℤ) ∣ N) := fun h => by
      rcases hN with ⟨k, rfl⟩
      rcases h with ⟨m, hm⟩
      omega
    Matrix.trace (permMatrix ℚ t * E.map (awayToRat N (ne_zero_of_not_dvd 2 N h2))) =
      (Module.finrank (ZMod 2)
        (LinearMap.range ((E.map (awayToZMod 2 N h2)).submatrix
          (Subtype.val : { v : V // t v = v } → V)
          (Subtype.val : { v : V // t v = v } → V)).mulVecLin) : ℚ) := by
  intro h2
  exact trace_perm_mul_idempotent_eq_finrank (p := 2) h2 t ht E hE_idem hE_comm

/-- For an idempotent matrix `M` over `ZMod p` on a finite type `F` of cardinality `< p`,
the `ZMod p`-rank of `M` equals `(Matrix.trace M).val`. -/
theorem finrank_idempotent_zmod_eq_val_trace
    {F : Type*} [Fintype F] [DecidableEq F]
    {p : ℕ} [hp : Fact p.Prime]
    (M : Matrix F F (ZMod p)) (hM : M * M = M) (hcard : Fintype.card F < p) :
    Module.finrank (ZMod p) (LinearMap.range M.mulVecLin) = (Matrix.trace M).val := by
  let Rng := LinearMap.range M.mulVecLin
  let Ker := LinearMap.ker M.mulVecLin
  have hcomp : IsCompl Rng Ker := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨⟨v, rfl⟩, hx⟩
      rw [Submodule.mem_bot]
      have hx0 : M *ᵥ (M *ᵥ v) = 0 := LinearMap.mem_ker.mp hx
      rw [Matrix.mulVec_mulVec, hM] at hx0
      exact hx0
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have h1 : M *ᵥ x ∈ Rng := ⟨x, rfl⟩
      have h2 : x - M *ᵥ x ∈ Ker := by
        rw [LinearMap.mem_ker]
        change M *ᵥ (x - M *ᵥ x) = 0
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hM, sub_self]
      have : x = M *ᵥ x + (x - M *ᵥ x) := by abel
      rw [this]
      exact Submodule.add_mem_sup h1 h2
  let e : (Rng × Ker) ≃ₗ[ZMod p] (F → ZMod p) := Submodule.prodEquivOfIsCompl Rng Ker hcomp
  have hconj : (e.symm.toLinearMap ∘ₗ M.mulVecLin) ∘ₗ e.toLinearMap =
      LinearMap.prodMap (LinearMap.id : Rng →ₗ[ZMod p] Rng) (0 : Ker →ₗ[ZMod p] Ker) := by
    apply LinearMap.ext
    rintro ⟨⟨x, ⟨v, rfl⟩⟩, ⟨y, hy⟩⟩
    apply e.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.zero_apply]
    change M *ᵥ (M *ᵥ v + y) = M *ᵥ v + 0
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hM, show M *ᵥ y = 0 from LinearMap.mem_ker.mp hy]
  have htr : Matrix.trace M = (Module.finrank (ZMod p) Rng : ZMod p) := by
    rw [← Matrix.trace_mulVecLin_eq]
    have h1 : LinearMap.trace (ZMod p) (F → ZMod p) M.mulVecLin =
        LinearMap.trace (ZMod p) (Rng × Ker)
          (LinearMap.prodMap (LinearMap.id : Rng →ₗ[ZMod p] Rng) (0 : Ker →ₗ[ZMod p] Ker)) := by
      rw [← hconj]
      simpa [LinearEquiv.conj_apply] using (LinearMap.trace_conj' M.mulVecLin e.symm).symm
    rw [h1]
    let b1 := Module.finBasis (ZMod p) Rng
    let b2 := Module.finBasis (ZMod p) Ker
    let b := b1.prod b2
    rw [LinearMap.trace_eq_matrix_trace (ZMod p) b]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
    have hleft :
        (∑ i, LinearMap.toMatrix b b
          (LinearMap.prodMap (LinearMap.id : Rng →ₗ[ZMod p] Rng) (0 : Ker →ₗ[ZMod p] Ker))
          (Sum.inl i) (Sum.inl i)) = (Module.finrank (ZMod p) Rng : ZMod p) := by
      have : ∀ i, LinearMap.toMatrix b b
          (LinearMap.prodMap (LinearMap.id : Rng →ₗ[ZMod p] Rng) (0 : Ker →ₗ[ZMod p] Ker))
          (Sum.inl i) (Sum.inl i) = 1 := fun i => by
        simp [b, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
      simp [this]
    have hright :
        (∑ j, LinearMap.toMatrix b b
          (LinearMap.prodMap (LinearMap.id : Rng →ₗ[ZMod p] Rng) (0 : Ker →ₗ[ZMod p] Ker))
          (Sum.inr j) (Sum.inr j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [b, LinearMap.toMatrix_apply, Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
    rw [hleft, hright, add_zero]
  have hr_lt : Module.finrank (ZMod p) Rng < p := by
    calc
      Module.finrank (ZMod p) Rng
        ≤ Module.finrank (ZMod p) (F → ZMod p) := Submodule.finrank_le _
      _ = Fintype.card F := Module.finrank_fintype_fun_eq_card (ZMod p)
      _ < p := hcard
  rw [htr, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]

end PIDTraceRank

end Graphs.Common
