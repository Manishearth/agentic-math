import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Graphs.Common.TraceRank.PermMatrix

/-!
# Rational Prime-Order Trace Integrality and Galois Invariance

Proves that for any rational idempotent `E` commuting with a permutation `t` of prime order `p`,
`trace (permMatrix ℚ t * E)` is an integer (`trace_perm_mul_idempotent_int`) and is invariant
under replacing `t` with `t ^ k` for `¬ p ∣ k` (`trace_perm_pow_mul_idempotent_eq`).
-/

namespace Graphs.Common

open scoped Matrix BigOperators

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

end Graphs.Common
