import Graphs.Common.TraceRank.Rational
import Graphs.Common.TraceRank.PIDRank

/-!
# The Elementary PID Trace–Rank Identity

Proves the main Trace–Rank Identity (`trace_perm_mul_idempotent_eq_finrank_away`,
`trace_perm_mul_idempotent_eq_finrank`), its non-negative integrality corollary
(`trace_perm_mul_idempotent_nat`), the `p = 2` involution specialization
(`trace_involution_mul_idempotent_eq_finrank`), and the small-dimension mod-`p` rank identity
(`finrank_idempotent_zmod_eq_val_trace`).
-/

namespace Graphs.Common

open scoped Matrix BigOperators

section PIDTraceRank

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
