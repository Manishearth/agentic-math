import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Graphs.Common.TraceRank.PIDModule

/-!
# PID Cyclic Rank Relation and Rational Span Rank Preservation

Proves the telescoping PID rank relation (`finrank_eq_pred_mul_quot_of_cyclotomic_zero`,
`pid_cyclic_rank_relation`) over `Localization.Away N` and preservation of rank under
rational extension (`finrank_ratSpan_eq_finrank`).
-/

namespace Graphs.Common

open scoped Matrix BigOperators

section PIDRank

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

end PIDRank

end Graphs.Common
