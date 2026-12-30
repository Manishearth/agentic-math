import Graphs.Moore57.NoInvolutions

/-!
# Odd-Prime Automorphism Classifications and Composite Exclusions for Moore-57

This module classifies prime-order automorphisms of a Moore graph of degree 57
(`srg(3250, 57, 0, 1)`) for `p ∈ {3, 5, 7, 11, 13, 19}` and proves composite centralizer,
Frobenius, and abelian semiprime restrictions.

## Main results

### Odd-prime classifications
* `Graphs.Moore57.prime3_classification`: `p = 3` forces `a₁ = 0`, `a₀ = 10`, `Fix(x) ≅ Petersen`.
* `Graphs.Moore57.prime5_classification`: `p = 5` forces `Fix(x) ∈ {∅, C₅, HoSi}`.
* `Graphs.Moore57.prime7_classification`: `p = 7` forces `Fix(x) ≅ K_{1, a₀ - 1}`,
  `a₁ = 7 a₀ + 35`, and `a₀ ∈ {2, 9, 16, 23, 30, 37}`.
* `Graphs.Moore57.prime11_classification`: `p = 11` forces `a₀ = 5` (`Fix(x) ≅ C₅`) and `a₁ = 55`.
* `Graphs.Moore57.prime13_classification`: `p = 13` forces `a₀ = 0` and `a₁ = 65`.
* `Graphs.Moore57.prime19_classification`: `p = 19` forces `a₀ = 1` and `a₁ = 57`.

### Composite centralizer, Frobenius, and semiprime results
* `Graphs.Moore57.c13_no_commute_prime3`, `c13_no_commute_prime7`, `c13_no_commute_prime11`,
  `c13_no_commute_prime19`, `c13_commute_prime5_fix_empty`: `C₁₃` cannot commute with order
  `q ∈ {3, 7, 11, 19}` or order `5` with nonempty fixed set.
* `Graphs.Moore57.no_c33`: `C₃` cannot commute with `C₁₁`.
* `Graphs.Moore57.frobenius_cp_c3_no_edge_to_y_shift`,
  `frobenius_cp_c3_no_invariant_orbit_edge`, `frobenius_cp_c3_no_intra_triple_edge`:
  in any Frobenius group `C_p ⋊_a C_3` with `p ∣ (1 + a + a^2)` (covering `F₃₉, F₅₇`),
  `y`-invariant `x`-orbits are independent sets and there are no intra-triple edges.
* `Graphs.Moore57.c35_pinning`: `C₃₅` forces `Fix(C₅) ≅ HoSi`.
* `Graphs.Moore57.c15_pinning`: `C₁₅` forces `Fix(C₅) = ∅`.
* `Graphs.Moore57.c55_pinning`: `C₅₅` forces `Fix(C₁₁) = Fix(C₅) ≅ C₅`.
-/

namespace Graphs.Moore57

open scoped Matrix BigOperators
open Graphs.Common

section PrimeInstances

private lemma zmod5_cases_aut (m : ZMod 5) :
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
  revert m; decide

instance fact_prime_3 : Fact (Nat.Prime 3) := ⟨by decide⟩
instance fact_prime_5 : Fact (Nat.Prime 5) := ⟨by decide⟩
instance fact_prime_11 : Fact (Nat.Prime 11) := ⟨by decide⟩
instance fact_prime_13 : Fact (Nat.Prime 13) := ⟨by decide⟩
instance fact_prime_19 : Fact (Nat.Prime 19) := ⟨by decide⟩

end PrimeInstances

section PrimeOrderGeneral

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma pow_mod_eq {G : SimpleGraph V} {p : ℕ} (x : Aut G) (hxp : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p]
  rw [pow_add, pow_mul, hxp, one_pow, one_mul]

omit [Fintype V] [DecidableEq V] in
/-- If `x ^ p = 1` for prime `p` and `x ^ k v = v` with `¬ p ∣ k`, then `x v = v`. -/
lemma prime_pow_fix_imp_fix {G : SimpleGraph V} {p : ℕ} [Fact p.Prime]
    (x : Aut G) (hxp : x ^ p = 1) {k : ℕ} (hk : ¬ p ∣ k) {v : V} (hv : (x ^ k) v = v) :
    x v = v := by
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hk
  -- There exists `a : ℕ` with `a * k ≡ 1 [MOD p]`.
  let kZ : ZMod p := (k : ZMod p)
  have hkZ : kZ ≠ 0 := by
    intro h0
    exact hk ((ZMod.natCast_eq_zero_iff k p).mp h0)
  have hpow_mul : ∀ n : ℕ, (x ^ (n * k)) v = v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, add_comm, pow_add]
      change (x ^ k) ((x ^ (n * k)) v) = v
      rw [ih, hv]
  have ha : (kZ⁻¹.val * k) % p = 1 % p := by
    have h1 : ((kZ⁻¹.val * k : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast
      rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hkZ]
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_natCast] at h2
    exact h2
  have h1 := hpow_mul kZ⁻¹.val
  rw [← pow_mod_eq x hxp (kZ⁻¹.val * k), ha, pow_mod_eq x hxp 1, pow_one] at h1
  exact h1

omit [Fintype V] in
/-- Orbit-counting congruence for any `x`-invariant `Finset S` under a prime-order automorphism
`x` (`x ^ p = 1`): `S.card ≡ (S.filter (fun v => x v = v)).card [MOD p]`. -/
lemma prime_invariant_card_modEq {G : SimpleGraph V} {p : ℕ} [Fact p.Prime]
    (x : Aut G) (hxp : x ^ p = 1) (S : Finset V) (hS : ∀ v ∈ S, x v ∈ S) :
    S.card ≡ (S.filter (fun v => x v = v)).card [MOD p] := by
  have hp : p.Prime := Fact.out
  have hS_pow : ∀ (n : ℕ) {v : V}, v ∈ S → (x ^ n) v ∈ S := by
    intro n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih =>
      intro v hv
      rw [pow_succ']
      exact hS _ (ih hv)
  let M : Finset V := S.filter (fun v => x v ≠ v)
  let F : Finset V := S.filter (fun v => x v = v)
  have hsplit : S.card = F.card + M.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun v => x v = v)
    simpa [F, M] using h.symm
  -- Partition `M` into `x`-orbits, each of cardinality `p`.
  let orb : V → Finset V := fun v => Finset.univ.image (fun k : ZMod p => (x ^ k.val) v)
  have horb_card : ∀ v ∈ M, (orb v).card = p := by
    intro v hv
    have hv_ne : x v ≠ v := (Finset.mem_filter.mp hv).2
    have hinj : Function.Injective (fun k : ZMod p => (x ^ k.val) v) := by
      intro a b hab
      by_contra hne
      have hd_ne : (b - a : ZMod p) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hd_ndvd : ¬ p ∣ (b - a).val := by
        intro hd
        exact hd_ne (by
          rw [← ZMod.natCast_zmod_val (b - a)]
          exact (ZMod.natCast_eq_zero_iff _ p).mpr hd)
      have hfix : (x ^ (b - a).val) v = v := by
        have h1 : (x ^ (a.val + (b - a).val)) v = (x ^ b.val) v := by
          rw [← pow_mod_eq x hxp (a.val + (b - a).val)]
          have hmod : (a.val + (b - a).val) % p = b.val := by
            have hcast : (((a.val + (b - a).val : ℕ) : ZMod p)) = b := by
              push_cast; simp
            have hval := congrArg ZMod.val hcast
            rw [ZMod.val_natCast] at hval
            exact hval
          rw [hmod]
        rw [pow_add] at h1
        change (x ^ a.val) ((x ^ (b - a).val) v) = (x ^ b.val) v at h1
        exact (x ^ a.val).injective (h1.trans hab.symm)
      exact hv_ne (prime_pow_fix_imp_fix x hxp hd_ndvd hfix)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  have horb_eq : ∀ {u v : V}, u ∈ orb v → orb u = orb v := by
    intro u v hu
    rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
    ext w
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a + k, ?_⟩
      rw [ZMod.val_add, pow_mod_eq x hxp, pow_add]; rfl
    · rintro ⟨b, rfl⟩
      refine ⟨b - k, ?_⟩
      have h1 : (x ^ ((b - k).val + k.val)) v = (x ^ b.val) v := by
        rw [← pow_mod_eq x hxp]
        have hmod : ((b - k).val + k.val) % p = b.val := by
          have hcast : ((((b - k).val + k.val : ℕ) : ZMod p)) = b := by push_cast; simp
          have hval := congrArg ZMod.val hcast
          rw [ZMod.val_natCast] at hval
          exact hval
        rw [hmod]
      rw [pow_add] at h1
      exact h1
  have horb_sub : ∀ v ∈ M, orb v ⊆ M := by
    intro v hv w hw
    rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
    have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
    have hv_ne : x v ≠ v := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨hS_pow k.val hvS, ?_⟩
    intro hfix
    have hcomm : x ((x ^ k.val) v) = (x ^ k.val) (x v) := by
      change (x * x ^ k.val) v = (x ^ k.val * x) v
      rw [pow_mul_comm']
    rw [hcomm] at hfix
    exact hv_ne ((x ^ k.val).injective hfix)
  let O : Finset (Finset V) := M.image orb
  have hO_disj : (O : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    change Disjoint A B
    rw [Finset.disjoint_left]
    intro w hwA hwB
    rcases Finset.mem_image.mp hA with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨v, _, rfl⟩
    exact hAB ((horb_eq hwA).symm.trans (horb_eq hwB))
  have hM_eq : O.biUnion id = M := by
    ext w
    simp only [Finset.mem_biUnion, id_eq, O, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, hw⟩
      exact horb_sub v hv hw
    · intro hw
      refine ⟨orb w, ⟨w, hw, rfl⟩, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩⟩
  have hM_card : M.card = p * O.card := by
    rw [← hM_eq, Finset.card_biUnion hO_disj]
    have hp_each : ∀ A ∈ O, A.card = p := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨v, hv, rfl⟩
      exact horb_card v hv
    simp only [id_eq]
    rw [Finset.sum_congr rfl hp_each, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsplit, hM_card, Nat.ModEq, Nat.add_mul_mod_self_left]

/-- For any Moore-57 automorphism `x` with `x ^ p = 1` (`p` prime), `a₀(x) ≡ 3250 [MOD p]`. -/
lemma prime_a0_modEq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {p : ℕ} [Fact p.Prime] (x : Aut G) (hxp : x ^ p = 1) :
    3250 ≡ a0 x [MOD p] := by
  have h := prime_invariant_card_modEq x hxp Finset.univ (fun _ _ => Finset.mem_univ _)
  simpa [Finset.card_univ, hG.card_eq, a0, Fintype.card_subtype] using h

/-- For any Moore-57 automorphism `x` with `x ^ p = 1` (`p` prime) and any fixed vertex `z`,
`deg_{Fix(x)}(z) ≡ 57 [MOD p]`. -/
lemma prime_fix_deg_modEq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {p : ℕ} [Fact p.Prime] (x : Aut G) (hxp : x ^ p = 1)
    (z : { v : V // x v = v }) :
    57 ≡ (fixSubgraph G x).degree z [MOD p] := by
  have hinv : ∀ w ∈ G.neighborFinset z.1, x w ∈ G.neighborFinset z.1 := by
    intro w hw
    have hzw : G.Adj z.1 w := (SimpleGraph.mem_neighborFinset G z.1 w).mp hw
    have h1 := x.map_rel_iff.mpr hzw
    rw [z.2] at h1
    exact (SimpleGraph.mem_neighborFinset G z.1 (x w)).mpr h1
  have h := prime_invariant_card_modEq x hxp (G.neighborFinset z.1) hinv
  have hdeg : (G.neighborFinset z.1).card = 57 := by
    rw [G.card_neighborFinset_eq_degree, hG.regular z.1]
  have hfdeg : ((G.neighborFinset z.1).filter (fun w => x w = w)).card = (fixSubgraph G x).degree z := by
    rw [← (fixSubgraph G x).card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩) ?_ ?_ ?_
    · intro w hw
      have hzw : G.Adj z.1 w := (SimpleGraph.mem_neighborFinset G z.1 w).mp (Finset.mem_filter.mp hw).1
      exact (SimpleGraph.mem_neighborFinset (fixSubgraph G x) z _).mpr hzw
    · intro w₁ _ w₂ _ heq; exact congrArg Subtype.val heq
    · intro y hy
      have hzy : G.Adj z.1 y.1 := (SimpleGraph.mem_neighborFinset (fixSubgraph G x) z y).mp hy
      exact ⟨y.1, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G z.1 y.1).mpr hzy, y.2⟩, rfl⟩
  rwa [hdeg, hfdeg] at h

/-- For any Moore-57 automorphism `x` with `x ^ p = 1` (`p` prime), `p ∣ a₁(x)`. -/
lemma prime_dvd_a1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : ℕ} [Fact p.Prime] (x : Aut G) (hxp : x ^ p = 1) :
    p ∣ a1 G x := by
  let S1 : Finset V := Finset.univ.filter (fun v => G.Adj v (x v))
  have hinv : ∀ v ∈ S1, x v ∈ S1 := by
    intro v hv
    have hadj : G.Adj v (x v) := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.map_rel_iff.mpr hadj⟩
  have h := prime_invariant_card_modEq x hxp S1 hinv
  have hempty : S1.filter (fun v => x v = v) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v hv hfix
    have hadj : G.Adj v (x v) := (Finset.mem_filter.mp hv).2
    rw [hfix] at hadj
    exact G.loopless.irrefl v hadj
  rw [hempty, Finset.card_empty] at h
  have hcard : S1.card = a1 G x := by simp [S1, a1, Fintype.card_subtype]
  rw [hcard] at h
  exact Nat.dvd_of_mod_eq_zero h

/-- Integrality of `tr(T_x E_{-8})`: for prime `p` and `x ^ p = 1`, `15 ∣ (7 a₀ - a₁ + 50)`. -/
lemma prime_trace_neg8_dvd {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {p : ℕ} [Fact p.Prime] (x : Aut G) (hxp : x ^ p = 1) :
    (15 : ℤ) ∣ (7 * (a0 x : ℤ) - (a1 G x : ℤ) + 50) := by
  have htp : x.toEquiv ^ p = 1 := by rw [← toEquiv_pow, hxp]; rfl
  obtain ⟨z, hz⟩ := trace_perm_mul_idempotent_int (p := p) x.toEquiv htp (projNeg8Rat G)
    (projNeg8Rat_idem hG) (permMatrix_comm_projNeg8Rat x)
  rw [trace_perm_mul_projNeg8Rat hG x] at hz
  have hq : 7 * (a0 x : ℚ) - (a1 G x : ℚ) + 50 = 15 * (z : ℚ) := by linarith
  have hZ : 7 * (a0 x : ℤ) - (a1 G x : ℤ) + 50 = 15 * z := by exact_mod_cast hq
  exact ⟨z, hZ⟩

/-- Fixed-point invariance under prime-coprime powers: `a₀(x^k) = a₀(x)` for `¬ p ∣ k`. -/
lemma prime_a0_pow_eq {G : SimpleGraph V} {p : ℕ} [Fact p.Prime]
    (x : Aut G) (hxp : x ^ p = 1) {k : ℕ} (hk : ¬ p ∣ k) :
    a0 (x ^ k) = a0 x := by
  simp only [a0]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨v, hv⟩ => ⟨v, prime_pow_fix_imp_fix x hxp hk hv⟩
      invFun := fun ⟨v, hv⟩ => ⟨v, ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  clear hk
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change x ((x ^ n) v) = v
    rw [ih, hv]

/-- **Galois invariance of `a₁`**: for any Moore-57 automorphism `x` with `x ^ p = 1` (`p` prime)
and any `k` with `¬ p ∣ k`, `a₁(x^k) = a₁(x)`. -/
theorem prime_a1_pow_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) {p : ℕ} [Fact p.Prime] (x : Aut G) (hxp : x ^ p = 1)
    {k : ℕ} (hk : ¬ p ∣ k) :
    a1 G (x ^ k) = a1 G x := by
  have htp : x.toEquiv ^ p = 1 := by rw [← toEquiv_pow, hxp]; rfl
  have hgal := trace_perm_pow_mul_idempotent_eq (p := p) x.toEquiv htp k hk (projPos7Rat G)
    (projPos7Rat_idem hG) (permMatrix_comm_projPos7Rat x)
  rw [← toEquiv_pow, trace_perm_mul_projPos7Rat hG (x ^ k),
    trace_perm_mul_projPos7Rat hG x, prime_a0_pow_eq x hxp hk] at hgal
  have hq : (a1 G (x ^ k) : ℚ) = (a1 G x : ℚ) := by linarith
  exact_mod_cast hq

end PrimeOrderGeneral

section OddPrimeClassifications

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: in a star `K_{1, m}` (`1 ≤ m`), the center has degree `m` and every leaf has degree `1`. -/
lemma isStar_center_and_leaf_deg {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {m : ℕ} (hstar : IsStar H m) (hm : 1 ≤ m) :
    ∃ c : W, H.degree c = m ∧ (∀ v : W, v ≠ c → H.degree v = 1) ∧ ∃ l : W, l ≠ c := by
  rcases hstar with ⟨hcard, c, hAdj⟩
  have hdeg_c : H.degree c = m := by
    rw [← H.card_neighborFinset_eq_degree]
    have hN : H.neighborFinset c = Finset.univ.erase c := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true, hAdj c v]
      constructor
      · rintro (⟨_, hv⟩ | ⟨_, hcc⟩)
        · exact hv
        · exact (hcc rfl).elim
      · intro hv; exact Or.inl ⟨trivial, hv⟩
    rw [hN, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hcard]
    omega
  have hdeg_l : ∀ v : W, v ≠ c → H.degree v = 1 := by
    intro v hv
    rw [← H.card_neighborFinset_eq_degree]
    have hN : H.neighborFinset v = {c} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, hAdj v w]
      constructor
      · rintro (⟨hvc, _⟩ | ⟨rfl, _⟩)
        · exact (hv hvc).elim
        · rfl
      · rintro rfl; exact Or.inr ⟨rfl, hv⟩
    rw [hN, Finset.card_singleton]
  have hleaf : ∃ l : W, l ≠ c := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset W) ⊆ {c} := fun w _ => Finset.mem_singleton.mpr (hall w)
    have hle : Fintype.card W ≤ 1 := by simpa using Finset.card_le_card hsub
    omega
  exact ⟨c, hdeg_c, hdeg_l, hleaf⟩

/-- **`p = 3` Classification**: any order-3 automorphism `x` of Moore-57 satisfies `a₁(x) = 0`,
`a₀(x) = 10`, and `Fix(x) ≅ Petersen` (`IsMooreGraph (fixSubgraph G x) 3`). -/
theorem prime3_classification {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x : Aut G) (hx3 : x ^ 3 = 1) (hx : x ≠ 1) :
    a1 G x = 0 ∧ a0 x = 10 ∧ IsMooreGraph (fixSubgraph G x) 3 := by
  -- `a1 = 0` by triangle-freeness: `v ~ x v` yields triangle `v - x v - x^2 v - v`.
  have ha1 : a1 G x = 0 := by
    simp only [a1, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨v, hv⟩ => ?_⟩
    have h1 : G.Adj (x v) (x (x v)) := x.map_rel_iff.mpr hv
    have h2 : G.Adj (x (x v)) v := by
      have h3 := x.map_rel_iff.mpr h1
      have hxxx : x (x (x v)) = v := by
        have := congrFun (congrArg DFunLike.coe hx3) v
        simpa [pow_succ'] using this
      rwa [hxxx] at h3
    exact hG.triangle_free v (x v) (x (x v)) hv h1 h2.symm
  have ha0_mod : a0 x % 3 = 1 := (prime_a0_modEq hG x hx3).symm
  have hdvd15 := prime_trace_neg8_dvd hG x hx3
  rw [ha1] at hdvd15
  rcases fixSubgraph_trichotomy hG x hx with hle1 | ⟨m, hm1, _, hstar⟩ | ⟨d', hd'_mem, hmoore⟩
  · -- `a0 ≤ 1`: `a0 ≡ 1 (mod 3)` forces `a0 = 1`, contradicting `15 ∣ 57`.
    have ha0_1 : a0 x = 1 := by omega
    rw [ha0_1] at hdvd15
    norm_num at hdvd15
  · -- Star `K_{1, m}`: leaf has degree `1 ≢ 0 (mod 3)`.
    obtain ⟨c, _, hdeg_l, l, hl⟩ := isStar_center_and_leaf_deg hstar hm1
    have hmod := prime_fix_deg_modEq hG x hx3 l
    rw [hdeg_l l hl] at hmod
    change 57 % 3 = 1 % 3 at hmod
    omega
  · -- Induced Moore graph `d' ∈ {2, 3, 7}`: `57 ≡ d' [MOD 3]` forces `d' = 3`.
    obtain ⟨z⟩ := hmoore.nonempty
    have hmod := prime_fix_deg_modEq hG x hx3 z
    rw [hmoore.regular z] at hmod
    rcases hd'_mem with rfl | rfl | rfl
    · change 57 % 3 = 2 % 3 at hmod; omega
    · exact ⟨ha1, hmoore.card_eq, hmoore⟩
    · change 57 % 3 = 7 % 3 at hmod; omega

/-- **`p = 5` Classification**: any order-5 automorphism `x` of Moore-57 has fixed subgraph
empty (`a₀ = 0`), a 5-cycle (`IsMooreGraph (fixSubgraph G x) 2`, `a₀ = 5`), or a
Hoffman–Singleton graph (`IsMooreGraph (fixSubgraph G x) 7`, `a₀ = 50`). -/
theorem prime5_classification {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x : Aut G) (hx5 : x ^ 5 = 1) (hx : x ≠ 1) :
    a0 x = 0 ∨ IsMooreGraph (fixSubgraph G x) 2 ∨ IsMooreGraph (fixSubgraph G x) 7 := by
  have ha0_mod : a0 x % 5 = 0 := (prime_a0_modEq hG x hx5).symm
  rcases fixSubgraph_trichotomy hG x hx with hle1 | ⟨m, hm1, _, hstar⟩ | ⟨d', hd'_mem, hmoore⟩
  · left; omega
  · obtain ⟨c, _, hdeg_l, l, hl⟩ := isStar_center_and_leaf_deg hstar hm1
    have hmod := prime_fix_deg_modEq hG x hx5 l
    rw [hdeg_l l hl] at hmod
    change 57 % 5 = 1 % 5 at hmod
    omega
  · obtain ⟨z⟩ := hmoore.nonempty
    have hmod := prime_fix_deg_modEq hG x hx5 z
    rw [hmoore.regular z] at hmod
    rcases hd'_mem with rfl | rfl | rfl
    · exact Or.inr (Or.inl hmoore)
    · change 57 % 5 = 3 % 5 at hmod; omega
    · exact Or.inr (Or.inr hmoore)

/-- Over `𝔽₇`, the operator `I + A - J` on a star `K_{1, m}` with `m ≡ 1 [MOD 7]` and `1 ≤ m`
has exact rank `m - 1`. -/
private lemma star_mod7_rank_eq {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {m : ℕ}
    (hstar : IsStar H m) (hm1 : 1 ≤ m) (hm7 : m % 7 = 1) :
    Module.finrank (ZMod 7)
      (LinearMap.range
        (((1 : Matrix W W (ZMod 7)) + H.adjMatrix (ZMod 7) - allOnes W (ZMod 7)).mulVecLin)) =
      m - 1 := by
  obtain ⟨c, _, _, l₀, hl₀⟩ := isStar_center_and_leaf_deg hstar hm1
  rcases hstar with ⟨hcard, c', hAdj'⟩
  -- Actually extract the exact center from `hstar` directly so `hAdj` uses `c`.
  have hm_zmod : (m : ZMod 7) = 1 := by
    rw [← ZMod.natCast_mod m 7, hm7]; rfl
  let M : Matrix W W (ZMod 7) :=
    (1 : Matrix W W (ZMod 7)) + H.adjMatrix (ZMod 7) - allOnes W (ZMod 7)
  have hl'_ex : ∃ l : W, l ≠ c' := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset W) ⊆ {c'} := fun w _ => Finset.mem_singleton.mpr (hall w)
    have hle : Fintype.card W ≤ 1 := by simpa using Finset.card_le_card hsub
    omega
  obtain ⟨l, hl⟩ := hl'_ex
  -- Entries of `M`: row `c'` is 0; for leaf `i ≠ c'`, `M i j = 0` if `j ∈ {c', i}` and `-1` otherwise.
  have hentry_c : ∀ j : W, M c' j = 0 := by
    intro j
    simp only [M, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, allOnes_apply,
      SimpleGraph.adjMatrix_apply, hAdj' c' j]
    by_cases h : j = c'
    · subst h; simp
    · simp [h, Ne.symm h]
  have hentry_leaf : ∀ i : W, i ≠ c' → ∀ j : W, M i j = if j = c' ∨ j = i then 0 else -1 := by
    intro i hi j
    simp only [M, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, allOnes_apply,
      SimpleGraph.adjMatrix_apply, hAdj' i j]
    by_cases hjc : j = c' <;> by_cases hji : j = i
    · exact (hi (hji.symm.trans hjc)).elim
    · simp [hjc, hi]
    · simp [hji, hi]
    · simp [hjc, hji, hi, Ne.symm hji]
  -- Characterize `ker M.mulVecLin`: `v ∈ ker` iff `v` is constant on all leaves `i ≠ c'`.
  have hker_iff : ∀ v : W → ZMod 7, M.mulVecLin v = 0 ↔
      ∀ i : W, i ≠ c' → v i = v l := by
    intro v
    have hmul_leaf : ∀ i : W, i ≠ c' →
        (M *ᵥ v) i = v i - ∑ j ∈ Finset.univ.erase c', v j := by
      intro i hi
      rw [Matrix.mulVec, dotProduct]
      have h1 : (∑ j : W, M i j * v j) = ∑ j ∈ Finset.univ.erase c', M i j * v j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c')]
        simp [hentry_leaf i hi c']
      rw [h1]
      have hi_mem : i ∈ Finset.univ.erase c' := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ (fun j => v j) hi_mem]
      have hrest : ∑ j ∈ (Finset.univ.erase c').erase i, M i j * v j =
          ∑ j ∈ (Finset.univ.erase c').erase i, (-v j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hjc : j ≠ c' := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
        simp [hentry_leaf i hi j, hjc, hji]
      rw [hrest, hentry_leaf i hi i, Finset.sum_neg_distrib]
      simp only [or_true, ↓reduceIte, zero_mul, zero_add]
      ring
    constructor
    · intro hv i hi
      have hi0 : (M *ᵥ v) i = 0 := congrFun hv i
      have hl0 : (M *ᵥ v) l = 0 := congrFun hv l
      rw [hmul_leaf i hi, sub_eq_zero] at hi0
      rw [hmul_leaf l hl, sub_eq_zero] at hl0
      exact hi0.trans hl0.symm
    · intro hconst
      funext i
      by_cases hi : i = c'
      · subst hi
        simp [Matrix.mulVec, dotProduct, hentry_c]
      · change (M *ᵥ v) i = 0
        rw [hmul_leaf i hi, hconst i hi]
        have hsum : ∑ j ∈ Finset.univ.erase c', v j = (m : ZMod 7) * v l := by
          rw [Finset.sum_congr rfl (fun j hj => hconst j (Finset.mem_erase.mp hj).1),
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c'), Finset.card_univ,
            hcard, nsmul_eq_mul]
          simp
        rw [hsum, hm_zmod, one_mul, sub_self]
  -- Construct an explicit linear equivalence `ker M.mulVecLin ≃ₗ[ZMod 7] (ZMod 7 × ZMod 7)`.
  let e : LinearMap.ker M.mulVecLin ≃ₗ[ZMod 7] (ZMod 7 × ZMod 7) :=
    { toFun := fun v => (v.1 c', v.1 l)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ⟨fun w => if w = c' then p.1 else p.2,
        LinearMap.mem_ker.mpr ((hker_iff _).mpr (fun i hi => by simp [hi, hl]))⟩
      left_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext; funext w
        by_cases hw : w = c'
        · simp [hw]
        · simp [hw, ((hker_iff v).mp (LinearMap.mem_ker.mp hv)) w hw]
      right_inv := fun ⟨a, b⟩ => by simp [hl] }
  have hker_dim : Module.finrank (ZMod 7) (LinearMap.ker M.mulVecLin) = 2 := by
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi] at hrn
  change Module.finrank (ZMod 7) (LinearMap.range M.mulVecLin) = m - 1
  omega

/-- **`p = 7` Classification**: any order-7 automorphism `x` of Moore-57 fixes a star `K_{1, m}`
(`a₀ = m + 1`), satisfies `a₁(x) = 7 a₀(x) + 35`, and has `a₀(x) ∈ {2, 9, 16, 23, 30, 37}`. -/
theorem prime7_classification {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x : Aut G) (hx7 : x ^ 7 = 1) (hx : x ≠ 1) :
    (∃ m : ℕ, 1 ≤ m ∧ IsStar (fixSubgraph G x) m) ∧
    a1 G x = 7 * a0 x + 35 ∧
    (a0 x = 2 ∨ a0 x = 9 ∨ a0 x = 16 ∨ a0 x = 23 ∨ a0 x = 30 ∨ a0 x = 37) := by
  have ha0_mod : a0 x % 7 = 2 := (prime_a0_modEq hG x hx7).symm
  -- Step 1: Trichotomy forces `Fix(x)` to be a star `K_{1, m}` with `m ≡ 1 [MOD 7]`.
  have hstar_ex : ∃ m : ℕ, 1 ≤ m ∧ m ≤ 57 ∧ IsStar (fixSubgraph G x) m := by
    rcases fixSubgraph_trichotomy hG x hx with hle1 | hstar | ⟨d', hd'_mem, hmoore⟩
    · omega
    · exact hstar
    · obtain ⟨z⟩ := hmoore.nonempty
      have hmod := prime_fix_deg_modEq hG x hx7 z
      rw [hmoore.regular z] at hmod
      rcases hd'_mem with rfl | rfl | rfl <;>
        (change 57 % 7 = _ % 7 at hmod; omega)
  rcases hstar_ex with ⟨m, hm1, hm57, hstar⟩
  have ha0_eq : a0 x = m + 1 := hstar.1
  have hm7 : m % 7 = 1 := by omega
  -- Step 2: Trace–Rank at `p = 7`, `N = 750` gives `a₁(x) = 7 a₀(x) + 35`.
  have ht7 : x.toEquiv ^ 7 = 1 := by rw [← toEquiv_pow, hx7]; rfl
  have h7ndvd : ¬ ((7 : ℕ) : ℤ) ∣ 750 := by norm_num
  have htr_rank := trace_perm_mul_idempotent_eq_finrank (p := 7) (N := 750) h7ndvd
    x.toEquiv ht7 (projPos7Away G) (projPos7Away_idem hG) (permMatrix_comm_projPos7Away x)
  rw [show (projPos7Away G).map (awayToRat 750 _) = projPos7Rat G from rfl,
    trace_perm_mul_projPos7Rat hG x] at htr_rank
  have hsub_eq :
      ((projPos7Away G).map (awayToZMod 7 750 h7ndvd)).submatrix Subtype.val Subtype.val =
        (1 : Matrix _ _ (ZMod 7)) + (fixSubgraph G x).adjMatrix (ZMod 7) - allOnes _ (ZMod 7) := by
    rw [projPos7_mod_seven]
    ext u v
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
      allOnes_apply, SimpleGraph.adjMatrix_apply]
    have hiff : (u.1 = v.1) ↔ (u = v) := ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
    have hadj_iff : (fixSubgraph G x).Adj u v ↔ G.Adj u.1 v.1 := Iff.rfl
    by_cases huv : u = v <;> by_cases hadj : G.Adj u.1 v.1 <;> simp [huv, hiff, hadj, hadj_iff]
  change (8 * (a0 x : ℚ) + (a1 G x : ℚ) - 65) / 15 =
    (Module.finrank (ZMod 7)
      (LinearMap.range
        (((projPos7Away G).map (awayToZMod 7 750 h7ndvd)).submatrix
          (Subtype.val : { v : V // x v = v } → V)
          (Subtype.val : { v : V // x v = v } → V)).mulVecLin) : ℚ) at htr_rank
  rw [hsub_eq, star_mod7_rank_eq (fixSubgraph G x) hstar hm1 hm7] at htr_rank
  have ha1_eq : a1 G x = 7 * a0 x + 35 := by
    have hq : 8 * (a0 x : ℚ) + (a1 G x : ℚ) - 65 = 15 * ((m - 1 : ℕ) : ℚ) := by linarith
    have hZ : 8 * (a0 x : ℤ) + (a1 G x : ℤ) - 65 = 15 * ((m - 1 : ℕ) : ℤ) := by exact_mod_cast hq
    omega
  -- Step 3: Disjointness of `S₁(x), S₁(x²), S₁(x³)` inside `W = V \ (F ∪ U)` gives `a₀ ≤ 40`.
  let Fset : Finset V := Finset.univ.filter (fun v => x v = v)
  let Uset : Finset V := Fset.biUnion (fun z => G.neighborFinset z \ Fset)
  let Wset : Finset V := Finset.univ \ (Fset ∪ Uset)
  have hF_card : Fset.card = a0 x := by simp [Fset, a0, Fintype.card_subtype]
  have hU_disj : (Fset : Set V).PairwiseDisjoint (fun z => G.neighborFinset z \ Fset) := by
    intro z₁ hz₁ z₂ hz₂ hne
    change Disjoint (G.neighborFinset z₁ \ Fset) (G.neighborFinset z₂ \ Fset)
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hz1 : x z₁ = z₁ := (Finset.mem_filter.mp hz₁).2
    have hz2 : x z₂ = z₂ := (Finset.mem_filter.mp hz₂).2
    have h1 : G.Adj z₁ u := (SimpleGraph.mem_neighborFinset G z₁ u).mp (Finset.mem_sdiff.mp hu1).1
    have h2 : G.Adj z₂ u := (SimpleGraph.mem_neighborFinset G z₂ u).mp (Finset.mem_sdiff.mp hu2).1
    have h1x : G.Adj z₁ (x u) := by have := x.map_rel_iff.mpr h1; rwa [hz1] at this
    have h2x : G.Adj z₂ (x u) := by have := x.map_rel_iff.mpr h2; rwa [hz2] at this
    have hxu : x u = u := hG.common_neighbor_unique hne h1x h2x h1 h2
    exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hxu⟩)
  have hU_card : Uset.card = 55 * m + 57 := by
    rw [Finset.card_biUnion hU_disj]
    have hsplit : ∀ z ∈ Fset, (G.neighborFinset z \ Fset).card + (G.neighborFinset z ∩ Fset).card = 57 := by
      intro z _
      rw [Finset.card_sdiff_add_card_inter, G.card_neighborFinset_eq_degree, hG.regular z]
    have hsum_deg : ∑ z ∈ Fset, (G.neighborFinset z ∩ Fset).card =
        ∑ z : { v : V // x v = v }, (fixSubgraph G x).degree z := by
      refine Finset.sum_bij (fun z hz => (⟨z, (Finset.mem_filter.mp hz).2⟩ : { v : V // x v = v }))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun z _ => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ z.1, z.2⟩, rfl⟩) ?_
      intro z hz
      rw [← (fixSubgraph G x).card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2⟩) ?_ ?_ ?_
      · intro w hw
        exact (SimpleGraph.mem_neighborFinset (fixSubgraph G x) ⟨z, (Finset.mem_filter.mp hz).2⟩ _).mpr
          ((SimpleGraph.mem_neighborFinset G z w).mp (Finset.mem_inter.mp hw).1)
      · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
      · intro y hy
        exact ⟨y.1, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G z y.1).mpr
            ((SimpleGraph.mem_neighborFinset (fixSubgraph G x) ⟨z, (Finset.mem_filter.mp hz).2⟩ y).mp hy),
           Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩, rfl⟩
    have htwo_e : ∑ z : { v : V // x v = v }, (fixSubgraph G x).degree z = 2 * m := by
      obtain ⟨c, hdeg_c, hdeg_l, _, _⟩ := isStar_center_and_leaf_deg hstar hm1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), hdeg_c,
        Finset.sum_congr rfl (fun z hz => hdeg_l z (Finset.mem_erase.mp hz).1),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
        hstar.1, smul_eq_mul, mul_one]
      omega
    have htot : (∑ z ∈ Fset, (G.neighborFinset z \ Fset).card) +
        (∑ z ∈ Fset, (G.neighborFinset z ∩ Fset).card) = 57 * a0 x := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hsplit, Finset.sum_const, hF_card,
        smul_eq_mul, mul_comm]
    omega
  have hFU_disj : Disjoint Fset Uset := by
    rw [Finset.disjoint_right]
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨_, _, hu'⟩
    exact (Finset.mem_sdiff.mp hu').2
  have hW_card : Wset.card = 3248 - 56 * a0 x := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hG.card_eq,
      Finset.card_union_of_disjoint hFU_disj, hF_card, hU_card]
    omega
  let S : ℕ → Finset V := fun k => Finset.univ.filter (fun v => G.Adj v ((x ^ k) v))
  have hS_sub : ∀ k : ℕ, S k ⊆ Wset := by
    intro k v hv
    have hadj : G.Adj v ((x ^ k) v) := (Finset.mem_filter.mp hv).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
    intro hmem
    rcases Finset.mem_union.mp hmem with hvF | hvU
    · have hfix : x v = v := (Finset.mem_filter.mp hvF).2
      have hpow : ∀ n : ℕ, (x ^ n) v = v := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ']; change x ((x ^ n) v) = v; rw [ih, hfix]
      rw [hpow k] at hadj
      exact G.loopless.irrefl v hadj
    · rcases Finset.mem_biUnion.mp hvU with ⟨z, hzF, hvz⟩
      have hz_fix : x z = z := (Finset.mem_filter.mp hzF).2
      have hzv : G.Adj z v := (SimpleGraph.mem_neighborFinset G z v).mp (Finset.mem_sdiff.mp hvz).1
      have hpowz : ∀ n : ℕ, (x ^ n) z = z := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ']; change x ((x ^ n) z) = z; rw [ih, hz_fix]
      have hzkv : G.Adj z ((x ^ k) v) := by
        have := (x ^ k).map_rel_iff.mpr hzv
        rwa [hpowz k] at this
      exact hG.triangle_free z v ((x ^ k) v) hzv hadj hzkv
  have hS12 : Disjoint (S 1) (S 2) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have ha1' : G.Adj v (x v) := by simpa [S] using (Finset.mem_filter.mp h1).2
    have ha2' : G.Adj v ((x ^ 2) v) := (Finset.mem_filter.mp h2).2
    have h12 : G.Adj (x v) ((x ^ 2) v) := by
      have := x.map_rel_iff.mpr ha1'
      simpa [pow_two] using this
    exact hG.triangle_free v (x v) ((x ^ 2) v) ha1' h12 ha2'
  have hS23 : Disjoint (S 2) (S 3) := by
    rw [Finset.disjoint_left]
    intro v h2 h3
    have ha2' : G.Adj v ((x ^ 2) v) := (Finset.mem_filter.mp h2).2
    have ha3' : G.Adj v ((x ^ 3) v) := (Finset.mem_filter.mp h3).2
    have h24 : G.Adj ((x ^ 2) v) ((x ^ 4) v) := by
      have h := (x ^ 2).map_rel_iff.mpr ha2'
      have h4 : (x ^ 2) ((x ^ 2) v) = (x ^ 4) v := by
        change (x ^ 2 * x ^ 2) v = (x ^ 4) v
        rw [← pow_add]
      rwa [h4] at h
    have h40 : G.Adj ((x ^ 4) v) v := by
      have := (x ^ 4).map_rel_iff.mpr ha3'
      have h7 : (x ^ 4) ((x ^ 3) v) = v := by
        change (x ^ 4 * x ^ 3) v = v
        rw [← pow_add, show 4 + 3 = 7 by rfl, hx7]; rfl
      rwa [h7] at this
    exact hG.triangle_free v ((x ^ 2) v) ((x ^ 4) v) ha2' h24 h40.symm
  have hS13 : Disjoint (S 1) (S 3) := by
    rw [Finset.disjoint_left]
    intro v h1 h3
    have ha1' : G.Adj v (x v) := by simpa [S] using (Finset.mem_filter.mp h1).2
    have ha3' : G.Adj v ((x ^ 3) v) := (Finset.mem_filter.mp h3).2
    have hv_ne : x v ≠ v := fun h => by rw [h] at ha1'; exact G.loopless.irrefl v ha1'
    have hv_ne_2 : v ≠ (x ^ 2) v := fun h => hv_ne (prime_pow_fix_imp_fix x hx7 (by decide) h.symm)
    have h12 : G.Adj (x v) ((x ^ 2) v) := by
      have := x.map_rel_iff.mpr ha1'; simpa [pow_two] using this
    have h23 : G.Adj ((x ^ 2) v) ((x ^ 3) v) := by
      have h := (x ^ 2).map_rel_iff.mpr ha1'
      have h3 : (x ^ 2) (x v) = (x ^ 3) v := by
        change (x ^ 2 * x) v = (x ^ 3) v
        rw [← pow_succ]
      rwa [h3] at h
    have h1_eq_3 : x v = (x ^ 3) v := hG.common_neighbor_unique hv_ne_2 ha1' h12.symm ha3' h23
    have hfix2 : (x ^ 2) v = v := by
      apply x.injective
      change (x * x ^ 2) v = x v
      rw [← pow_succ']
      exact h1_eq_3.symm
    exact hv_ne_2 hfix2.symm
  have hS_card : ∀ k : ℕ, ¬ 7 ∣ k → (S k).card = a1 G x := by
    intro k hk
    have h1 : (S k).card = a1 G (x ^ k) := by simp [S, a1, Fintype.card_subtype]
    rw [h1, prime_a1_pow_eq hG x hx7 hk]
  have hle_W : (S 1).card + (S 2).card + (S 3).card ≤ Wset.card := by
    have hsub : (S 1 ∪ S 2) ∪ S 3 ⊆ Wset :=
      Finset.union_subset (Finset.union_subset (hS_sub 1) (hS_sub 2)) (hS_sub 3)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hS13, hS23⟩),
      Finset.card_union_of_disjoint hS12] at hcard
    exact hcard
  rw [hS_card 1 (by decide), hS_card 2 (by decide), hS_card 3 (by decide), hW_card, ha1_eq] at hle_W
  refine ⟨⟨m, hm1, hstar⟩, ha1_eq, ?_⟩
  omega

/-- **`p = 11` Classification**: any order-11 automorphism `x` of Moore-57 satisfies `a₀(x) = 5`,
`Fix(x) ≅ C₅` (`IsMooreGraph (fixSubgraph G x) 2`), and `a₁(x) = 55`. -/
theorem prime11_classification {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x : Aut G) (hx11 : x ^ 11 = 1) (hx : x ≠ 1) :
    a0 x = 5 ∧ a1 G x = 55 ∧ IsMooreGraph (fixSubgraph G x) 2 := by
  have ha0_mod : a0 x % 11 = 5 := (prime_a0_modEq hG x hx11).symm
  have hC5 : IsMooreGraph (fixSubgraph G x) 2 := by
    rcases fixSubgraph_trichotomy hG x hx with hle1 | ⟨m, hm1, _, hstar⟩ | ⟨d', hd'_mem, hmoore⟩
    · omega
    · obtain ⟨_, _, hdeg_l, l, hl⟩ := isStar_center_and_leaf_deg hstar hm1
      have hmod := prime_fix_deg_modEq hG x hx11 l
      rw [hdeg_l l hl] at hmod
      change 57 % 11 = 1 % 11 at hmod
      omega
    · obtain ⟨z⟩ := hmoore.nonempty
      have hmod := prime_fix_deg_modEq hG x hx11 z
      rw [hmoore.regular z] at hmod
      rcases hd'_mem with rfl | rfl | rfl
      · exact hmoore
      · change 57 % 11 = 3 % 11 at hmod; omega
      · change 57 % 11 = 7 % 11 at hmod; omega
  have ha0_5 : a0 x = 5 := hC5.card_eq
  -- Trace–Rank at `p = 11`, `N = 750` (and `5 < 11` gives rank = `(trace E_7|_F mod 11).val = 2`).
  have ht11 : x.toEquiv ^ 11 = 1 := by rw [← toEquiv_pow, hx11]; rfl
  have h11ndvd : ¬ ((11 : ℕ) : ℤ) ∣ 750 := by norm_num
  have htr_rank := trace_perm_mul_idempotent_eq_finrank (p := 11) (N := 750) h11ndvd
    x.toEquiv ht11 (projPos7Away G) (projPos7Away_idem hG) (permMatrix_comm_projPos7Away x)
  rw [show (projPos7Away G).map (awayToRat 750 _) = projPos7Rat G from rfl,
    trace_perm_mul_projPos7Rat hG x, ha0_5] at htr_rank
  let M : Matrix { v : V // x v = v } { v : V // x v = v } (ZMod 11) :=
    ((projPos7Away G).map (awayToZMod 11 750 h11ndvd)).submatrix Subtype.val Subtype.val
  have hM_idem : M * M = M := by
    have hE_idem :
        (projPos7Away G).map (awayToZMod 11 750 h11ndvd) *
          (projPos7Away G).map (awayToZMod 11 750 h11ndvd) =
        (projPos7Away G).map (awayToZMod 11 750 h11ndvd) := by
      simpa [Matrix.map_mul] using
        congrArg (Matrix.map · (awayToZMod 11 750 h11ndvd)) (projPos7Away_idem hG)
    have hE_comm :
        permMatrix (ZMod 11) x.toEquiv * (projPos7Away G).map (awayToZMod 11 750 h11ndvd) =
          (projPos7Away G).map (awayToZMod 11 750 h11ndvd) * permMatrix (ZMod 11) x.toEquiv := by
      simpa [Matrix.map_mul, permMatrix_map] using
        congrArg (Matrix.map · (awayToZMod 11 750 h11ndvd)) (permMatrix_comm_projPos7Away x)
    -- Wait: check if `(M * M) u v = M u v` using `x`-invariance of `E`!
    ext u v
    have hfull := congrFun (congrFun hE_idem u.1) v.1
    rw [Matrix.mul_apply] at hfull ⊢
    -- Terms with `k ∉ Fix(x)` sum to `0` mod 11 because each non-fixed orbit of size 11 has constant summand!
    let E11 := (projPos7Away G).map (awayToZMod 11 750 h11ndvd)
    have hE_invar : ∀ a b : V, E11 (x a) (x b) = E11 a b := by
      intro a b
      exact ((permMatrix_comm_iff x.toEquiv E11).mp hE_comm) a b
    have hterm_inv : ∀ k : V, E11 u.1 (x k) * E11 (x k) v.1 = E11 u.1 k * E11 k v.1 := by
      intro k
      have h1 : E11 u.1 (x k) = E11 u.1 k := by
        have := hE_invar u.1 k; rwa [u.2] at this
      have h2 : E11 (x k) v.1 = E11 k v.1 := by
        have := hE_invar k v.1; rwa [v.2] at this
      rw [h1, h2]
    let Fset : Finset V := Finset.univ.filter (fun k => x k = k)
    let Mset : Finset V := Finset.univ.filter (fun k => x k ≠ k)
    have hsplit : ∑ k : V, E11 u.1 k * E11 k v.1 =
        (∑ k ∈ Fset, E11 u.1 k * E11 k v.1) + (∑ k ∈ Mset, E11 u.1 k * E11 k v.1) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => x k = k)]
    have hM_zero : ∑ k ∈ Mset, E11 u.1 k * E11 k v.1 = 0 := by
      -- Partition `Mset` into 11-orbits; on each orbit, summand is constant, so sum = `11 * c = 0`!
      let orb : V → Finset V := fun w => Finset.univ.image (fun j : ZMod 11 => (x ^ j.val) w)
      have horb_card : ∀ w ∈ Mset, (orb w).card = 11 := by
        intro w hw
        have hw_ne : x w ≠ w := (Finset.mem_filter.mp hw).2
        have hinj : Function.Injective (fun j : ZMod 11 => (x ^ j.val) w) := by
          intro a b hab
          by_contra hne
          have hd_ne : (b - a : ZMod 11) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          have hd_ndvd : ¬ 11 ∣ (b - a).val := fun hd => hd_ne (by
            rw [← ZMod.natCast_zmod_val (b - a)]
            exact (ZMod.natCast_eq_zero_iff _ 11).mpr hd)
          have hfix : (x ^ (b - a).val) w = w := by
            have h1 : (x ^ (a.val + (b - a).val)) w = (x ^ b.val) w := by
              rw [← pow_mod_eq x hx11]
              have hcast : (((a.val + (b - a).val : ℕ) : ZMod 11)) = b := by push_cast; simp
              have hval := congrArg ZMod.val hcast
              simpa [ZMod.val_natCast] using hval ▸ rfl
            rw [pow_add] at h1
            exact (x ^ a.val).injective (h1.trans hab.symm)
          exact hw_ne (prime_pow_fix_imp_fix x hx11 hd_ndvd hfix)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
      have horb_eq : ∀ {a b : V}, a ∈ orb b → orb a = orb b := by
        intro a b ha
        rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
        ext w
        simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨j + k, by rw [ZMod.val_add, pow_mod_eq x hx11, pow_add]; rfl⟩
        · rintro ⟨j, rfl⟩
          refine ⟨j - k, ?_⟩
          have h1 : (x ^ ((j - k).val + k.val)) b = (x ^ j.val) b := by
            rw [← pow_mod_eq x hx11]
            have hcast : ((((j - k).val + k.val : ℕ) : ZMod 11)) = j := by push_cast; simp
            have hval := congrArg ZMod.val hcast
            rw [ZMod.val_natCast] at hval
            exact hval ▸ rfl
          rw [pow_add] at h1
          exact h1
      have horb_sub : ∀ w ∈ Mset, orb w ⊆ Mset := by
        intro w hw y hy
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        have hw_ne : x w ≠ w := (Finset.mem_filter.mp hw).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfix => ?_⟩
        have hcomm : x ((x ^ j.val) w) = (x ^ j.val) (x w) := by
          change (x * x ^ j.val) w = (x ^ j.val * x) w; rw [pow_mul_comm']
        rw [hcomm] at hfix
        exact hw_ne ((x ^ j.val).injective hfix)
      let O := Mset.image orb
      have hO_disj : (O : Set (Finset V)).PairwiseDisjoint id := by
        intro A hA B hB hAB
        change Disjoint A B
        rw [Finset.disjoint_left]
        intro y hyA hyB
        rcases Finset.mem_image.mp hA with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hB with ⟨b, _, rfl⟩
        exact hAB ((horb_eq hyA).symm.trans (horb_eq hyB))
      have hM_eq : O.biUnion id = Mset := by
        ext w
        simp only [Finset.mem_biUnion, id_eq, O, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, hw⟩; exact horb_sub y hy hw
        · intro hw; exact ⟨orb w, ⟨w, hw, rfl⟩, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩⟩
      rw [← hM_eq, Finset.sum_biUnion hO_disj]
      refine Finset.sum_eq_zero fun A hA => ?_
      rcases Finset.mem_image.mp hA with ⟨w, hw, rfl⟩
      have hconst : ∀ y ∈ orb w, E11 u.1 y * E11 y v.1 = E11 u.1 w * E11 w v.1 := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        induction j.val with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ']
          change E11 u.1 (x ((x ^ n) w)) * E11 (x ((x ^ n) w)) v.1 = _
          rw [hterm_inv, ih]
      dsimp only [id_eq]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, horb_card w hw, nsmul_eq_mul]
      have h11_0 : ((11 : ℕ) : ZMod 11) = 0 := by decide
      rw [h11_0, zero_mul]
    have hF_sum : ∑ k ∈ Fset, E11 u.1 k * E11 k v.1 =
        ∑ k : { v : V // x v = v }, M u k * M k v := by
      refine Finset.sum_bij (fun k hk => (⟨k, (Finset.mem_filter.mp hk).2⟩ : { v : V // x v = v }))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun k _ => ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ k.1, k.2⟩, rfl⟩) (fun _ _ => rfl)
    rw [hsplit, hM_zero, add_zero, hF_sum] at hfull
    exact hfull
  have htr_M : Matrix.trace M = 2 := by
    let inv750 : Localization.Away (750 : ℤ) :=
      IsLocalization.Away.invSelf (S := Localization.Away (750 : ℤ)) (750 : ℤ)
    have hinv : awayToZMod 11 750 h11ndvd inv750 = 6 := by
      have hmul := congrArg (awayToZMod 11 750 h11ndvd)
        (IsLocalization.Away.mul_invSelf (S := Localization.Away (750 : ℤ)) (750 : ℤ))
      simp only [map_mul, map_one] at hmul
      have h750 : awayToZMod 11 750 h11ndvd (algebraMap ℤ _ 750) = 2 := by
        rw [awayToZMod_algebraMap]; decide
      rw [h750] at hmul
      have h6 : (6 : ZMod 11) * 2 = 1 := by decide
      calc
        awayToZMod 11 750 h11ndvd inv750
          = (6 * 2) * awayToZMod 11 750 h11ndvd inv750 := by rw [h6, one_mul]
        _ = 6 * (2 * awayToZMod 11 750 h11ndvd inv750) := mul_assoc _ _ _
        _ = 6 := by rw [hmul, mul_one]
    have hdiag : ∀ u : { v : V // x v = v }, M u u = 7 := by
      intro u
      simp only [M, Matrix.submatrix_apply, projPos7Away, Matrix.map_apply, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, allOnes_apply, smul_eq_mul,
        SimpleGraph.adjMatrix_apply, map_mul, map_sub, map_add, map_ofNat, map_one]
      simp only [↓reduceIte, G.loopless.irrefl u.1, map_one, map_zero, mul_one, mul_zero, add_zero]
      change awayToZMod 11 750 h11ndvd inv750 * ((400 : ZMod 11) - 1) = 7
      rw [hinv]
      decide
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ]
    change (a0 x) • (7 : ZMod 11) = 2
    rw [ha0_5]
    decide
  have hrank := finrank_idempotent_zmod_eq_val_trace (p := 11) M hM_idem (by
    change a0 x < 11; omega)
  rw [htr_M] at hrank
  change (8 * (5 : ℚ) + (a1 G x : ℚ) - 65) / 15 =
    (Module.finrank (ZMod 11) (LinearMap.range M.mulVecLin) : ℚ) at htr_rank
  rw [hrank] at htr_rank
  have hval2 : (2 : ZMod 11).val = 2 := by decide
  rw [hval2] at htr_rank
  have ha1 : a1 G x = 55 := by
    have hq : (a1 G x : ℚ) = 55 := by linarith
    exact_mod_cast hq
  exact ⟨ha0_5, ha1, hC5⟩

/-- **`p = 13` Classification**: any order-13 automorphism `x` of Moore-57 is fixed-point-free
(`a₀(x) = 0`) and satisfies `a₁(x) = 65`. -/
theorem prime13_classification {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x : Aut G) (hx13 : x ^ 13 = 1) (hx : x ≠ 1) :
    a0 x = 0 ∧ a1 G x = 65 := by
  have ha0_mod : a0 x % 13 = 0 := (prime_a0_modEq hG x hx13).symm
  have ha0_0 : a0 x = 0 := by
    rcases fixSubgraph_trichotomy hG x hx with hle1 | ⟨m, hm1, _, hstar⟩ | ⟨d', hd'_mem, hmoore⟩
    · omega
    · obtain ⟨_, _, hdeg_l, l, hl⟩ := isStar_center_and_leaf_deg hstar hm1
      have hmod := prime_fix_deg_modEq hG x hx13 l
      rw [hdeg_l l hl] at hmod
      change 57 % 13 = 1 % 13 at hmod
      omega
    · obtain ⟨z⟩ := hmoore.nonempty
      have hmod := prime_fix_deg_modEq hG x hx13 z
      rw [hmoore.regular z] at hmod
      rcases hd'_mem with rfl | rfl | rfl <;> (change 57 % 13 = _ % 13 at hmod; omega)
  have ht13 : x.toEquiv ^ 13 = 1 := by rw [← toEquiv_pow, hx13]; rfl
  have h13ndvd : ¬ ((13 : ℕ) : ℤ) ∣ 750 := by norm_num
  obtain ⟨r, hr_le, htr⟩ := trace_perm_mul_idempotent_nat (p := 13) (N := 750) h13ndvd
    x.toEquiv ht13 (projPos7Away G) (projPos7Away_idem hG) (permMatrix_comm_projPos7Away x)
  have hr0 : r = 0 := by
    change r ≤ a0 x at hr_le
    omega
  rw [show (projPos7Away G).map (awayToRat 750 _) = projPos7Rat G from rfl,
    trace_perm_mul_projPos7Rat hG x, ha0_0, hr0] at htr
  have ha1 : a1 G x = 65 := by
    have hq : (a1 G x : ℚ) = 65 := by linarith
    exact_mod_cast hq
  exact ⟨ha0_0, ha1⟩

/-- **`p = 19` Classification**: any order-19 automorphism `x` of Moore-57 fixes a unique vertex
(`a₀(x) = 1`) and satisfies `a₁(x) = 57`. -/
theorem prime19_classification {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x : Aut G) (hx19 : x ^ 19 = 1) (hx : x ≠ 1) :
    a0 x = 1 ∧ a1 G x = 57 := by
  have ha0_mod : a0 x % 19 = 1 := (prime_a0_modEq hG x hx19).symm
  have ha0_1 : a0 x = 1 := by
    rcases fixSubgraph_trichotomy hG x hx with hle1 | ⟨m, hm1, _, hstar⟩ | ⟨d', hd'_mem, hmoore⟩
    · omega
    · obtain ⟨_, _, hdeg_l, l, hl⟩ := isStar_center_and_leaf_deg hstar hm1
      have hmod := prime_fix_deg_modEq hG x hx19 l
      rw [hdeg_l l hl] at hmod
      change 57 % 19 = 1 % 19 at hmod
      omega
    · obtain ⟨z⟩ := hmoore.nonempty
      have hmod := prime_fix_deg_modEq hG x hx19 z
      rw [hmoore.regular z] at hmod
      rcases hd'_mem with rfl | rfl | rfl <;> (change 57 % 19 = _ % 19 at hmod; omega)
  have ht19 : x.toEquiv ^ 19 = 1 := by rw [← toEquiv_pow, hx19]; rfl
  have h19ndvd : ¬ ((19 : ℕ) : ℤ) ∣ 750 := by norm_num
  have htr_rank := trace_perm_mul_idempotent_eq_finrank (p := 19) (N := 750) h19ndvd
    x.toEquiv ht19 (projPos7Away G) (projPos7Away_idem hG) (permMatrix_comm_projPos7Away x)
  rw [show (projPos7Away G).map (awayToRat 750 _) = projPos7Rat G from rfl,
    trace_perm_mul_projPos7Rat hG x, ha0_1] at htr_rank
  -- On the 1-vertex fixed set `{u}`, the `(u, u)` entry of `E_7 mod 19` is `(400 - 1)/750 = 399/750 = 0`!
  let M : Matrix { v : V // x v = v } { v : V // x v = v } (ZMod 19) :=
    ((projPos7Away G).map (awayToZMod 19 750 h19ndvd)).submatrix Subtype.val Subtype.val
  have hM_zero : M = 0 := by
    ext u v
    have huv : u = v := by
      have : Subsingleton { v : V // x v = v } := Fintype.card_le_one_iff_subsingleton.mp (by
        change a0 x ≤ 1; omega)
      exact Subsingleton.elim u v
    subst huv
    simp only [M, Matrix.submatrix_apply, projPos7Away, Matrix.map_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, allOnes_apply, smul_eq_mul,
      SimpleGraph.adjMatrix_apply, map_mul, map_sub, map_add, map_ofNat, map_one, Matrix.zero_apply]
    simp only [↓reduceIte, G.loopless.irrefl u.1, map_one, map_zero, mul_one, mul_zero, add_zero]
    have h399 : (400 : ZMod 19) - 1 = 0 := by decide
    rw [h399, mul_zero]
  change (8 * (1 : ℚ) + (a1 G x : ℚ) - 65) / 15 =
    (Module.finrank (ZMod 19) (LinearMap.range M.mulVecLin) : ℚ) at htr_rank
  rw [hM_zero, Matrix.mulVecLin_zero, LinearMap.range_zero, finrank_bot] at htr_rank
  have ha1 : a1 G x = 57 := by
    have hq : (a1 G x : ℚ) = 57 := by linarith
    exact_mod_cast hq
  exact ⟨ha0_1, ha1⟩

end OddPrimeClassifications

section CompositeExclusions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `x` (prime order `p`, `x ^ p = 1`) commutes with `y`, then `a₀(y) ≡ |Fix(x) ∩ Fix(y)| [MOD p]`. -/
lemma commute_a0_modEq {G : SimpleGraph V} {p : ℕ} [Fact p.Prime]
    (x y : Aut G) (hxp : x ^ p = 1) (hcomm : x * y = y * x) :
    a0 y ≡ (Finset.univ.filter (fun v => y v = v ∧ x v = v)).card [MOD p] := by
  let Fy : Finset V := Finset.univ.filter (fun v => y v = v)
  have hinv : ∀ v ∈ Fy, x v ∈ Fy := by
    intro v hv
    have hyv : y v = v := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hxy := congrFun (congrArg DFunLike.coe hcomm) v
    change x (y v) = y (x v) at hxy
    rw [hyv] at hxy
    exact hxy.symm
  have h := prime_invariant_card_modEq x hxp Fy hinv
  have hcard : Fy.card = a0 y := by simp [Fy, a0, Fintype.card_subtype]
  have hfilt : Fy.filter (fun v => x v = v) = Finset.univ.filter (fun v => y v = v ∧ x v = v) := by
    ext v; simp [Fy]
  rwa [hcard, hfilt] at h

/-- Any automorphism `y` commuting with an order-13 automorphism `x` of Moore-57 satisfies `13 ∣ a₀(y)`. -/
theorem c13_commute_dvd_a0 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x y : Aut G) (hx13 : x ^ 13 = 1) (hx : x ≠ 1)
    (hcomm : x * y = y * x) :
    13 ∣ a0 y := by
  have h0 := (prime13_classification hG x hx13 hx).1
  have hmod := commute_a0_modEq x y hx13 hcomm
  have hempty : Finset.univ.filter (fun v => y v = v ∧ x v = v) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v _ ⟨_, hxv⟩
    have hpos : 0 < a0 x := Fintype.card_pos_iff.mpr ⟨⟨v, hxv⟩⟩
    omega
  rw [hempty, Finset.card_empty] at hmod
  exact Nat.dvd_of_mod_eq_zero hmod

/-- `C₁₃` cannot commute with an order-3 automorphism in Moore-57. -/
theorem c13_no_commute_prime3 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x y : Aut G) (hx13 : x ^ 13 = 1) (hx : x ≠ 1)
    (hy3 : y ^ 3 = 1) (hy : y ≠ 1) (hcomm : x * y = y * x) : False := by
  have hdvd := c13_commute_dvd_a0 hG x y hx13 hx hcomm
  have ha0 := (prime3_classification hG y hy3 hy).2.1
  rw [ha0] at hdvd
  omega

/-- `C₁₃` cannot commute with an order-7 automorphism in Moore-57. -/
theorem c13_no_commute_prime7 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x y : Aut G) (hx13 : x ^ 13 = 1) (hx : x ≠ 1)
    (hy7 : y ^ 7 = 1) (hy : y ≠ 1) (hcomm : x * y = y * x) : False := by
  have hdvd := c13_commute_dvd_a0 hG x y hx13 hx hcomm
  have ha0 := (prime7_classification hG y hy7 hy).2.2
  rcases ha0 with h | h | h | h | h | h <;> (rw [h] at hdvd; omega)

/-- `C₁₃` cannot commute with an order-11 automorphism in Moore-57. -/
theorem c13_no_commute_prime11 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x y : Aut G) (hx13 : x ^ 13 = 1) (hx : x ≠ 1)
    (hy11 : y ^ 11 = 1) (hy : y ≠ 1) (hcomm : x * y = y * x) : False := by
  have hdvd := c13_commute_dvd_a0 hG x y hx13 hx hcomm
  have ha0 := (prime11_classification hG y hy11 hy).1
  rw [ha0] at hdvd
  omega

/-- `C₁₃` cannot commute with an order-19 automorphism in Moore-57. -/
theorem c13_no_commute_prime19 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x y : Aut G) (hx13 : x ^ 13 = 1) (hx : x ≠ 1)
    (hy19 : y ^ 19 = 1) (hy : y ≠ 1) (hcomm : x * y = y * x) : False := by
  have hdvd := c13_commute_dvd_a0 hG x y hx13 hx hcomm
  have ha0 := (prime19_classification hG y hy19 hy).1
  rw [ha0] at hdvd
  omega

/-- If `C₁₃` commutes with an order-5 automorphism `y` of Moore-57, then `Fix(y) = ∅` (`a₀(y) = 0`). -/
theorem c13_commute_prime5_fix_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x y : Aut G) (hx13 : x ^ 13 = 1) (hx : x ≠ 1)
    (hy5 : y ^ 5 = 1) (hy : y ≠ 1) (hcomm : x * y = y * x) : a0 y = 0 := by
  have hdvd := c13_commute_dvd_a0 hG x y hx13 hx hcomm
  rcases prime5_classification hG y hy5 hy with h0 | hC5 | hHoSi
  · exact h0
  · have ha0 : a0 y = 5 := hC5.card_eq
    rw [ha0] at hdvd; omega
  · have ha0 : a0 y = 50 := hHoSi.card_eq
    rw [ha0] at hdvd; omega

/-- **No `C₃₃`**: an order-3 automorphism and an order-11 automorphism of Moore-57 cannot commute. -/
theorem no_c33 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x y : Aut G) (hx3 : x ^ 3 = 1) (hx : x ≠ 1)
    (hy11 : y ^ 11 = 1) (hy : y ≠ 1) (hcomm : x * y = y * x) : False := by
  have ha0x : a0 x = 10 := (prime3_classification hG x hx3 hx).2.1
  have ha0y : a0 y = 5 := (prime11_classification hG y hy11 hy).1
  have hmod := commute_a0_modEq y x hy11 hcomm.symm
  have hle : (Finset.univ.filter (fun v => x v = v ∧ y v = v)).card ≤ a0 y := by
    have hsub : Finset.univ.filter (fun v => x v = v ∧ y v = v) ⊆ Finset.univ.filter (fun v => y v = v) :=
      fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.2⟩
    simpa [a0, Fintype.card_subtype] using Finset.card_le_card hsub
  rw [ha0x] at hmod
  change 10 % 11 = _ % 11 at hmod
  omega

/-- **Frobenius `C_p ⋊_a C_3` Master Triangle Obstruction** (covers `F₃₉` at `p = 13, a = 3` and
`F₅₇` at `p = 19, a = 7`): if `x ^ p = 1`, `y ^ 3 = 1`, `y * x = x ^ a * y`, and
`p ∣ (1 + a + a^2)`, then no vertex `v` is adjacent to `(x ^ s) (y v)` for any `s : ℕ`. -/
theorem frobenius_cp_c3_no_edge_to_y_shift {G : SimpleGraph V} [DecidableRel G.Adj] {d p a : ℕ}
    (hG : IsMooreGraph G d) (x y : Aut G)
    (hxp : x ^ p = 1) (hy3 : y ^ 3 = 1) (hrel : y * x = x ^ a * y)
    (hdvd : p ∣ (1 + a + a ^ 2)) (v : V) (s : ℕ) :
    ¬ G.Adj v ((x ^ s) (y v)) := by
  have hy_xpow : ∀ k : ℕ, y * x ^ k = x ^ (a * k) * y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mul_assoc, hrel, mul_assoc, ih, ← mul_assoc, ← pow_add, Nat.mul_succ, add_comm]
  intro hadj
  -- Define the three vertices of the triangle: `v`, `v₁ = (x^s * y) v`, `v₂ = (x^s * y)^2 v`.
  let g : Aut G := x ^ s * y
  have hg3 : g ^ 3 = 1 := by
    have hg2 : g * g = x ^ (s + a * s) * y ^ 2 := by
      calc
        g * g = x ^ s * (y * x ^ s) * y := by simp [g, mul_assoc]
        _ = x ^ s * (x ^ (a * s) * y) * y := by rw [hy_xpow s]
        _ = x ^ (s + a * s) * y ^ 2 := by rw [pow_add, pow_two]; group
    have hg3_calc : g ^ 3 = x ^ (s * (1 + a + a ^ 2)) * y ^ 3 := by
      calc
        g ^ 3 = g * (g * g) := by rw [pow_succ', pow_two]
        _ = x ^ s * (y * x ^ (s + a * s)) * y ^ 2 := by rw [hg2]; simp [g, mul_assoc]
        _ = x ^ s * (x ^ (a * (s + a * s)) * y) * y ^ 2 := by rw [hy_xpow]
        _ = x ^ (s + a * (s + a * s)) * (y * y ^ 2) := by rw [pow_add]; group
        _ = x ^ (s * (1 + a + a ^ 2)) * y ^ 3 := by
            rw [show s + a * (s + a * s) = s * (1 + a + a ^ 2) by ring, ← pow_succ']
    rcases hdvd with ⟨q, hq⟩
    rw [hg3_calc, hy3, mul_one, hq, show s * (p * q) = p * (s * q) by ring, pow_mul, hxp, one_pow]
  have h01 : G.Adj v (g v) := hadj
  have h12 : G.Adj (g v) (g (g v)) := g.map_rel_iff.mpr h01
  have h20 : G.Adj (g (g v)) v := by
    have h := g.map_rel_iff.mpr h12
    have h3 : g (g (g v)) = v := by
      have := congrFun (congrArg DFunLike.coe hg3) v
      simpa [pow_succ'] using this
    rwa [h3] at h
  exact hG.triangle_free v (g v) (g (g v)) h01 h12 h20.symm

/-- **Frobenius `C_p ⋊_a C_3` Zero Self-Loops**: every `y`-invariant `x`-orbit is an independent
set (zero intra-orbit edges). -/
theorem frobenius_cp_c3_no_invariant_orbit_edge {G : SimpleGraph V} [DecidableRel G.Adj] {d p a : ℕ}
    (hG : IsMooreGraph G d) (x y : Aut G)
    (hxp : x ^ p = 1) (hy3 : y ^ 3 = 1) (hrel : y * x = x ^ a * y)
    (hdvd : p ∣ (1 + a + a ^ 2)) {v : V} {r : ℕ} (hinv : y v = (x ^ r) v) (t : ℕ) :
    ¬ G.Adj v ((x ^ t) v) := by
  by_cases hp0 : p = 0
  · subst hp0
    rcases hdvd with ⟨q, hq⟩
    omega
  -- Choose `s` such that `s + r ≡ t [MOD p]`: e.g. `s = t + (p - r % p)`.
  let s : ℕ := t + (p - r % p)
  have hst : (x ^ s) (y v) = (x ^ t) v := by
    rw [hinv]
    change (x ^ s * x ^ r) v = (x ^ t) v
    rw [← pow_add, ← pow_mod_eq x hxp (s + r), ← pow_mod_eq x hxp t]
    have hmod : (s + r) % p = t % p := by
      have hr_lt : r % p < p := Nat.mod_lt r (Nat.pos_of_ne_zero hp0)
      have hr_le : r % p ≤ r := Nat.mod_le r p
      have h1 : s + r = t + p + (r - r % p) := by dsimp only [s]; omega
      have h2 : p ∣ (r - r % p) := ⟨r / p, by have := Nat.div_add_mod r p; omega⟩
      rcases h2 with ⟨k, hk⟩
      rw [h1, hk, show t + p + p * k = t + p * (k + 1) by ring, Nat.add_mul_mod_self_left]
    rw [hmod]
  rw [← hst]
  exact frobenius_cp_c3_no_edge_to_y_shift hG x y hxp hy3 hrel hdvd v s

/-- **Frobenius `C_p ⋊_a C_3` Zero Intra-Triple Edges**: for every vertex `v`, there are no edges
between `v` and `(x^s)(y v)` nor between `v` and `(x^s)(y^2 v)`. -/
theorem frobenius_cp_c3_no_intra_triple_edge {G : SimpleGraph V} [DecidableRel G.Adj] {d p a : ℕ}
    (hG : IsMooreGraph G d) (x y : Aut G)
    (hxp : x ^ p = 1) (hy3 : y ^ 3 = 1) (hrel : y * x = x ^ a * y)
    (hdvd : p ∣ (1 + a + a ^ 2)) (v : V) (s : ℕ) :
    ¬ G.Adj v ((x ^ s) (y v)) ∧ ¬ G.Adj v ((x ^ s) ((y ^ 2) v)) := by
  refine ⟨frobenius_cp_c3_no_edge_to_y_shift hG x y hxp hy3 hrel hdvd v s, ?_⟩
  have hy_xpow : ∀ k : ℕ, y * x ^ k = x ^ (a * k) * y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mul_assoc, hrel, mul_assoc, ih, ← mul_assoc, ← pow_add, Nat.mul_succ, add_comm]
  intro hadj
  -- Apply `y` to `G.Adj v ((x^s) (y^2 v))`: `G.Adj (y v) ((x^(a*s)) v)`, i.e. `G.Adj ((x^(a*s)) v) (y v)`.
  have h1 := y.map_rel_iff.mpr hadj
  have h2 : y ((x ^ s) ((y ^ 2) v)) = (x ^ (a * s)) v := by
    change (y * x ^ s * y ^ 2) v = (x ^ (a * s)) v
    rw [hy_xpow s, mul_assoc, ← pow_succ', hy3, mul_one]
  rw [h2] at h1
  -- Shift by `x ^ s'`, where `s' + a * s ≡ 0 [MOD p]`, or directly set `w = (x ^ (a * s)) v`!
  -- Wait: apply `x ^ (a * s)` to `w = v`: even simpler, let `w := (x ^ (a * s)) v` and express `y v` as `(x^?) (y w)`!
  by_cases hp0 : p = 0
  · subst hp0; rcases hdvd with ⟨q, hq⟩; omega
  have hw_rel : y v = (x ^ (p - (a * (a * s)) % p)) (y ((x ^ (a * s)) v)) := by
    change y v = (x ^ (p - (a * (a * s)) % p) * (y * x ^ (a * s))) v
    rw [hy_xpow (a * s), ← mul_assoc, ← pow_add, ← pow_mod_eq x hxp]
    have hlt : (a * (a * s)) % p < p := Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)
    have hdiv : p ∣ (p - (a * (a * s)) % p + a * (a * s)) := by
      refine ⟨1 + (a * (a * s)) / p, ?_⟩
      have h1 := Nat.div_add_mod (a * (a * s)) p
      rw [mul_add, mul_one]
      omega
    rw [Nat.mod_eq_zero_of_dvd hdiv, pow_zero, one_mul]
  rw [hw_rel] at h1
  exact frobenius_cp_c3_no_edge_to_y_shift hG x y hxp hy3 hrel hdvd ((x ^ (a * s)) v)
    (p - (a * (a * s)) % p) h1.symm

/-- **`C₃₅` Pinning**: if an order-5 automorphism `x` commutes with an order-7 automorphism `y`
in Moore-57, then `Fix(x) ≅ HoSi` (`IsMooreGraph (fixSubgraph G x) 7`, `a₀(x) = 50`). -/
theorem c35_pinning {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x y : Aut G) (hx5 : x ^ 5 = 1) (hx : x ≠ 1)
    (hy7 : y ^ 7 = 1) (hy : y ≠ 1) (hcomm : x * y = y * x) :
    IsMooreGraph (fixSubgraph G x) 7 := by
  obtain ⟨⟨m, hm1, hstar⟩, _, ha0y_cases⟩ := prime7_classification hG y hy7 hy
  have ha0y_eq : a0 y = m + 1 := hstar.1
  rcases prime5_classification hG x hx5 hx with h0 | hC5 | hHoSi
  · -- Eliminate `a0 x = 0`:
    exfalso
    have hmod := commute_a0_modEq x y hx5 hcomm
    have hempty : Finset.univ.filter (fun v => y v = v ∧ x v = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ ⟨_, hxv⟩
      have hpos : 0 < a0 x := Fintype.card_pos_iff.mpr ⟨⟨v, hxv⟩⟩
      omega
    rw [hempty, Finset.card_empty] at hmod
    -- If `m = 1`, `a0 y = 2 ≢ 0 (mod 5)`. If `m ≥ 2`, `x` fixes the unique center of `K_{1, m}`!
    by_cases hm2 : m = 1
    · rw [ha0y_eq, hm2] at hmod
      change 2 % 5 = 0 % 5 at hmod; omega
    · obtain ⟨c, hdeg_c, hdeg_l, _, _⟩ := isStar_center_and_leaf_deg hstar hm1
      have hxc_fix_y : y (x c.1) = x c.1 := by
        have hxy := congrFun (congrArg DFunLike.coe hcomm) c.1
        change x (y c.1) = y (x c.1) at hxy
        rw [c.2] at hxy
        exact hxy.symm
      let xc : { v : V // y v = v } := ⟨x c.1, hxc_fix_y⟩
      -- `x` induces an automorphism of `fixSubgraph G y`, preserving degrees.
      have hdeg_xc : (fixSubgraph G y).degree xc = m := by
        rw [← (fixSubgraph G y).card_neighborFinset_eq_degree, ← hdeg_c,
          ← (fixSubgraph G y).card_neighborFinset_eq_degree]
        refine Finset.card_bij
          (fun w hw => ⟨x.symm w.1, by
            have hxy := congrFun (congrArg DFunLike.coe hcomm) (x.symm w.1)
            change x (y (x.symm w.1)) = y (x (x.symm w.1)) at hxy
            rw [x.apply_symm_apply, w.2] at hxy
            exact x.injective (hxy.trans (x.apply_symm_apply w.1).symm)⟩) ?_ ?_ ?_
        · intro w hw
          have hadj : G.Adj (x c.1) w.1 := (SimpleGraph.mem_neighborFinset (fixSubgraph G y) xc w).mp hw
          have h1 := x.symm.map_rel_iff.mpr hadj
          rw [x.symm_apply_apply] at h1
          exact (SimpleGraph.mem_neighborFinset (fixSubgraph G y) c _).mpr h1
        · intro w₁ _ w₂ _ h
          exact Subtype.ext (x.symm.injective (congrArg Subtype.val h))
        · intro u hu
          have hxu_y : y (x u.1) = x u.1 := by
            have hxy := congrFun (congrArg DFunLike.coe hcomm) u.1
            change x (y u.1) = y (x u.1) at hxy
            rw [u.2] at hxy; exact hxy.symm
          refine ⟨⟨x u.1, hxu_y⟩, ?_, Subtype.ext (x.symm_apply_apply u.1)⟩
          have hadj : G.Adj c.1 u.1 := (SimpleGraph.mem_neighborFinset (fixSubgraph G y) c u).mp hu
          exact (SimpleGraph.mem_neighborFinset (fixSubgraph G y) xc _).mpr (x.map_rel_iff.mpr hadj)
      have hxc_eq : xc = c := by
        by_contra hne
        have h1 := hdeg_l xc hne
        omega
      have hfix_c : x c.1 = c.1 := congrArg Subtype.val hxc_eq
      have hpos : 0 < a0 x := Fintype.card_pos_iff.mpr ⟨⟨c.1, hfix_c⟩⟩
      omega
  · -- Eliminate `Fix(x) ≅ C₅`: `y` fixes all 5 vertices of `C₅`, putting 2-regular `C₅` inside star `K_{1, m}`.
    exfalso
    have hmod := commute_a0_modEq y x hy7 hcomm.symm
    have ha0x : a0 x = 5 := hC5.card_eq
    have hFx_card : (Finset.univ.filter (fun v => x v = v)).card = 5 := by
      rw [← Fintype.card_subtype]; exact ha0x
    have hle : (Finset.univ.filter (fun v => x v = v ∧ y v = v)).card ≤ 5 := by
      have hsub : Finset.univ.filter (fun v => x v = v ∧ y v = v) ⊆ Finset.univ.filter (fun v => x v = v) :=
        fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.1⟩
      exact (Finset.card_le_card hsub).trans (le_of_eq hFx_card)
    rw [ha0x] at hmod
    have hcard5 : (Finset.univ.filter (fun v => x v = v ∧ y v = v)).card = 5 := by
      change 5 % 7 = _ % 7 at hmod; omega
    -- Hence every `u ∈ Fix(x)` satisfies `y u = u`!
    have hsub_fix : ∀ u : V, x u = u → y u = u := by
      have hsub : Finset.univ.filter (fun v => x v = v ∧ y v = v) ⊆ Finset.univ.filter (fun v => x v = v) :=
        fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.1⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard5, hFx_card])
      intro u hu
      have hmem : u ∈ Finset.univ.filter (fun v => x v = v ∧ y v = v) := by
        rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
      exact (Finset.mem_filter.mp hmem).2.2
    -- Every `u ∈ Fix(x)` has degree `≥ 2` in `Fix(y)`, contradicting star `K_{1, m}` having at most one vertex of degree `≥ 2`!
    obtain ⟨c, _, hdeg_l, _, _⟩ := isStar_center_and_leaf_deg hstar hm1
    have hdeg_ge2 : ∀ u : { v : V // x v = v }, 2 ≤ (fixSubgraph G y).degree ⟨u.1, hsub_fix u.1 u.2⟩ := by
      intro u
      rw [← (fixSubgraph G y).card_neighborFinset_eq_degree, ← hC5.regular u,
        ← (fixSubgraph G x).card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn (fun w => ⟨w.1, hsub_fix w.1 w.2⟩) ?_ ?_
      · intro w hw
        have hadj : G.Adj u.1 w.1 := (SimpleGraph.mem_neighborFinset (fixSubgraph G x) u w).mp hw
        exact (SimpleGraph.mem_neighborFinset (fixSubgraph G y) _ _).mpr hadj
      · intro w₁ _ w₂ _ h
        dsimp only at h
        exact Subtype.ext (Subtype.mk.inj h)
    have hgt1 : 1 < (Finset.univ : Finset { v : V // x v = v }).card := by
      rw [Finset.card_univ]; change 1 < a0 x; omega
    obtain ⟨u₁, _, u₂, _, h12⟩ := Finset.one_lt_card.mp hgt1
    have h1_eq : (⟨u₁.1, hsub_fix u₁.1 u₁.2⟩ : { v : V // y v = v }) = c := by
      by_contra hne
      have := hdeg_l _ hne
      have := hdeg_ge2 u₁
      omega
    have h2_eq : (⟨u₂.1, hsub_fix u₂.1 u₂.2⟩ : { v : V // y v = v }) = c := by
      by_contra hne
      have := hdeg_l _ hne
      have := hdeg_ge2 u₂
      omega
    have hval_eq : u₁.1 = u₂.1 := Subtype.mk.inj (h1_eq.trans h2_eq.symm)
    exact h12 (Subtype.ext hval_eq)
  · exact hHoSi

/-- **`C₁₅` Pinning**: if an order-5 automorphism `x` commutes with an order-3 automorphism `y`
in Moore-57, then `Fix(x) = ∅` (`a₀(x) = 0`). -/
theorem c15_pinning {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x y : Aut G) (hx5 : x ^ 5 = 1) (hx : x ≠ 1)
    (hy3 : y ^ 3 = 1) (hy : y ≠ 1) (hcomm : x * y = y * x) :
    a0 x = 0 := by
  obtain ⟨_, ha0y_10, hPet⟩ := prime3_classification hG y hy3 hy
  rcases prime5_classification hG x hx5 hx with h0 | hC5 | hHoSi
  · exact h0
  · -- Eliminate `Fix(x) ≅ C₅`:
    exfalso
    have ha0x : a0 x = 5 := hC5.card_eq
    -- First show `Fix(x) ⊆ Fix(y)`: `y` fixes at least one vertex `u₀ ∈ Fix(x)` (since `5 ≡ 2 (mod 3)`),
    -- and if `y` fixes `u ∈ Fix(x)` then `y` preserves its 2 neighbors in `Fix(x)` so fixes both!
    have hmod := commute_a0_modEq y x hy3 hcomm.symm
    rw [ha0x] at hmod
    have hne0 : (Finset.univ.filter (fun v => x v = v ∧ y v = v)).card ≠ 0 := by
      change 5 % 3 = _ % 3 at hmod; omega
    obtain ⟨u₀_val, hu₀_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
    have hu₀_x : x u₀_val = u₀_val := (Finset.mem_filter.mp hu₀_mem).2.1
    have hu₀_y : y u₀_val = u₀_val := (Finset.mem_filter.mp hu₀_mem).2.2
    have hprop : ∀ u : { v : V // x v = v }, y u.1 = u.1 →
        ∀ w : { v : V // x v = v }, (fixSubgraph G x).Adj u w → y w.1 = w.1 := by
      intro u huy w huw
      let Nu : Finset V := (G.neighborFinset u.1).filter (fun v => x v = v)
      have hNu_card : Nu.card = 2 := by
        have hbij : Nu.card = ((fixSubgraph G x).neighborFinset u).card := by
          refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
          · intro v hv
            exact (SimpleGraph.mem_neighborFinset (fixSubgraph G x) u _).mpr
              ((SimpleGraph.mem_neighborFinset G u.1 v).mp (Finset.mem_filter.mp hv).1)
          · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
          · intro z hz
            exact ⟨z.1, Finset.mem_filter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G u.1 z.1).mpr
                ((SimpleGraph.mem_neighborFinset (fixSubgraph G x) u z).mp hz), z.2⟩, rfl⟩
        rw [hbij, (fixSubgraph G x).card_neighborFinset_eq_degree, hC5.regular u]
      have hNu_inv : ∀ v ∈ Nu, y v ∈ Nu := by
        intro v hv
        have huv : G.Adj u.1 v := (SimpleGraph.mem_neighborFinset G u.1 v).mp (Finset.mem_filter.mp hv).1
        have hxv : x v = v := (Finset.mem_filter.mp hv).2
        have huyv : G.Adj u.1 (y v) := by
          have := y.map_rel_iff.mpr huv; rwa [huy] at this
        have hxyv : x (y v) = y v := by
          have hxy := congrFun (congrArg DFunLike.coe hcomm) v
          change x (y v) = y (x v) at hxy; rwa [hxv] at hxy
        exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u.1 (y v)).mpr huyv, hxyv⟩
      have hNu_mod := prime_invariant_card_modEq y hy3 Nu hNu_inv
      have hNu_le : (Nu.filter (fun v => y v = v)).card ≤ 2 := by
        rw [← hNu_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
      rw [hNu_card] at hNu_mod
      have hNu_all : (Nu.filter (fun v => y v = v)).card = 2 := by
        change 2 % 3 = _ % 3 at hNu_mod; omega
      have hNu_eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun v => y v = v) Nu)
        (by rw [hNu_all, hNu_card])
      have hw_mem : w.1 ∈ Nu :=
        Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u.1 w.1).mpr huw, w.2⟩
      rw [← hNu_eq] at hw_mem
      exact (Finset.mem_filter.mp hw_mem).2
    -- Every vertex of `Fix(x)` is at distance `≤ 2` from `u₀` in `Fix(x)` (Moore graph!), so fixed by `y`!
    have hsub_fix : ∀ u : { v : V // x v = v }, y u.1 = u.1 := by
      intro u
      let u₀ : { v : V // x v = v } := ⟨u₀_val, hu₀_x⟩
      by_cases heq : u = u₀
      · rw [heq]; exact hu₀_y
      · by_cases hadj : (fixSubgraph G x).Adj u₀ u
        · exact hprop u₀ hu₀_y u hadj
        · obtain ⟨w, ⟨h1, h2⟩, _⟩ := hC5.unique_common_neighbor u₀ u (Ne.symm heq) hadj
          exact hprop w (hprop u₀ hu₀_y w h1) u h2.symm
    -- Pick `u₀ ∈ Fix(x) ⊆ Fix(y)`: its unique neighbor in `Fix(y) \ Fix(x)` must be fixed by `x`, contradiction!
    let u₀F : { v : V // x v = v } := ⟨u₀_val, hu₀_x⟩
    let u₀P : { v : V // y v = v } := ⟨u₀_val, hu₀_y⟩
    let Ext : Finset V := (G.neighborFinset u₀_val).filter (fun v => y v = v ∧ x v ≠ v)
    have hExt_card : Ext.card = 1 := by
      let NY : Finset V := (G.neighborFinset u₀_val).filter (fun v => y v = v)
      let NX : Finset V := (G.neighborFinset u₀_val).filter (fun v => x v = v)
      have hNY_card : NY.card = 3 := by
        have hbij : NY.card = ((fixSubgraph G y).neighborFinset u₀P).card := by
          refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
          · intro v hv
            exact (SimpleGraph.mem_neighborFinset (fixSubgraph G y) u₀P _).mpr
              ((SimpleGraph.mem_neighborFinset G u₀_val v).mp (Finset.mem_filter.mp hv).1)
          · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
          · intro z hz
            exact ⟨z.1, Finset.mem_filter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G u₀_val z.1).mpr
                ((SimpleGraph.mem_neighborFinset (fixSubgraph G y) u₀P z).mp hz), z.2⟩, rfl⟩
        rw [hbij, (fixSubgraph G y).card_neighborFinset_eq_degree, hPet.regular u₀P]
      have hNX_card : NX.card = 2 := by
        have hbij : NX.card = ((fixSubgraph G x).neighborFinset u₀F).card := by
          refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
          · intro v hv
            exact (SimpleGraph.mem_neighborFinset (fixSubgraph G x) u₀F _).mpr
              ((SimpleGraph.mem_neighborFinset G u₀_val v).mp (Finset.mem_filter.mp hv).1)
          · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
          · intro z hz
            exact ⟨z.1, Finset.mem_filter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G u₀_val z.1).mpr
                ((SimpleGraph.mem_neighborFinset (fixSubgraph G x) u₀F z).mp hz), z.2⟩, rfl⟩
        rw [hbij, (fixSubgraph G x).card_neighborFinset_eq_degree, hC5.regular u₀F]
      have hNX_sub : NX ⊆ NY := fun v hv =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
          hsub_fix ⟨v, (Finset.mem_filter.mp hv).2⟩⟩
      have hExt_eq : Ext = NY \ NX := by
        ext v; simp only [Ext, NY, NX, Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hExt_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hNX_sub, hNY_card, hNX_card]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hExt_card
    have hw_mem : w ∈ Ext := by rw [hw]; exact Finset.mem_singleton_self w
    have hxw_mem : x w ∈ Ext := by
      have hw1 := Finset.mem_filter.mp hw_mem
      have hadj : G.Adj u₀_val w := (SimpleGraph.mem_neighborFinset G u₀_val w).mp hw1.1
      have h1 : G.Adj u₀_val (x w) := by have := x.map_rel_iff.mpr hadj; rwa [hu₀_x] at this
      have h2 : y (x w) = x w := by
        have hxy := congrFun (congrArg DFunLike.coe hcomm) w
        change x (y w) = y (x w) at hxy; rw [hw1.2.1] at hxy; exact hxy.symm
      have h3 : x (x w) ≠ x w := fun h => hw1.2.2 (x.injective h)
      exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G u₀_val _).mpr h1, h2, h3⟩
    rw [hw, Finset.mem_singleton] at hxw_mem
    exact (Finset.mem_filter.mp hw_mem).2.2 hxw_mem
  · -- Eliminate `Fix(x) ≅ HoSi` (`d = 7`, `a0 x = 50`):
    exfalso
    -- Restrict `y` to an automorphism `yH` of `H := fixSubgraph G x`.
    let H := fixSubgraph G x
    have hy_pres : ∀ u : { v : V // x v = v }, x (y u.1) = y u.1 := fun u => by
      have hxy := congrFun (congrArg DFunLike.coe hcomm) u.1
      change x (y u.1) = y (x u.1) at hxy; rwa [u.2] at hxy
    have hyinv_pres : ∀ u : { v : V // x v = v }, x (y.symm u.1) = y.symm u.1 := fun u => by
      have hxy := congrFun (congrArg DFunLike.coe hcomm) (y.symm u.1)
      change x (y (y.symm u.1)) = y (x (y.symm u.1)) at hxy
      rw [y.apply_symm_apply, u.2] at hxy
      exact y.injective (hxy.symm.trans (y.apply_symm_apply u.1).symm)
    let yH : Aut H :=
      { toFun := fun u => ⟨y u.1, hy_pres u⟩
        invFun := fun u => ⟨y.symm u.1, hyinv_pres u⟩
        left_inv := fun u => Subtype.ext (y.symm_apply_apply u.1)
        right_inv := fun u => Subtype.ext (y.apply_symm_apply u.1)
        map_rel_iff' := fun {u v} => y.map_rel_iff }
    have hyH3 : yH ^ 3 = 1 := by
      ext u
      have h3 := congrFun (congrArg DFunLike.coe hy3) u.1
      change y (y (y u.1)) = u.1 at h3
      exact h3
    have hyH_ne : yH ≠ 1 := by
      intro h1
      have hall : ∀ u : { v : V // x v = v }, y u.1 = u.1 := fun u =>
        congrArg Subtype.val (congrFun (congrArg DFunLike.coe h1) u)
      have h50 : Fintype.card { v : V // x v = v } = 50 := hHoSi.card_eq
      have hle : 50 ≤ a0 y := by
        rw [← h50]
        exact Fintype.card_le_of_injective (fun u => ⟨u.1, hall u⟩)
          (fun u₁ u₂ h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h))
      omega
    -- `a0 yH = |Fix(x) ∩ Fix(y)|` satisfies `50 ≡ a0 yH [MOD 3]` AND `10 ≡ a0 yH [MOD 5]`.
    have ha0yH_eq : a0 yH = (Finset.univ.filter (fun v => y v = v ∧ x v = v)).card := by
      rw [a0, ← Finset.card_univ]
      refine Finset.card_bij (fun u _ => u.1.1) ?_ ?_ ?_
      · intro u _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val u.2, u.1.2⟩
      · intro u₁ _ u₂ _ h
        exact Subtype.ext (Subtype.ext h)
      · intro v hv
        have h := (Finset.mem_filter.mp hv).2
        exact ⟨⟨⟨v, h.2⟩, Subtype.ext h.1⟩, Finset.mem_univ _, rfl⟩
    have hmod3 : 50 ≡ a0 yH [MOD 3] := by
      have h := prime_invariant_card_modEq yH hyH3 Finset.univ (fun _ _ => Finset.mem_univ _)
      simpa [Finset.card_univ, hHoSi.card_eq, a0, Fintype.card_subtype] using h
    have hmod5 : 10 ≡ a0 yH [MOD 5] := by
      have h := commute_a0_modEq x y hx5 hcomm
      rwa [ha0y_10, ← ha0yH_eq] at h
    have hdeg_mod3 : ∀ z : { u : { v : V // x v = v } // yH u = u },
        7 ≡ (fixSubgraph H yH).degree z [MOD 3] := by
      intro z
      have hinv : ∀ w ∈ H.neighborFinset z.1, yH w ∈ H.neighborFinset z.1 := by
        intro w hw
        have hzw : H.Adj z.1 w := (SimpleGraph.mem_neighborFinset H z.1 w).mp hw
        have h1 := yH.map_rel_iff.mpr hzw
        rw [z.2] at h1
        exact (SimpleGraph.mem_neighborFinset H z.1 (yH w)).mpr h1
      have h := prime_invariant_card_modEq yH hyH3 (H.neighborFinset z.1) hinv
      have hdeg : (H.neighborFinset z.1).card = 7 := by
        rw [H.card_neighborFinset_eq_degree, hHoSi.regular z.1]
      have hfdeg : ((H.neighborFinset z.1).filter (fun w => yH w = w)).card = (fixSubgraph H yH).degree z := by
        rw [← (fixSubgraph H yH).card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩) ?_ ?_ ?_
        · intro w hw
          exact (SimpleGraph.mem_neighborFinset (fixSubgraph H yH) z _).mpr
            ((SimpleGraph.mem_neighborFinset H z.1 w).mp (Finset.mem_filter.mp hw).1)
        · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
        · intro w hw
          exact ⟨w.1, Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset H z.1 w.1).mpr
              ((SimpleGraph.mem_neighborFinset (fixSubgraph H yH) z w).mp hw), w.2⟩, rfl⟩
      rwa [hdeg, hfdeg] at h
    -- Apply `fixSubgraph_trichotomy_general` on `H` (`d = 7`) and `yH ≠ 1`!
    rcases fixSubgraph_trichotomy_general hHoSi (by omega) yH hyH_ne with
      hle1 | ⟨m, hm1, hm7, hstar⟩ | ⟨d'', hd''_mem, hd''_lt, hmoore⟩
    · change 50 % 3 = a0 yH % 3 at hmod3; omega
    · -- Star `K_{1, m}` with `1 ≤ m ≤ 7` and `a0 yH = m + 1`: `10 ≡ m + 1 (mod 5)` forces `m = 4`,
      -- giving a degree-4 vertex in 3-regular Petersen `Fix(y)`, contradiction!
      have ha0_m : a0 yH = m + 1 := hstar.1
      rw [ha0_m] at hmod5
      change 10 % 5 = (m + 1) % 5 at hmod5
      have hm4 : m = 4 := by omega
      obtain ⟨c, hdeg_c, _, _, _⟩ := isStar_center_and_leaf_deg hstar hm1
      have hdeg_le3 : (fixSubgraph H yH).degree c ≤ 3 := by
        let cP : { v : V // y v = v } := ⟨c.1.1, congrArg Subtype.val c.2⟩
        rw [← (fixSubgraph H yH).card_neighborFinset_eq_degree, ← hPet.regular cP,
          ← (fixSubgraph G y).card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn (fun w => ⟨w.1.1, congrArg Subtype.val w.2⟩) ?_ ?_
        · intro w hw
          have hadj : G.Adj c.1.1 w.1.1 := (SimpleGraph.mem_neighborFinset (fixSubgraph H yH) c w).mp hw
          exact (SimpleGraph.mem_neighborFinset (fixSubgraph G y) cP _).mpr hadj
        · intro w₁ _ w₂ _ h
          dsimp only at h
          exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      rw [hdeg_c, hm4] at hdeg_le3
      omega
    · obtain ⟨z⟩ := hmoore.nonempty
      have hmz := hdeg_mod3 z
      rw [hmoore.regular z] at hmz
      rcases hd''_mem with rfl | rfl | rfl | rfl <;>
        (try omega) <;> (change 7 % 3 = _ % 3 at hmz; omega)

/-- **`C₅₅` Pinning**: if an order-5 automorphism `x` commutes with an order-11 automorphism `y`
in Moore-57, then `Fix(x) = Fix(y) ≅ C₅`. -/
theorem c55_pinning {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMoore57 G) (x y : Aut G) (hx5 : x ^ 5 = 1) (hx : x ≠ 1)
    (hy11 : y ^ 11 = 1) (hy : y ≠ 1) (hcomm : x * y = y * x) :
    (∀ v : V, x v = v ↔ y v = v) ∧ IsMooreGraph (fixSubgraph G x) 2 := by
  obtain ⟨ha0y_5, _, hC5y⟩ := prime11_classification hG y hy11 hy
  have hFy_card_5 : (Finset.univ.filter (fun v => y v = v)).card = 5 := by
    rw [← Fintype.card_subtype]; exact ha0y_5
  -- First eliminate `Fix(x) ≅ HoSi`: `50 ≡ |Fix(x) ∩ Fix(y)| (mod 11)` contradicts `≤ 5`.
  have hnot_HoSi : ¬ IsMooreGraph (fixSubgraph G x) 7 := by
    intro hHoSi
    have hmod := commute_a0_modEq y x hy11 hcomm.symm
    have hle : (Finset.univ.filter (fun v => x v = v ∧ y v = v)).card ≤ 5 := by
      have hsub : Finset.univ.filter (fun v => x v = v ∧ y v = v) ⊆ Finset.univ.filter (fun v => y v = v) :=
        fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.2⟩
      exact (Finset.card_le_card hsub).trans (le_of_eq hFy_card_5)
    have h50 : a0 x = 50 := hHoSi.card_eq
    rw [h50] at hmod
    change 50 % 11 = _ % 11 at hmod
    omega
  -- Next prove `∀ v, y v = v → x v = v` by Galois invariance `a₁(x) = a₁(x²)`:
  have hy_imp_x : ∀ v : V, y v = v → x v = v := by
    by_contra hnot
    push Not at hnot
    obtain ⟨v₀, hv₀_y, hv₀_nx⟩ := hnot
    -- Since `x` preserves `Fix(y)` of size 5 and moves `v₀`, `x` fixes NO vertex of `Fix(y)`.
    have hmod5 := commute_a0_modEq x y hx5 hcomm
    rw [ha0y_5] at hmod5
    have hlt5 : (Finset.univ.filter (fun v => y v = v ∧ x v = v)).card < 5 := by
      have hsub : Finset.univ.filter (fun v => y v = v ∧ x v = v) ⊂ Finset.univ.filter (fun v => y v = v) := by
        rw [Finset.ssubset_iff_of_subset (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.1⟩)]
        exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀_y⟩, fun h => hv₀_nx (Finset.mem_filter.mp h).2.2⟩
      exact lt_of_lt_of_eq (Finset.card_lt_card hsub) hFy_card_5
    have hcard0 : (Finset.univ.filter (fun v => y v = v ∧ x v = v)).card = 0 := by
      change 5 % 5 = _ % 5 at hmod5; omega
    have hno_fix_y : ∀ v : V, y v = v → x v ≠ v := by
      intro v hvy hvx
      have hmem : v ∈ Finset.univ.filter (fun v => y v = v ∧ x v = v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvy, hvx⟩
      have hpos := Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    -- Thus `v₀`'s `x`-orbit `{v₀, x v₀, x² v₀, x³ v₀, x⁴ v₀}` is ALL of `Fix(y)`.
    let Fy : Finset V := Finset.univ.filter (fun v => y v = v)
    have hx_pres_y : ∀ (k : ℕ) {v : V}, y v = v → y ((x ^ k) v) = (x ^ k) v := by
      intro k
      induction k with
      | zero => intro v hv; simpa using hv
      | succ k ih =>
        intro v hv
        rw [pow_succ']
        have hxy := congrFun (congrArg DFunLike.coe hcomm) ((x ^ k) v)
        change x (y ((x ^ k) v)) = y (x ((x ^ k) v)) at hxy
        rw [ih hv] at hxy
        exact hxy.symm
    have horb_inj : Function.Injective (fun k : ZMod 5 => (x ^ k.val) v₀) := by
      intro a b hab
      by_contra hne
      have hd_ne : (b - a : ZMod 5) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hd_ndvd : ¬ 5 ∣ (b - a).val := fun hd => hd_ne (by
        rw [← ZMod.natCast_zmod_val (b - a)]
        exact (ZMod.natCast_eq_zero_iff _ 5).mpr hd)
      have hfix : (x ^ (b - a).val) v₀ = v₀ := by
        have h1 : (x ^ (a.val + (b - a).val)) v₀ = (x ^ b.val) v₀ := by
          rw [← pow_mod_eq x hx5]
          have hcast : (((a.val + (b - a).val : ℕ) : ZMod 5)) = b := by push_cast; simp
          have hval := congrArg ZMod.val hcast
          rw [ZMod.val_natCast] at hval
          exact hval ▸ rfl
        rw [pow_add] at h1
        exact (x ^ a.val).injective (h1.trans hab.symm)
      exact hv₀_nx (prime_pow_fix_imp_fix x hx5 hd_ndvd hfix)
    have horb_eq : Finset.univ.image (fun k : ZMod 5 => (x ^ k.val) v₀) = Fy := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw
        rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_pres_y k.val hv₀_y⟩
      · rw [Finset.card_image_of_injective _ horb_inj, Finset.card_univ, ZMod.card]
        exact le_of_eq hFy_card_5
    -- `v₀` has degree 2 in `Fix(y)`, so `G.Adj v₀ (x v₀)` or `G.Adj v₀ ((x ^ 2) v₀)`.
    have hv₀_adj_or : G.Adj v₀ (x v₀) ∨ G.Adj v₀ ((x ^ 2) v₀) := by
      have hpos : 0 < ((fixSubgraph G y).neighborFinset ⟨v₀, hv₀_y⟩).card := by
        rw [(fixSubgraph G y).card_neighborFinset_eq_degree, hC5y.regular ⟨v₀, hv₀_y⟩]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      have hadj : G.Adj v₀ w.1 := (SimpleGraph.mem_neighborFinset (fixSubgraph G y) ⟨v₀, hv₀_y⟩ w).mp hw
      have hw_mem : w.1 ∈ Finset.univ.image (fun k : ZMod 5 => (x ^ k.val) v₀) := by
        rw [horb_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩
      rcases Finset.mem_image.mp hw_mem with ⟨k, _, hk⟩
      rw [← hk] at hadj
      rcases zmod5_cases_aut k with rfl | rfl | rfl | rfl | rfl
      · simp at hadj
      · left; simpa [ZMod.val_one] using hadj
      · right; simpa [show (2 : ZMod 5).val = 2 by decide] using hadj
      · right
        have h3 : (3 : ZMod 5).val = 3 := by decide
        rw [h3] at hadj
        have hshift := (x ^ 2).map_rel_iff.mpr hadj
        have h5 : (x ^ 2) ((x ^ 3) v₀) = v₀ := by
          change (x ^ 2 * x ^ 3) v₀ = v₀
          rw [← pow_add, show 2 + 3 = 5 by rfl, hx5]; rfl
        rw [h5] at hshift
        exact hshift.symm
      · left
        have h4 : (4 : ZMod 5).val = 4 := by decide
        rw [h4] at hadj
        have hshift := x.map_rel_iff.mpr hadj
        have h5 : x ((x ^ 4) v₀) = v₀ := by
          change (x * x ^ 4) v₀ = v₀
          rw [← pow_succ', hx5]; rfl
        rw [h5] at hshift
        exact hshift.symm
    -- Now compare `a₁(x)` and `a₁(x²)` modulo `11` using `y`-invariance!
    let S1 : Finset V := Finset.univ.filter (fun v => G.Adj v (x v))
    let S2 : Finset V := Finset.univ.filter (fun v => G.Adj v ((x ^ 2) v))
    have hS1_inv : ∀ v ∈ S1, y v ∈ S1 := by
      intro v hv
      have hadj : G.Adj v (x v) := (Finset.mem_filter.mp hv).2
      have h1 := y.map_rel_iff.mpr hadj
      have hxy := congrFun (congrArg DFunLike.coe hcomm) v
      change x (y v) = y (x v) at hxy
      rw [← hxy] at h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    have hS2_inv : ∀ v ∈ S2, y v ∈ S2 := by
      intro v hv
      have hadj : G.Adj v ((x ^ 2) v) := (Finset.mem_filter.mp hv).2
      have h1 := y.map_rel_iff.mpr hadj
      have hcomm2 : x ^ 2 * y = y * x ^ 2 := by
        rw [pow_two, mul_assoc, hcomm, ← mul_assoc, hcomm, mul_assoc]
      have hxy := congrFun (congrArg DFunLike.coe hcomm2) v
      change (x ^ 2) (y v) = y ((x ^ 2) v) at hxy
      rw [← hxy] at h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    have hmod1 := prime_invariant_card_modEq y hy11 S1 hS1_inv
    have hmod2 := prime_invariant_card_modEq y hy11 S2 hS2_inv
    have hS1_card : S1.card = a1 G x := by simp [S1, a1, Fintype.card_subtype]
    have hS2_card : S2.card = a1 G (x ^ 2) := by simp [S2, a1, Fintype.card_subtype]
    have hgal : a1 G (x ^ 2) = a1 G x := prime_a1_pow_eq hG x hx5 (by decide)
    rw [hS1_card] at hmod1
    rw [hS2_card, hgal] at hmod2
    have hcongr : (S1.filter (fun v => y v = v)).card ≡ (S2.filter (fun v => y v = v)).card [MOD 11] :=
      hmod1.symm.trans hmod2
    rcases hv₀_adj_or with hadj1 | hadj2
    · -- Every `v ∈ Fy` lies in `S1`, none in `S2`: `5 ≡ 0 [MOD 11]`, contradiction!
      have h1_eq : S1.filter (fun v => y v = v) = Fy := by
        ext v
        simp only [S1, Fy, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro hvy
          refine ⟨?_, hvy⟩
          have hv_mem : v ∈ Finset.univ.image (fun k : ZMod 5 => (x ^ k.val) v₀) := by
            rw [horb_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩
          rcases Finset.mem_image.mp hv_mem with ⟨k, _, rfl⟩
          have h := (x ^ k.val).map_rel_iff.mpr hadj1
          have hcomm_k : (x ^ k.val) (x v₀) = x ((x ^ k.val) v₀) := by
            change (x ^ k.val * x) v₀ = (x * x ^ k.val) v₀; rw [pow_mul_comm']
          rwa [hcomm_k] at h
      have h2_eq : S2.filter (fun v => y v = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv hvy
        have h2 : G.Adj v ((x ^ 2) v) := (Finset.mem_filter.mp hv).2
        have hv1 : v ∈ S1.filter (fun v => y v = v) := by
          rw [h1_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩
        have h1 : G.Adj v (x v) := (Finset.mem_filter.mp (Finset.mem_filter.mp hv1).1).2
        have h12 : G.Adj (x v) ((x ^ 2) v) := by
          have := x.map_rel_iff.mpr h1; simpa [pow_two] using this
        exact hG.triangle_free v (x v) ((x ^ 2) v) h1 h12 h2
      rw [h1_eq, h2_eq, Finset.card_empty] at hcongr
      rw [hFy_card_5] at hcongr
      change 5 % 11 = 0 % 11 at hcongr; omega
    · -- Every `v ∈ Fy` lies in `S2`, none in `S1`: `0 ≡ 5 [MOD 11]`, contradiction!
      have h2_eq : S2.filter (fun v => y v = v) = Fy := by
        ext v
        simp only [S2, Fy, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro hvy
          refine ⟨?_, hvy⟩
          have hv_mem : v ∈ Finset.univ.image (fun k : ZMod 5 => (x ^ k.val) v₀) := by
            rw [horb_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩
          rcases Finset.mem_image.mp hv_mem with ⟨k, _, rfl⟩
          have h := (x ^ k.val).map_rel_iff.mpr hadj2
          have hcomm_k : (x ^ k.val) ((x ^ 2) v₀) = (x ^ 2) ((x ^ k.val) v₀) := by
            change (x ^ k.val * x ^ 2) v₀ = (x ^ 2 * x ^ k.val) v₀
            rw [← pow_add, ← pow_add, add_comm]
          rwa [hcomm_k] at h
      have h1_eq : S1.filter (fun v => y v = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv hvy
        have h1 : G.Adj v (x v) := (Finset.mem_filter.mp hv).2
        have hv2 : v ∈ S2.filter (fun v => y v = v) := by
          rw [h2_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩
        have h2 : G.Adj v ((x ^ 2) v) := (Finset.mem_filter.mp (Finset.mem_filter.mp hv2).1).2
        have h12 : G.Adj (x v) ((x ^ 2) v) := by
          have := x.map_rel_iff.mpr h1; simpa [pow_two] using this
        exact hG.triangle_free v (x v) ((x ^ 2) v) h1 h12 h2
      rw [h1_eq, h2_eq, Finset.card_empty] at hcongr
      rw [hFy_card_5] at hcongr
      change 0 % 11 = 5 % 11 at hcongr; omega
  -- From `Fix(y) ⊆ Fix(x)`, `a0 x ≥ 5`, and `¬ HoSi`, so `Fix(x) ≅ C₅` and `Fix(x) = Fix(y)`.
  have ha0x_ge5 : 5 ≤ a0 x := by
    rw [← ha0y_5]
    exact Fintype.card_le_of_injective (fun u : { v : V // y v = v } => ⟨u.1, hy_imp_x u.1 u.2⟩)
      (fun u₁ u₂ h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h))
  rcases prime5_classification hG x hx5 hx with h0 | hC5x | hHoSi
  · omega
  · refine ⟨?_, hC5x⟩
    have hsub : Finset.univ.filter (fun v => y v = v) ⊆ Finset.univ.filter (fun v => x v = v) :=
      fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hy_imp_x v (Finset.mem_filter.mp hv).2⟩
    have h5x : a0 x = 5 := hC5x.card_eq
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      simp only [← Fintype.card_subtype]
      change a0 x ≤ a0 y
      rw [h5x, ha0y_5])
    intro v
    constructor
    · intro hvx
      have hmem : v ∈ Finset.univ.filter (fun v => x v = v) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvx⟩
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).2
    · exact hy_imp_x v
  · exact (hnot_HoSi hHoSi).elim

end CompositeExclusions

end Graphs.Moore57
