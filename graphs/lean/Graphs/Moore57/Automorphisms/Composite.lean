import Graphs.Moore57.Automorphisms.OddPrimes

/-!
# Composite Centralizer, Frobenius, and Semiprime Exclusions for Moore-57

Proves composite automorphism restrictions for a Moore graph of degree 57 (`srg(3250, 57, 0, 1)`):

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

private lemma zmod5_cases_aut (m : ZMod 5) :
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
  revert m; decide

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
