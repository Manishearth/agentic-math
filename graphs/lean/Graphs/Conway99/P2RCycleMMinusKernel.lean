import Graphs.Conway99.P2IndexSharingZeroCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 `p = 2` Universal `r`-Cycle-at-`a` `M₋` Kernel Theorem

Formalizes the universal `p = 2` (`InvolutionFrame`) `r`-cycle-at-`a` `M₋` kernel and exact outer
degree equation in pure integer arithmetic (**zero floating point, zero `ℝ`, zero `√2`, zero
`native_decide`, zero `sorry`, zero extra axioms**):

For **ANY** involution frame `F : InvolutionFrame G t` of **ANY** Conway-99 graph `G`, **ANY**
`a : Fin 7`, and **ANY** `B : Finset (Fin 7)` with `a ∉ B` (`r = B.card`), let
`U := touchPairOrbits a B` be the `2 r` `Γ₂(v₀)` `t`-orbits touching `a` and some `b ∈ B`, and
define the `t`-invariant (`V_+`) `50`-coordinate vector (`6 r + 3` active vertices for `r ≥ 1`):
`u_C = r · e_{v₀} + r · 1_{{aL, aR}} + 1_{{bL, bR : b ∈ B}} + 1_{U}`.

1. **General `q₂`-Closed Kernel Theorem (`p2_q2Closed_at_index_mminus_kernel`):**
   Whenever `U` is closed under `q₂`-pairing (`∀ u ∈ U, ∃ v ∈ U, IsOrbitQ2 F u v` — valid for
   every `r ∈ {0, 1, …, 6}`, unifying single `r`-cycles, arbitrary `2`-factors of disjoint cycles,
   and `r = 1` induced `L₂(3)` blocks `H_{ab}`), `P2IndexSharingZeroCross` eliminates every
   internal cross-edge, yielding `∑ u_C = 9 r`, `u_Cᵀ M₋ u_C = 0`, `M₋ u_C = 0` globally on all
   `50` quotient coordinates (via `p2_vplus_mminus_psd_and_kernel_lift`), and the exact outer
   degree equation for every orbit `w ∉ U` (`42 - 2 r` orbits) and both `s ∈ {false, true}`:
   `e(orbitVert F w s, ⋃_{u ∈ U} orbitSet F u) = ∑_{u ∈ U} Q(w, u) = r - r · 1_{a ∈ pair(w)} - |pair(w) ∩ B|`.
   (No `ℕ`-subtraction underflow: `(if orbitTouch a w then r else 0) + |pair(w) ∩ B| ≤ r`.)
2. **Universal `r`-Cycle-at-`a` Specialization (`IsRCycleAt`, `p2_rCycle_at_index_mminus_kernel`):**
   For any closed `r`-cycle (`2 ≤ r`, automatically `r ≤ 6`) of `|∩| = 1` `q₂`-pairs sharing `a`
   and visiting pairwise-distinct `b : Fin r → Fin 7 \ {a}`, `touchPairOrbits a (univ.image b)`
   has size `2 r` and is `q₂`-closed, giving the `M₋` kernel and exact outer degree law.
3. **`r = 2` Twin Specialization (`p2_twin_r2_mminus_kernel`):**
   For any Twin pair of `|∩| = 1` `q₂`-pairs on `(a, b₀)` and `(a, b₁)` (`∑ u_C = 18`, `4` orbits
   in `U`), forces `0` edges into `U` from all `8` other `a`-touching orbits and both `{b₀, b₁}`
   orbits (`80` zero `s/o` literals), exact `1` from the `16` mixed orbits, and exact `2` from the
   `12` disjoint orbits.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section P2RCycleDefs

/-- The `2 |B|` `Γ₂(v₀)` `t`-orbits touching both `a` and some index in `B`. -/
def touchPairOrbits (a : Fin 7) (B : Finset (Fin 7)) : Finset (Fin 42) :=
  Finset.univ.filter fun u => orbitTouch a u = true ∧ (orbitI u ∈ B ∨ orbitJ u ∈ B)

/-- Pure-integer `50`-coordinate `V_+` kernel vector
`u_C = r · e_{v₀} + r · 1_{{aL, aR}} + 1_{{bL, bR : b ∈ B}} + 1_{touchPairOrbits a B}`
with `r = B.card`. -/
def rCycleVec50 (a : Fin 7) (B : Finset (Fin 7)) (x : Fin 50) : ℤ :=
  match p2IdxEquiv.symm x with
  | Sum.inl () => (B.card : ℤ)
  | Sum.inr (Sum.inl p) => if p = a then (B.card : ℤ) else if p ∈ B then 1 else 0
  | Sum.inr (Sum.inr u) => if u ∈ touchPairOrbits a B then 1 else 0

/-- A closed `r`-cycle (`2 ≤ r ≤ 6`) of `|∩| = 1` `q₂`-pairs sharing `a : Fin 7`, visiting
pairwise-distinct vertices `b 0, …, b (r - 1) ∈ Fin 7 \ {a}` with alternating orbit parities
`sOut k` (paired with `!(sOut (k + 1))` on `b (k + 1)`). -/
def IsRCycleAt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : G ≃g G}
    (F : InvolutionFrame G t) (a : Fin 7) {r : ℕ} (hr : 2 ≤ r)
    (b : Fin r → Fin 7) (sOut : Fin r → Bool) : Prop :=
  Function.Injective b ∧
  (∀ k : Fin r, b k ≠ a) ∧
  ∀ k : Fin r,
    IsOrbitQ2 F
      (orbitIdxUnord a (b k) (sOut k))
      (orbitIdxUnord a (b ⟨(k.val + 1) % r, Nat.mod_lt _ (by omega)⟩)
        (!(sOut ⟨(k.val + 1) % r, Nat.mod_lt _ (by omega)⟩)))

private lemma sum_fin50_split (g : Fin 50 → ℤ) :
    ∑ x : Fin 50, g x =
      g 0 + (∑ p : Fin 7, g ⟨p.val + 1, by omega⟩) +
        (∑ u : Fin 42, g ⟨u.val + 8, by omega⟩) := by
  rw [← Fintype.sum_equiv p2IdxEquiv (fun c => g (p2IdxEquiv c)) g (fun _ => rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]
  rfl

private lemma orbitTouch_orbitIdxUnord {i j p : Fin 7} (hij : i ≠ j) (s : Bool) :
    orbitTouch p (orbitIdxUnord i j s) = true ↔ p = i ∨ p = j := by
  revert i j p s hij; decide

private lemma orbitIdxUnord_orbitTable (u : Fin 42) :
    orbitIdxUnord (orbitI u) (orbitJ u) (orbitSide u) = u := by
  revert u; decide

private lemma orbitIdxUnord_comm (i j : Fin 7) (s : Bool) :
    orbitIdxUnord i j s = orbitIdxUnord j i s := by
  revert i j s; decide

private lemma orbitIdxUnord_eq_iff {a b₁ b₂ : Fin 7} (h1 : a ≠ b₁) (h2 : a ≠ b₂)
    (s₁ s₂ : Bool) :
    orbitIdxUnord a b₁ s₁ = orbitIdxUnord a b₂ s₂ ↔ b₁ = b₂ ∧ s₁ = s₂ := by
  revert a b₁ b₂ s₁ s₂ h1 h2; decide

private lemma mem_touchPairOrbits_iff {a : Fin 7} {B : Finset (Fin 7)} (ha : a ∉ B)
    (u : Fin 42) :
    u ∈ touchPairOrbits a B ↔ ∃ b ∈ B, ∃ s : Bool, u = orbitIdxUnord a b s := by
  constructor
  · intro hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨hta, hB⟩
    rw [orbitTouch_iff] at hta
    rcases hta with hi | hj
    · rcases hB with hiB | hjB
      · exact (ha (hi ▸ hiB)).elim
      · exact ⟨orbitJ u, hjB, orbitSide u, by rw [← hi, orbitIdxUnord_orbitTable]⟩
    · rcases hB with hiB | hjB
      · exact ⟨orbitI u, hiB, orbitSide u, by rw [← hj, orbitIdxUnord_comm, orbitIdxUnord_orbitTable]⟩
      · exact (ha (hj ▸ hjB)).elim
  · rintro ⟨b, hbB, s, rfl⟩
    have hab : a ≠ b := fun h => ha (h ▸ hbB)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (orbitTouch_orbitIdxUnord hab s).mpr (Or.inl rfl), ?_⟩
    have htb : orbitTouch b (orbitIdxUnord a b s) = true :=
      (orbitTouch_orbitIdxUnord hab s).mpr (Or.inr rfl)
    rcases (orbitTouch_iff b _).mp htb with h | h
    · exact Or.inl (by rw [h]; exact hbB)
    · exact Or.inr (by rw [h]; exact hbB)

private lemma card_touchPairOrbits {a : Fin 7} {B : Finset (Fin 7)} (ha : a ∉ B) :
    (touchPairOrbits a B).card = 2 * B.card := by
  have hbij : (touchPairOrbits a B).card = (B ×ˢ (Finset.univ : Finset Bool)).card := by
    refine (Finset.card_bij (fun (p : Fin 7 × Bool) _ => orbitIdxUnord a p.1 p.2) ?_ ?_ ?_).symm
    · intro p hp
      exact (mem_touchPairOrbits_iff ha _).mpr ⟨p.1, (Finset.mem_product.mp hp).1, p.2, rfl⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : a ≠ p₁.1 := fun h => ha (h ▸ (Finset.mem_product.mp hp₁).1)
      have h2 : a ≠ p₂.1 := fun h => ha (h ▸ (Finset.mem_product.mp hp₂).1)
      obtain ⟨hb, hs⟩ := (orbitIdxUnord_eq_iff h1 h2 p₁.2 p₂.2).mp heq
      exact Prod.ext hb hs
    · intro u hu
      obtain ⟨b, hbB, s, rfl⟩ := (mem_touchPairOrbits_iff ha u).mp hu
      exact ⟨(b, s), Finset.mem_product.mpr ⟨hbB, Finset.mem_univ s⟩, rfl⟩
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

private lemma card_touchPairOrbits_filter_touch {a : Fin 7} {B : Finset (Fin 7)} (ha : a ∉ B)
    (p : Fin 7) :
    ((touchPairOrbits a B).filter fun u => orbitTouch p u = true).card =
      if p = a then 2 * B.card else if p ∈ B then 2 else 0 := by
  by_cases hpa : p = a
  · subst hpa
    rw [ite_eq_left rfl]
    have hflt : ((touchPairOrbits p B).filter fun u => orbitTouch p u = true) =
        touchPairOrbits p B := by
      ext u; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hu; exact (Finset.mem_filter.mp hu).2.1
    rw [hflt, card_touchPairOrbits ha]
  · rw [ite_eq_right hpa]
    by_cases hpB : p ∈ B
    · rw [ite_eq_left hpB]
      have hap : a ≠ p := Ne.symm hpa
      have hflt : ((touchPairOrbits a B).filter fun u => orbitTouch p u = true) =
          {orbitIdxUnord a p false, orbitIdxUnord a p true} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, htp⟩
          obtain ⟨b, hbB, s, rfl⟩ := (mem_touchPairOrbits_iff ha u).mp hu
          have hab : a ≠ b := fun h => ha (h ▸ hbB)
          rcases (orbitTouch_orbitIdxUnord hab s).mp htp with h | h
          · exact (hpa h).elim
          · subst h; cases s <;> simp
        · rintro (rfl | rfl)
          · exact ⟨(mem_touchPairOrbits_iff ha _).mpr ⟨p, hpB, false, rfl⟩,
              (orbitTouch_orbitIdxUnord hap false).mpr (Or.inr rfl)⟩
          · exact ⟨(mem_touchPairOrbits_iff ha _).mpr ⟨p, hpB, true, rfl⟩,
              (orbitTouch_orbitIdxUnord hap true).mpr (Or.inr rfl)⟩
      have hne : orbitIdxUnord a p false ≠ orbitIdxUnord a p true := by
        intro h
        have := ((orbitIdxUnord_eq_iff hap hap false true).mp h).2
        exact Bool.false_ne_true this
      rw [hflt, Finset.card_pair hne]
    · rw [ite_eq_right hpB, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huU, htp⟩
      obtain ⟨b, hbB, s, rfl⟩ := (mem_touchPairOrbits_iff ha u).mp huU
      have hab : a ≠ b := fun h => ha (h ▸ hbB)
      rcases (orbitTouch_orbitIdxUnord hab s).mp htp with h | h
      · exact hpa h
      · exact hpB (h ▸ hbB)

private lemma rCycleVec50_0 (a : Fin 7) (B : Finset (Fin 7)) :
    rCycleVec50 a B 0 = (B.card : ℤ) := by
  have hs : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  simp [rCycleVec50, hs]

private lemma rCycleVec50_edge (a : Fin 7) (B : Finset (Fin 7)) (p : Fin 7) :
    rCycleVec50 a B ⟨p.val + 1, by omega⟩ =
      if p = a then (B.card : ℤ) else if p ∈ B then 1 else 0 := by
  have hs : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
  simp [rCycleVec50, hs]

private lemma rCycleVec50_orb (a : Fin 7) (B : Finset (Fin 7)) (u : Fin 42) :
    rCycleVec50 a B ⟨u.val + 8, by omega⟩ =
      if u ∈ touchPairOrbits a B then 1 else 0 := by
  have hs : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
  simp [rCycleVec50, hs]

private lemma pair_inter_card_eq (B : Finset (Fin 7)) (u : Fin 42) :
    (({orbitI u, orbitJ u} : Finset (Fin 7)) ∩ B).card =
      (if orbitI u ∈ B then 1 else 0) + (if orbitJ u ∈ B then 1 else 0) := by
  rw [Finset.card_eq_sum_ones]
  have hflt : ∑ _p ∈ ({orbitI u, orbitJ u} : Finset (Fin 7)) ∩ B, (1 : ℕ) =
      ∑ p ∈ ({orbitI u, orbitJ u} : Finset (Fin 7)), if p ∈ B then 1 else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext p; simp [and_comm]) fun _ _ => rfl
  rw [hflt, Finset.sum_pair (orbitI_ne_orbitJ u)]

end P2RCycleDefs

section P2RCycleKernel

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

private lemma vPlusAdjMul_0_eq (F : InvolutionFrame G t) (y : Fin 50 → ℤ) :
    F.vPlusAdjMul y 0 = 2 * ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ := by
  rw [InvolutionFrame.vPlusAdjMul, sum_fin50_split, Finset.mul_sum]
  have hs0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  have h0 : F.vPlusAdj 0 0 * y 0 = 0 := by simp [InvolutionFrame.vPlusAdj, hs0]
  have h1 : ∀ p : Fin 7, F.vPlusAdj 0 ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ =
      2 * y ⟨p.val + 1, by omega⟩ := fun p => by
    have hsp : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
    simp [InvolutionFrame.vPlusAdj, hs0, hsp]
  have h2 : ∑ u : Fin 42, F.vPlusAdj 0 ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun u _ => by
      have hsu : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
      simp [InvolutionFrame.vPlusAdj, hs0, hsu]
  rw [h0, zero_add, h2, add_zero]
  exact Finset.sum_congr rfl fun p _ => h1 p

private lemma vPlusAdjMul_edge_eq (F : InvolutionFrame G t) (y : Fin 50 → ℤ) (p : Fin 7) :
    F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ =
      2 * (y 0 + y ⟨p.val + 1, by omega⟩ +
        ∑ u : Fin 42, if orbitTouch p u then y ⟨u.val + 8, by omega⟩ else 0) := by
  rw [InvolutionFrame.vPlusAdjMul, sum_fin50_split]
  have hs0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  have hsp : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
  have h0 : F.vPlusAdj ⟨p.val + 1, by omega⟩ 0 * y 0 = 2 * y 0 := by
    simp [InvolutionFrame.vPlusAdj, hsp, hs0]
  have h1 : ∑ q : Fin 7,
      F.vPlusAdj ⟨p.val + 1, by omega⟩ ⟨q.val + 1, by omega⟩ * y ⟨q.val + 1, by omega⟩ =
      2 * y ⟨p.val + 1, by omega⟩ := by
    rw [Finset.sum_eq_single p]
    · simp [InvolutionFrame.vPlusAdj, hsp]
    · intro q _ hqp
      have hsq : p2IdxEquiv.symm ⟨q.val + 1, by omega⟩ = Sum.inr (Sum.inl q) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl q))
      simp [InvolutionFrame.vPlusAdj, hsp, hsq, hqp.symm]
    · intro hp; exact (hp (Finset.mem_univ _)).elim
  have h2 : ∑ u : Fin 42,
      F.vPlusAdj ⟨p.val + 1, by omega⟩ ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩ =
      2 * ∑ u : Fin 42, if orbitTouch p u then y ⟨u.val + 8, by omega⟩ else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsu : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
    simp only [InvolutionFrame.vPlusAdj, hsp, hsu]
    split_ifs <;> ring
  rw [h0, h1, h2]; ring

private lemma vPlusAdjMul_orb_eq (F : InvolutionFrame G t) (y : Fin 50 → ℤ) (u : Fin 42) :
    F.vPlusAdjMul y ⟨u.val + 8, by omega⟩ =
      2 * (y ⟨(orbitI u).val + 1, by omega⟩ + y ⟨(orbitJ u).val + 1, by omega⟩ +
        ∑ v : Fin 42, orbitQ F u v * y ⟨v.val + 8, by omega⟩) := by
  rw [InvolutionFrame.vPlusAdjMul, sum_fin50_split]
  have hs0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  have hsu : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
  have h0 : F.vPlusAdj ⟨u.val + 8, by omega⟩ 0 * y 0 = 0 := by
    simp [InvolutionFrame.vPlusAdj, hsu, hs0]
  have h1 : ∑ p : Fin 7,
      F.vPlusAdj ⟨u.val + 8, by omega⟩ ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ =
      2 * (y ⟨(orbitI u).val + 1, by omega⟩ + y ⟨(orbitJ u).val + 1, by omega⟩) := by
    have hpt : ∀ p : Fin 7,
        F.vPlusAdj ⟨u.val + 8, by omega⟩ ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ =
          (if p = orbitI u then 2 * y ⟨p.val + 1, by omega⟩ else 0) +
          (if p = orbitJ u then 2 * y ⟨p.val + 1, by omega⟩ else 0) := by
      intro p
      have hsp : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
      simp only [InvolutionFrame.vPlusAdj, hsu, hsp]
      by_cases hi : p = orbitI u
      · have hj : p ≠ orbitJ u := hi ▸ orbitI_ne_orbitJ u
        have ht : orbitTouch p u = true := (orbitTouch_iff p u).mpr (Or.inl hi.symm)
        rw [ht, ite_eq_left hi, ite_eq_right hj]; norm_num
      · by_cases hj : p = orbitJ u
        · have ht : orbitTouch p u = true := (orbitTouch_iff p u).mpr (Or.inr hj.symm)
          rw [ht, ite_eq_right hi, ite_eq_left hj]; norm_num
        · have hnt : orbitTouch p u = false :=
            Bool.eq_false_iff.mpr fun h =>
              ((orbitTouch_iff p u).mp h).elim (fun h' => hi h'.symm) (fun h' => hj h'.symm)
          rw [hnt, ite_eq_right hi, ite_eq_right hj]; norm_num
    simp_rw [hpt, Finset.sum_add_distrib]
    simp [mul_add]
  have h2 : ∑ v : Fin 42,
      F.vPlusAdj ⟨u.val + 8, by omega⟩ ⟨v.val + 8, by omega⟩ * y ⟨v.val + 8, by omega⟩ =
      2 * ∑ v : Fin 42, orbitQ F u v * y ⟨v.val + 8, by omega⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsv : p2IdxEquiv.symm ⟨v.val + 8, by omega⟩ = Sum.inr (Sum.inr v) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr v))
    simp only [InvolutionFrame.vPlusAdj, hsu, hsv]; ring
  rw [h0, zero_add, h1, h2]; ring

/-- For any `w : Fin 42`, `s : Bool`, and `U : Finset (Fin 42)`, the number of neighbors of
`orbitVert F w s` inside `U.biUnion (orbitSet F)` equals `∑ u ∈ U, orbitQNat F w u`. -/
private lemma deg_into_orbitBiUnion (F : InvolutionFrame G t) (U : Finset (Fin 42))
    (w : Fin 42) (s : Bool) :
    (G.neighborFinset (orbitVert F w s) ∩ U.biUnion (orbitSet F)).card =
      ∑ u ∈ U, orbitQNat F w u := by
  have hdisj : (U : Set (Fin 42)).PairwiseDisjoint
      (fun u => G.neighborFinset (orbitVert F w s) ∩ orbitSet F u) :=
    fun u₁ _ u₂ _ hne =>
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        (orbitSet_pairwiseDisjoint F (Finset.mem_coe.mpr (Finset.mem_univ u₁))
          (Finset.mem_coe.mpr (Finset.mem_univ u₂)) hne)
  rw [Finset.inter_biUnion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun u _ => ?_
  cases s
  · rfl
  · exact orbitQNat_t_rep F w u

/-- **Universal `q₂`-Closed `M₋` Kernel & Exact Outer-Degree Theorem at Index `a`:**
For any `a : Fin 7` and `B : Finset (Fin 7)` with `a ∉ B` (`r = B.card`), if
`U := touchPairOrbits a B` is closed under `q₂`-pairing (`∀ u ∈ U, ∃ v ∈ U, IsOrbitQ2 F u v`),
then `y := rCycleVec50 a B` lies globally in `ker(M₋)` (`∑ y = 9 r`, `yᵀ M₋ y = 0`, all `50`
`V_+` rows vanish), and every outside orbit `w ∉ U` (`42 - 2 r` orbits) satisfies the exact
degree identity (with zero `ℕ`-subtraction underflow) for both `s ∈ {false, true}`:
`e(orbitVert F w s, ⋃_{u ∈ U} orbitSet F u) = ∑_{u ∈ U} Q(w, u) = r - r · 1_{a ∈ pair(w)} - |pair(w) ∩ B|`. -/
theorem p2_q2Closed_at_index_mminus_kernel (F : InvolutionFrame G t) {a : Fin 7}
    {B : Finset (Fin 7)} (ha : a ∉ B)
    (hclosed : ∀ u ∈ touchPairOrbits a B, ∃ v ∈ touchPairOrbits a B, IsOrbitQ2 F u v) :
    let U := touchPairOrbits a B
    let y := rCycleVec50 a B
    U.card = 2 * B.card ∧
    ((Finset.univ : Finset (Fin 42)) \ U).card = 42 - 2 * B.card ∧
    p2LinearSum y = 9 * (B.card : ℤ) ∧
    F.vPlusMMinusQuad y = 0 ∧
    (∀ x : Fin 50, F.vPlusMMinusRow y x = 0) ∧
    (∀ w : Fin 42, w ∉ U →
      (if orbitTouch a w then B.card else 0) +
          (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ B).card ≤ B.card ∧
      ∑ u ∈ U, orbitQNat F w u =
        B.card - (if orbitTouch a w then B.card else 0) -
          (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ B).card ∧
      ∀ s : Bool,
        (G.neighborFinset (orbitVert F w s) ∩ U.biUnion (orbitSet F)).card =
          B.card - (if orbitTouch a w then B.card else 0) -
            (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ B).card) := by
  intro U y
  set r : ℤ := (B.card : ℤ)
  have hU_card : U.card = 2 * B.card := card_touchPairOrbits ha
  have hU_compl : ((Finset.univ : Finset (Fin 42)) \ U).card = 42 - 2 * B.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin,
      hU_card]
  have hsum_B : ∀ c : ℤ,
      (∑ p ∈ Finset.univ.erase a, if p ∈ B then c else 0) = r * c := by
    intro c
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hflt : (Finset.univ.erase a).filter (fun p : Fin 7 => p ∈ B) = B := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.2, fun hp => ⟨fun h => ha (h ▸ hp), hp⟩⟩
    rw [hflt]
  have hsum_edge : ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ = 2 * r := by
    simp_rw [y, rCycleVec50_edge]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ite_eq_left rfl]
    have her : ∑ p ∈ Finset.univ.erase a,
        (if p = a then r else if p ∈ B then (1 : ℤ) else 0) =
        ∑ p ∈ Finset.univ.erase a, if p ∈ B then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun p hp => ite_eq_right (Finset.mem_erase.mp hp).1
    rw [her, hsum_B 1]; ring
  have hsum_edge_sq : ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ = r * r + r := by
    simp_rw [y, rCycleVec50_edge]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ite_eq_left rfl]
    have her : ∑ p ∈ Finset.univ.erase a,
        (if p = a then r else if p ∈ B then (1 : ℤ) else 0) *
        (if p = a then r else if p ∈ B then (1 : ℤ) else 0) =
        ∑ p ∈ Finset.univ.erase a, if p ∈ B then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun p hp => by
        rw [ite_eq_right (Finset.mem_erase.mp hp).1]
        split_ifs <;> norm_num
    rw [her, hsum_B 1]; ring
  have hsum_orb : ∑ u : Fin 42, y ⟨u.val + 8, by omega⟩ = 2 * r := by
    simp_rw [y, rCycleVec50_orb]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hflt : Finset.univ.filter (fun u : Fin 42 => u ∈ U) = U := by ext u; simp
    rw [hflt, hU_card]; push_cast; rfl
  have hlin : p2LinearSum y = 9 * r := by
    rw [p2LinearSum, sum_fin50_split]
    have h0 : p2Weight 0 * y 0 = r := by simp [p2Weight, y, rCycleVec50_0, r]
    have h1 : ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ =
        2 * ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by simp [p2Weight]
    have h2 : ∑ u : Fin 42, p2Weight ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩ =
        2 * ∑ u : Fin 42, y ⟨u.val + 8, by omega⟩ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by simp [p2Weight]
    rw [h0, h1, h2, hsum_edge, hsum_orb]; ring
  have hgram : p2GramQuad y = 3 * r * r + 6 * r := by
    rw [p2GramQuad, sum_fin50_split]
    have h0 : p2Weight 0 * (y 0 * y 0) = r * r := by simp [p2Weight, y, rCycleVec50_0, r]
    have h1 : ∑ p : Fin 7,
        p2Weight ⟨p.val + 1, by omega⟩ * (y ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩) =
        2 * ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by simp [p2Weight]
    have h2 : ∑ u : Fin 42,
        p2Weight ⟨u.val + 8, by omega⟩ * (y ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩) =
        2 * ∑ u : Fin 42, y ⟨u.val + 8, by omega⟩ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hsq : y ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩ = y ⟨u.val + 8, by omega⟩ := by
        dsimp only [y]; rw [rCycleVec50_orb]; split_ifs <;> norm_num
      simp [p2Weight, hsq]
    rw [h0, h1, h2, hsum_edge_sq, hsum_orb]; ring
  -- Evaluate `A_+ y` on each coordinate block
  have ha0 : F.vPlusAdjMul y 0 = 4 * r := by
    rw [vPlusAdjMul_0_eq, hsum_edge]; ring
  have ha_edge : ∀ p : Fin 7, F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ =
      if p = a then 8 * r else if p ∈ B then 2 * r + 6 else 2 * r := by
    intro p
    rw [vPlusAdjMul_edge_eq, show y 0 = r from rCycleVec50_0 a B,
      show y ⟨p.val + 1, by omega⟩ = (if p = a then r else if p ∈ B then 1 else 0) from
        rCycleVec50_edge a B p]
    have ht : (∑ u : Fin 42, if orbitTouch p u then y ⟨u.val + 8, by omega⟩ else 0) =
        if p = a then 2 * r else if p ∈ B then 2 else 0 := by
      have hpt : ∀ u : Fin 42,
          (if orbitTouch p u then y ⟨u.val + 8, by omega⟩ else 0) =
            if u ∈ U.filter (fun u => orbitTouch p u = true) then (1 : ℤ) else 0 := fun u => by
        simp only [y, rCycleVec50_orb, Finset.mem_filter]
        by_cases h1 : orbitTouch p u = true <;> by_cases h2 : u ∈ U <;> simp [U, h1, h2]
      simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hflt : Finset.univ.filter (fun u => u ∈ U.filter (fun u => orbitTouch p u = true)) =
          U.filter (fun u => orbitTouch p u = true) := by ext u; simp
      rw [hflt, card_touchPairOrbits_filter_touch ha p]
      split_ifs <;> push_cast
      rfl
    rw [ht]
    split_ifs <;> ring
  have ha_orb_gen : ∀ w : Fin 42, F.vPlusAdjMul y ⟨w.val + 8, by omega⟩ =
      2 * ((if orbitTouch a w then r else 0) +
           ((({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ B).card : ℤ) +
           ∑ u ∈ U, orbitQ F w u) := by
    intro w
    rw [vPlusAdjMul_orb_eq,
      show y ⟨(orbitI w).val + 1, by omega⟩ =
        (if orbitI w = a then r else if orbitI w ∈ B then 1 else 0) from
        rCycleVec50_edge a B (orbitI w),
      show y ⟨(orbitJ w).val + 1, by omega⟩ =
        (if orbitJ w = a then r else if orbitJ w ∈ B then 1 else 0) from
        rCycleVec50_edge a B (orbitJ w),
      pair_inter_card_eq B w]
    have hi_ne_j := orbitI_ne_orbitJ w
    have hg1 :
        (if orbitI w = a then r else if orbitI w ∈ B then 1 else 0) +
        (if orbitJ w = a then r else if orbitJ w ∈ B then 1 else 0) =
        (if orbitTouch a w then r else 0) +
          (((if orbitI w ∈ B then (1 : ℕ) else 0) + (if orbitJ w ∈ B then 1 else 0) : ℕ) : ℤ) := by
      by_cases hi : orbitI w = a
      · have hj : orbitJ w ≠ a := hi ▸ hi_ne_j.symm
        have hiB : orbitI w ∉ B := hi ▸ ha
        have ht : orbitTouch a w = true := (orbitTouch_iff a w).mpr (Or.inl hi)
        rw [ite_eq_left hi, ite_eq_right hj, ite_eq_right hiB, ht]
        by_cases hjB : orbitJ w ∈ B <;> simp [hjB]
      · by_cases hj : orbitJ w = a
        · have hjB : orbitJ w ∉ B := hj ▸ ha
          have ht : orbitTouch a w = true := (orbitTouch_iff a w).mpr (Or.inr hj)
          rw [ite_eq_right hi, ite_eq_left hj, ite_eq_right hjB, ht]
          by_cases hiB : orbitI w ∈ B <;> simp [hiB]; ring
        · have hnt : orbitTouch a w = false :=
            Bool.eq_false_iff.mpr fun h => ((orbitTouch_iff a w).mp h).elim hi hj
          rw [ite_eq_right hi, ite_eq_right hj, hnt]
          by_cases hiB : orbitI w ∈ B <;> by_cases hjB : orbitJ w ∈ B <;> simp [hiB, hjB]
    have hqsum : ∑ u : Fin 42, orbitQ F w u * y ⟨u.val + 8, by omega⟩ =
        ∑ u ∈ U, orbitQ F w u := by
      simp_rw [y, rCycleVec50_orb, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      congr 1; ext u; simp [U]
    rw [hg1, hqsum]
  -- For `u ∈ U`, Zero-Cross kills all internal cross-edges so `∑_{v ∈ U} Q(u, v) = 2`
  have hu_qsum : ∀ u ∈ U, ∑ v ∈ U, orbitQ F u v = 2 := by
    intro u hu
    obtain ⟨v, hv, hq⟩ := hclosed u hu
    have hta_u : orbitTouch a u = true := (Finset.mem_filter.mp hu).2.1
    have hta_v : orbitTouch a v = true := (Finset.mem_filter.mp hv).2.1
    rw [Finset.sum_eq_single v]
    · rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u v).mp hq]; norm_num
    · intro w hw hwv
      have hta_w : orbitTouch a w = true := (Finset.mem_filter.mp hw).2.1
      rw [orbitQ, p2_orbitQNat_eq_zero_of_indexSharing_q2 F hta_u hta_v hq hta_w hwv]
      rfl
    · intro hnv; exact (hnv hv).elim
  have ha_orb_in : ∀ u ∈ U, F.vPlusAdjMul y ⟨u.val + 8, by omega⟩ = 2 * r + 6 := by
    intro u hu
    rw [ha_orb_gen u, hu_qsum u hu]
    have hta : orbitTouch a u = true := (Finset.mem_filter.mp hu).2.1
    have hcard1 : (({orbitI u, orbitJ u} : Finset (Fin 7)) ∩ B).card = 1 := by
      rw [pair_inter_card_eq]
      rcases (Finset.mem_filter.mp hu).2 with ⟨ht, hB⟩
      rcases (orbitTouch_iff a u).mp ht with hi | hj
      · have hiB : orbitI u ∉ B := hi ▸ ha
        have hjB : orbitJ u ∈ B := hB.resolve_left hiB
        simp [hiB, hjB]
      · have hjB : orbitJ u ∉ B := hj ▸ ha
        have hiB : orbitI u ∈ B := hB.resolve_right hjB
        simp [hiB, hjB]
    rw [hta, hcard1]; norm_num; ring
  have hquad : F.vPlusAdjQuad y = 18 * r * r + 18 * r := by
    rw [InvolutionFrame.vPlusAdjQuad, sum_fin50_split, show y 0 = r from rCycleVec50_0 a B, ha0]
    have h1 : ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ * F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ =
        8 * r * r + r * (2 * r + 6) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hterm_a : y ⟨a.val + 1, by omega⟩ * F.vPlusAdjMul y ⟨a.val + 1, by omega⟩ =
          8 * r * r := by
        rw [ha_edge a, ite_eq_left rfl,
          show y ⟨a.val + 1, by omega⟩ = r from by simp [y, rCycleVec50_edge, r]]
        ring
      have her : ∑ p ∈ Finset.univ.erase a,
          y ⟨p.val + 1, by omega⟩ * F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ =
          ∑ p ∈ Finset.univ.erase a, if p ∈ B then (2 * r + 6) else 0 :=
        Finset.sum_congr rfl fun p hp => by
          have hpa := (Finset.mem_erase.mp hp).1
          rw [ha_edge p, ite_eq_right hpa,
            show y ⟨p.val + 1, by omega⟩ = if p ∈ B then 1 else 0 from by
              simp [y, rCycleVec50_edge, hpa]]
          split_ifs <;> ring
      rw [hterm_a, her, hsum_B]
    have h2 : ∑ u : Fin 42, y ⟨u.val + 8, by omega⟩ * F.vPlusAdjMul y ⟨u.val + 8, by omega⟩ =
        (2 * r) * (2 * r + 6) := by
      have hpt : ∀ u : Fin 42,
          y ⟨u.val + 8, by omega⟩ * F.vPlusAdjMul y ⟨u.val + 8, by omega⟩ =
            if u ∈ U then (2 * r + 6) else 0 := fun u => by
        by_cases hu : u ∈ U
        · have hyu : y ⟨u.val + 8, by omega⟩ = 1 := by
            dsimp only [y]; rw [rCycleVec50_orb, ite_eq_left hu]
          rw [hyu, one_mul, ha_orb_in u hu, ite_eq_left hu]
        · have hyu : y ⟨u.val + 8, by omega⟩ = 0 := by
            dsimp only [y]; rw [rCycleVec50_orb, ite_eq_right hu]
          rw [hyu, zero_mul, ite_eq_right hu]
      simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hflt : Finset.univ.filter (fun u : Fin 42 => u ∈ U) = U := by ext u; simp
      rw [hflt, hU_card]; push_cast; ring
    rw [h1, h2]; ring
  have hm0 : F.vPlusMMinusQuad y = 0 := by
    rw [InvolutionFrame.vPlusMMinusQuad, hgram, hquad, hlin]; ring
  have hrows : ∀ x : Fin 50, F.vPlusMMinusRow y x = 0 :=
    (p2_vplus_mminus_psd_and_kernel_lift F y).2.2.mp hm0
  refine ⟨hU_card, hU_compl, hlin, hm0, hrows, fun w hw => ?_⟩
  have hrow := hrows ⟨w.val + 8, by omega⟩
  rw [InvolutionFrame.vPlusMMinusRow, hlin, ha_orb_gen w] at hrow
  have hyw : y ⟨w.val + 8, by omega⟩ = 0 := by
    dsimp only [y]; rw [rCycleVec50_orb, ite_eq_right hw]
  have hwt : p2Weight ⟨w.val + 8, by omega⟩ = 2 := by simp [p2Weight]
  rw [hyw, hwt] at hrow
  have hcast_sum : ∑ u ∈ U, orbitQ F w u = ((∑ u ∈ U, orbitQNat F w u : ℕ) : ℤ) := by
    simp [orbitQ, Nat.cast_sum]
  rw [hcast_sum] at hrow
  have hcast_ite : (if orbitTouch a w then r else 0) =
      ((if orbitTouch a w then B.card else 0 : ℕ) : ℤ) := by
    split_ifs <;> simp [r]
  rw [hcast_ite] at hrow
  have hnat_add :
      (∑ u ∈ U, orbitQNat F w u) +
        (if orbitTouch a w then B.card else 0) +
        (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ B).card = B.card := by
    have hz : ((∑ u ∈ U, orbitQNat F w u : ℕ) : ℤ) +
        ((if orbitTouch a w then B.card else 0 : ℕ) : ℤ) +
        ((({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ B).card : ℤ) = (B.card : ℤ) := by
      dsimp only [r] at hrow; linarith
    exact_mod_cast hz
  have hle : (if orbitTouch a w then B.card else 0) +
      (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ B).card ≤ B.card := by omega
  have heq : ∑ u ∈ U, orbitQNat F w u =
      B.card - (if orbitTouch a w then B.card else 0) -
        (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ B).card := by omega
  exact ⟨hle, heq, fun s => by rw [deg_into_orbitBiUnion, heq]⟩

/-- **Universal `r`-Cycle-at-`a` `M₋` Kernel Theorem (`r ∈ {2, …, 6}`):**
Any closed `r`-cycle `IsRCycleAt F a hr b sOut` of `|∩| = 1` `q₂`-pairs sharing `a : Fin 7`
automatically satisfies `r ≤ 6`, has `q₂`-closed orbit set `U := touchPairOrbits a (univ.image b)`
of size `2 r`, places `u_C = rCycleVec50 a (univ.image b)` globally in `ker(M₋)` (`∑ u_C = 9 r`),
and enforces `e(orbitVert F w s, ⋃_{u ∈ U} orbitSet F u) = r - r · 1_{a ∈ pair(w)} - |pair(w) ∩ B|`
for every `w ∉ U` (`42 - 2 r` orbits) and both `s ∈ {false, true}`. -/
theorem p2_rCycle_at_index_mminus_kernel (F : InvolutionFrame G t) {a : Fin 7} {r : ℕ}
    {hr : 2 ≤ r} {b : Fin r → Fin 7} {sOut : Fin r → Bool}
    (hcyc : IsRCycleAt F a hr b sOut) :
    let B : Finset (Fin 7) := Finset.univ.image b
    let U := touchPairOrbits a B
    let y := rCycleVec50 a B
    r ≤ 6 ∧
    B.card = r ∧
    U.card = 2 * r ∧
    p2LinearSum y = 9 * (r : ℤ) ∧
    F.vPlusMMinusQuad y = 0 ∧
    (∀ x : Fin 50, F.vPlusMMinusRow y x = 0) ∧
    (∀ w : Fin 42, w ∉ U →
      (if orbitTouch a w then r else 0) +
          (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ B).card ≤ r ∧
      ∑ u ∈ U, orbitQNat F w u =
        r - (if orbitTouch a w then r else 0) -
          (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ B).card ∧
      ∀ s : Bool,
        (G.neighborFinset (orbitVert F w s) ∩ U.biUnion (orbitSet F)).card =
          r - (if orbitTouch a w then r else 0) -
            (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ B).card) := by
  intro B U y
  obtain ⟨hinj, hnea, hpair⟩ := hcyc
  have ha : a ∉ B := by
    intro hm
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    exact hnea k hk
  have hB_card : B.card = r := by
    dsimp only [B]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hr6 : r ≤ 6 := by
    have hsub : B ⊆ Finset.univ.erase a := fun p hp =>
      Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hp), Finset.mem_univ p⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
      hB_card] at hle
    exact hle
  have hclosed : ∀ u ∈ U, ∃ v ∈ U, IsOrbitQ2 F u v := by
    intro u hu
    obtain ⟨p, hpB, s, rfl⟩ := (mem_touchPairOrbits_iff ha u).mp hu
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hpB
    by_cases hs : s = sOut k
    · subst hs
      let kn : Fin r := ⟨(k.val + 1) % r, Nat.mod_lt _ (by omega)⟩
      refine ⟨orbitIdxUnord a (b kn) (!(sOut kn)), ?_, hpair k⟩
      exact (mem_touchPairOrbits_iff ha _).mpr
        ⟨b kn, Finset.mem_image_of_mem _ (Finset.mem_univ _), !(sOut kn), rfl⟩
    · have hs_eq : s = !(sOut k) := by
        cases h1 : s <;> cases h2 : sOut k <;> simp_all
      subst hs_eq
      let kp : Fin r := ⟨(k.val + (r - 1)) % r, Nat.mod_lt _ (by omega)⟩
      have hkp_next : (⟨(kp.val + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = k := by
        apply Fin.ext
        dsimp only [kp]
        have hklt : k.val < r := k.isLt
        have h1 : (k.val + (r - 1)) % r + 1 ≡ k.val + (r - 1) + 1 [MOD r] :=
          (Nat.mod_modEq _ _).add_right 1
        have h2 : k.val + (r - 1) + 1 = k.val + r := by omega
        change ((k.val + (r - 1)) % r + 1) % r = k.val
        rw [Nat.ModEq] at h1
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hklt]
      refine ⟨orbitIdxUnord a (b kp) (sOut kp), ?_, ?_⟩
      · exact (mem_touchPairOrbits_iff ha _).mpr
          ⟨b kp, Finset.mem_image_of_mem _ (Finset.mem_univ _), sOut kp, rfl⟩
      · have hpk := hpair kp
        rw [hkp_next] at hpk
        exact isOrbitQ2_symm F hpk
  obtain ⟨hU, _, hlin, hm0, hrows, hout⟩ := p2_q2Closed_at_index_mminus_kernel F ha hclosed
  rw [hB_card] at hU hlin hout
  exact ⟨hr6, hB_card, hU, hlin, hm0, hrows, hout⟩

/-- **`r = 2` Twin Specialization:**
For any two `|∩| = 1` `q₂`-pairs sharing `a : Fin 7` on `{b₀, b₁}` (`b₀ ≠ b₁`, `a ∉ {b₀, b₁}`),
`u_C` (`∑ u_C = 18`) lies in `ker(M₋)` and splits the `38` outside orbits `w ∉ U` into exact
degree classes: `0` on the `8` other `a`-touching orbits and both `{b₀, b₁}` orbits (`80` zero
`s/o` literals), `1` on the `16` mixed orbits, and `2` on the `12` disjoint orbits. -/
theorem p2_twin_r2_mminus_kernel (F : InvolutionFrame G t) {a b₀ b₁ : Fin 7}
    (hb0 : b₀ ≠ a) (hb1 : b₁ ≠ a) (hb01 : b₀ ≠ b₁) (s₀ t₀ : Bool)
    (hq₁ : IsOrbitQ2 F (orbitIdxUnord a b₀ s₀) (orbitIdxUnord a b₁ t₀))
    (hq₂ : IsOrbitQ2 F (orbitIdxUnord a b₀ (!s₀)) (orbitIdxUnord a b₁ (!t₀))) :
    let B : Finset (Fin 7) := {b₀, b₁}
    let U := touchPairOrbits a B
    let y := rCycleVec50 a B
    U.card = 4 ∧
    p2LinearSum y = 18 ∧
    (∀ x : Fin 50, F.vPlusMMinusRow y x = 0) ∧
    (∀ w : Fin 42, w ∉ U →
      (orbitTouch a w = true → ∑ u ∈ U, orbitQNat F w u = 0) ∧
      (orbitTouch b₀ w = true ∧ orbitTouch b₁ w = true → ∑ u ∈ U, orbitQNat F w u = 0) ∧
      (orbitTouch a w = false → (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ B).card = 1 →
        ∑ u ∈ U, orbitQNat F w u = 1) ∧
      (orbitTouch a w = false → (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ B).card = 0 →
        ∑ u ∈ U, orbitQNat F w u = 2)) := by
  intro B U y
  have ha : a ∉ B := by simp [B, hb0.symm, hb1.symm]
  have hB : B.card = 2 := Finset.card_pair hb01
  have hclosed : ∀ u ∈ U, ∃ v ∈ U, IsOrbitQ2 F u v := by
    intro u hu
    obtain ⟨p, hpB, s, rfl⟩ := (mem_touchPairOrbits_iff ha u).mp hu
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hpB
    rcases hpB with rfl | rfl
    · have hs : s = s₀ ∨ s = !s₀ := by cases s <;> cases s₀ <;> decide
      rcases hs with rfl | rfl
      · exact ⟨orbitIdxUnord a b₁ t₀,
          (mem_touchPairOrbits_iff ha _).mpr ⟨b₁, by simp [B], t₀, rfl⟩, hq₁⟩
      · exact ⟨orbitIdxUnord a b₁ (!t₀),
          (mem_touchPairOrbits_iff ha _).mpr ⟨b₁, by simp [B], !t₀, rfl⟩, hq₂⟩
    · have hs : s = t₀ ∨ s = !t₀ := by cases s <;> cases t₀ <;> decide
      rcases hs with rfl | rfl
      · exact ⟨orbitIdxUnord a b₀ s₀,
          (mem_touchPairOrbits_iff ha _).mpr ⟨b₀, by simp [B], s₀, rfl⟩, isOrbitQ2_symm F hq₁⟩
      · exact ⟨orbitIdxUnord a b₀ (!s₀),
          (mem_touchPairOrbits_iff ha _).mpr ⟨b₀, by simp [B], !s₀, rfl⟩, isOrbitQ2_symm F hq₂⟩
  obtain ⟨hU, _, hlin, _, hrows, hout⟩ := p2_q2Closed_at_index_mminus_kernel F ha hclosed
  rw [hB] at hU hlin hout
  refine ⟨hU, by norm_num at hlin; exact hlin, hrows, fun w hw => ?_⟩
  obtain ⟨_, heq, _⟩ := hout w hw
  refine ⟨fun hta => by simp only [hta, ↓reduceIte, Nat.sub_self, Nat.zero_sub] at heq; exact heq, ?_,
    fun hta hc1 => by rw [hta, hc1] at heq; simpa using heq,
    fun hta hc0 => by rw [hta, hc0] at heq; simpa using heq⟩
  rintro ⟨ht0, ht1⟩
  have hsub : B ⊆ ({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ B := by
    intro p hp
    refine Finset.mem_inter.mpr ⟨?_, hp⟩
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hp with h | h
    · rw [h]; exact ((orbitTouch_iff b₀ w).mp ht0).imp Eq.symm Eq.symm
    · rw [h]; exact ((orbitTouch_iff b₁ w).mp ht1).imp Eq.symm Eq.symm
  have hge : 2 ≤ (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ B).card := by
    rw [← hB]; exact Finset.card_le_card hsub
  cases hta : orbitTouch a w
  · rw [heq, hta]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
    exact Nat.sub_eq_zero_of_le hge
  · simp only [hta, ↓reduceIte, Nat.sub_self, Nat.zero_sub] at heq; exact heq

end P2RCycleKernel

end Graphs.Conway99
