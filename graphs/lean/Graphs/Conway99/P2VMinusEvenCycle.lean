import Graphs.Conway99.P2V0Kernel50
import Graphs.Conway99.P2IndexSharingZeroCross
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 `p = 2` Antisymmetric `V_-` Even-Holonomy `r`-Cycle Theorem & No `t`-Invariant `C₂₂` (`V5-11` Part 1)

Formalizes `#1551` Mission A1 + the `2`-line No `t`-invariant `C₂₂` theorem in pure integer
arithmetic (**zero floating point, zero `ℝ`, zero `√2`, zero `native_decide`, zero `sorry`, zero
extra axioms, zero edits to existing proofs**), unconditionally on **EVERY** involution frame
`F : InvolutionFrame G t` (no `G_{L₂(3)} = ∅` or `n₁ = 0` hypothesis required):

1. **Universal `V_-` (`3 G₀ - A_- ⪰ 0`) Even-Holonomy `G₁`-Matching `r`-Cycle Theorem
   (`p2_vminus_even_cycle_chord_bound`):**
   For any `r ∈ {4, 5, 6, 7}` (`4 ≤ r`), any `r`-cycle `(a₀, …, a_{r-1})` in `K₇`, and orbits
   `u_k` on `{a_k, a_{k+1}}` with even `ℤ/2`-holonomy (`p2G1MinusSign (a_k) (u_k) = σ_k ε_k`,
   `p2G1MinusSign (a_{k+1}) (u_k) = σ_k ε_{k+1}`) and `B_σ(k, k+1) = σ_k σ_{k+1} B(u_k, u_{k+1}) = +1`:
   - Setting `y = ∑_k ε_k e_{a_k} + 2 ∑_k σ_k e_{u_k}` (`y(v₀) = 0`) yields the exact identity
     **`yᵀ (3 G₀ - A_-) y = -8 ∑_{ordered chord (i, j)} B_σ(i, j) = -16 ∑_{i < j, chord} B_σ(i, j) ≥ 0`**;
   - For **`r ∈ {4, 5, 6}`**, vanishing triggers `p2_vminus_psd_and_kernel_lift` on an outside orbit
     `w` touching `a₀` and some `b ∉ im(a)`, yielding the parity contradiction `2 ℤ ∋ ±1`, hence
     **`∑_{i < j, chord} B_σ(i, j) ≤ -1`** (`∑_{ordered chord} B_σ ≤ -2`) **strictly**;
   - By `λ = 1` on `v_k ~ v_{k+1}` (unique common neighbor `g1Vert(a_{k+1}, ε_{k+1}) ∈ N(v₀)`),
     **every short chord `{k, k+2}` has `s_σ(k, k+2) = 0`**, giving:
     - `r = 5`: `1 ≤ ∑_{i < j, chord} o_σ(i, j)` across all `5` chords;
     - `r = 6`: `1 + ∑_{k < 3} s_σ(k, k+3) ≤ ∑_{i < j, chord} o_σ(i, j)` across all `9` chords;
     - `r = 7`: if `∑_{chord} B_σ = 0`, then `∀ w ∉ U`,
       `2 ∑_k σ_k B(w, u_k) = -(sgn_sum(w))`.

2. **`r = 4` `o`-Chord Forcing & Both-Chords `V_+` Kernel
   (`p2_vminus_r4_ochord_and_both_chords_vplus_kernel`):**
   - At `r = 4`, both chords `{0, 2}` and `{1, 3}` are short (`s_σ = 0`), forcing
     **`o_σ(0, 2) = 1 ∨ o_σ(1, 3) = 1`** (and in the canonical `S`-orbit gauge `ε ≡ 1, σ ≡ 1`:
     **`orbitOpp F (u 0) (u 2) = 1 ∨ orbitOpp F (u 1) (u 3) = 1`**);
   - If **both** chords have `o_σ(0, 2) = 1 ∧ o_σ(1, 3) = 1`, then
     `z = 2 e_{v₀} + 1_{a₀..a₃} + 1_{u₀..u₃}` (`∑ z = 18`) lies in **`ker(M₋|_{V_+})`** globally,
     forcing **`∑_{k : Fin 4} Q(w, u_k) = 2 - |pair(w) ∩ {a₀..a₃}|`** for all `38` outside orbits
     `w ∉ {u₀..u₃}` (including `Q = s = o = 0` on all `8` other `{a₀..a₃}` orbits = `64` zero lits).

3. **No `t`-Invariant Hoffman `22`-Coclique (`p2_no_t_invariant_hoffman_coclique_22`):**
   For **ANY** involution frame `F : InvolutionFrame G t` and **ANY** independent set `C : Finset V`
   of size `22`, `C` cannot be `t`-invariant (`v₀ ∈ C ⇒ 2 ∣ 21` contradiction; `v₀ ∉ C ⇒ M_+ 1_C = 0`
   forces `|N(v₀) ∩ C| = 4`, contradicting `v ∈ N(v₀) ∩ C ⇒ v ~ t(v) ∈ C`).
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section P2VMinusEvenCycleDefs

/-- Next index modulo `r` on `Fin r`. -/
def finNext {r : ℕ} (k : Fin r) : Fin r :=
  ⟨(k.val + 1) % r, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => by cases h; exact Fin.elim0 k))⟩

/-- Previous index modulo `r` on `Fin r`. -/
def finPrev {r : ℕ} (k : Fin r) : Fin r :=
  ⟨(k.val + r - 1) % r, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => by cases h; exact Fin.elim0 k))⟩

/-- Two indices `i, j : Fin r` form a chord of the `r`-cycle (`i ≠ j`, `j ≠ i + 1`, `i ≠ j + 1`). -/
def IsCycleChord {r : ℕ} (i j : Fin r) : Prop :=
  i ≠ j ∧ finNext i ≠ j ∧ finNext j ≠ i

instance instDecidableIsCycleChord {r : ℕ} (i j : Fin r) : Decidable (IsCycleChord i j) := by
  unfold IsCycleChord; infer_instance

/-- Pure-integer `50`-coordinate `V_-` test vector
`y = ∑_k ε_k · e_{a_k} + 2 ∑_k σ_k · e_{u_k}` (`y 0 = 0`). -/
def evenCycleVec50 {r : ℕ} (a : Fin r → Fin 7) (u : Fin r → Fin 42)
    (ε σ : Fin r → ℤ) (x : Fin 50) : ℤ :=
  match p2IdxEquiv.symm x with
  | Sum.inl () => 0
  | Sum.inr (Sum.inl p) => ∑ k : Fin r, if a k = p then ε k else 0
  | Sum.inr (Sum.inr w) => ∑ k : Fin r, if u k = w then 2 * σ k else 0

/-- Pure-integer `50`-coordinate `V_+` kernel vector for an `r = 4` even-holonomy cycle with both
chords having `o_σ = 1`: `z = 2 e_{v₀} + 1_{a₀..a₃} + 1_{u₀..u₃}` (`∑ z = 18`). -/
def r4BothChordsVec50 (a : Fin 4 → Fin 7) (u : Fin 4 → Fin 42) (x : Fin 50) : ℤ :=
  match p2IdxEquiv.symm x with
  | Sum.inl () => 2
  | Sum.inr (Sum.inl p) => ∑ k : Fin 4, if a k = p then 1 else 0
  | Sum.inr (Sum.inr w) => ∑ k : Fin 4, if u k = w then 1 else 0

section FrameDefs

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- Gauge-covariant same-side indicator `s_σ(u, v) ∈ {0, 1}` for signs `σ₁, σ₂ ∈ {-1, 1}`. -/
noncomputable def orbitSameSigned (F : InvolutionFrame G t) (u v : Fin 42) (σ₁ σ₂ : ℤ) : ℤ :=
  if σ₁ = σ₂ then orbitSame F u v else orbitOpp F u v

/-- Gauge-covariant opposite-side indicator `o_σ(u, v) ∈ {0, 1}` for signs `σ₁, σ₂ ∈ {-1, 1}`. -/
noncomputable def orbitOppSigned (F : InvolutionFrame G t) (u v : Fin 42) (σ₁ σ₂ : ℤ) : ℤ :=
  if σ₁ = σ₂ then orbitOpp F u v else orbitSame F u v

/-- An even-holonomy `G₁`-matching `r`-cycle (`4 ≤ r ≤ 7`) in `F : InvolutionFrame G t`:
injective vertices `a : Fin r → Fin 7`, orbits `u : Fin r → Fin 42` with `u k` on
`{a k, a (k + 1)}`, gauge signs `ε, σ : Fin r → {-1, 1}` matching `p2G1MinusSign`, and
`B_σ(k, k + 1) = σ_k σ_{k+1} B(u_k, u_{k+1}) = +1` around the cycle. -/
def IsEvenHolonomyG1Cycle (F : InvolutionFrame G t) {r : ℕ} (_hr : 4 ≤ r)
    (a : Fin r → Fin 7) (u : Fin r → Fin 42) (ε σ : Fin r → ℤ) : Prop :=
  Function.Injective a ∧
  (∀ k : Fin r, (ε k = 1 ∨ ε k = -1) ∧ (σ k = 1 ∨ σ k = -1)) ∧
  (∀ k : Fin r,
    ({orbitI (u k), orbitJ (u k)} : Finset (Fin 7)) = {a k, a (finNext k)} ∧
    p2G1MinusSign (a k) (u k) = σ k * ε k ∧
    p2G1MinusSign (a (finNext k)) (u k) = σ k * ε (finNext k) ∧
    σ k * σ (finNext k) * orbitDiff F (u k) (u (finNext k)) = 1)

end FrameDefs

/-! ### Section 1: Pure `Fin r` / `Fin 50` / `V_-` Helpers -/

private lemma ec_sum_fin50 (g : Fin 50 → ℤ) :
    ∑ x : Fin 50, g x =
      g 0 + (∑ p : Fin 7, g ⟨p.val + 1, by omega⟩) +
        (∑ u : Fin 42, g ⟨u.val + 8, by omega⟩) := by
  rw [← Fintype.sum_equiv p2IdxEquiv (fun c => g (p2IdxEquiv c)) g (fun _ => rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]
  rfl

private lemma finNext_finPrev {r : ℕ} (k : Fin r) : finNext (finPrev k) = k := by
  ext; dsimp [finNext, finPrev]
  have hk := k.isLt
  have hr : 0 < r := by omega
  by_cases h0 : k.val = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : r - 1 < r)]
    have : r - 1 + 1 = r := by omega
    rw [this, Nat.mod_self]
  · have h1 : k.val + r - 1 = (k.val - 1) + r := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 1 < r)]
    have h2 : k.val - 1 + 1 = k.val := by omega
    rw [h2, Nat.mod_eq_of_lt hk]

private lemma finPrev_finNext {r : ℕ} (k : Fin r) : finPrev (finNext k) = k := by
  ext; dsimp [finNext, finPrev]
  have hk := k.isLt
  by_cases hlast : k.val + 1 = r
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : r - 1 < r)]; omega
  · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < r)]
    have h1 : k.val + 1 + r - 1 = k.val + r := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

private lemma finNext_ne_self {r : ℕ} (hr : 2 ≤ r) (k : Fin r) : finNext k ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [finNext] at hv
  have hk := k.isLt
  by_cases hlast : k.val + 1 = r
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < r)] at hv; omega

private lemma finNext_ne_finPrev {r : ℕ} (hr : 3 ≤ r) (k : Fin r) : finNext k ≠ finPrev k := by
  intro h
  have h2 := congrArg finNext h
  rw [finNext_finPrev] at h2
  have hv := congrArg Fin.val h2
  dsimp [finNext] at hv
  have hk := k.isLt
  by_cases h1 : k.val + 1 < r
  · rw [Nat.mod_eq_of_lt h1] at hv
    by_cases h2' : k.val + 1 + 1 < r
    · rw [Nat.mod_eq_of_lt h2'] at hv; omega
    · have heq : k.val + 1 + 1 = r := by omega
      rw [heq, Nat.mod_self] at hv; omega
  · have heq : k.val + 1 = r := by omega
    rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : 1 < r)] at hv; omega

private lemma finNext_eq_iff {r : ℕ} (i j : Fin r) : finNext i = j ↔ i = finPrev j := by
  constructor
  · rintro rfl; exact (finPrev_finNext i).symm
  · rintro rfl; exact finNext_finPrev j

private lemma ec_u_injective {r : ℕ} (hr : 4 ≤ r) {a : Fin r → Fin 7} {u : Fin r → Fin 42}
    (ha : Function.Injective a)
    (hpair : ∀ k : Fin r, ({orbitI (u k), orbitJ (u k)} : Finset (Fin 7)) = {a k, a (finNext k)}) :
    Function.Injective u := by
  intro i j hij
  have hp : ({a i, a (finNext i)} : Finset (Fin 7)) = {a j, a (finNext j)} := by
    rw [← hpair i, ← hpair j, hij]
  have h1 : a i ∈ ({a j, a (finNext j)} : Finset (Fin 7)) := hp ▸ by simp
  have h2 : a (finNext i) ∈ ({a j, a (finNext j)} : Finset (Fin 7)) := hp ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1
  · exact ha h1
  · rcases h2 with h2 | h2
    · have hi : i = finNext j := ha h1
      have hj : finNext i = j := ha h2
      have hcontra : finNext j = finPrev j := hi.symm.trans ((finNext_eq_iff i j).mp hj)
      exact (finNext_ne_finPrev (by omega) j hcontra).elim
    · exact (finNext_ne_self (by omega) i (ha (h1.trans h2.symm)).symm).elim

private lemma ec_p2G1MinusSign_eq_zero_of_not_mem (p : Fin 7) (u : Fin 42)
    (h : p ∉ ({orbitI u, orbitJ u} : Finset (Fin 7))) : p2G1MinusSign p u = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  simp [p2G1MinusSign, Ne.symm h.1, Ne.symm h.2]

private lemma ec_sign_sq {s : ℤ} (hs : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases hs with rfl | rfl <;> norm_num

private lemma ec_evenCycleVec50_0 {r : ℕ} (a : Fin r → Fin 7) (u : Fin r → Fin 42)
    (ε σ : Fin r → ℤ) : evenCycleVec50 a u ε σ 0 = 0 := by
  have hs : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  simp [evenCycleVec50, hs]

private lemma ec_evenCycleVec50_edge {r : ℕ} (a : Fin r → Fin 7) (u : Fin r → Fin 42)
    (ε σ : Fin r → ℤ) (p : Fin 7) :
    evenCycleVec50 a u ε σ ⟨p.val + 1, by omega⟩ = ∑ k : Fin r, if a k = p then ε k else 0 := by
  have hs : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
  simp [evenCycleVec50, hs]

private lemma ec_evenCycleVec50_orb {r : ℕ} (a : Fin r → Fin 7) (u : Fin r → Fin 42)
    (ε σ : Fin r → ℤ) (w : Fin 42) :
    evenCycleVec50 a u ε σ ⟨w.val + 8, by omega⟩ = ∑ k : Fin r, if u k = w then 2 * σ k else 0 := by
  have hs : p2IdxEquiv.symm ⟨w.val + 8, by omega⟩ = Sum.inr (Sum.inr w) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr w))
  simp [evenCycleVec50, hs]

private lemma ec_r4Vec50_0 (a : Fin 4 → Fin 7) (u : Fin 4 → Fin 42) :
    r4BothChordsVec50 a u 0 = 2 := by
  have hs : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  simp [r4BothChordsVec50, hs]

private lemma ec_r4Vec50_edge (a : Fin 4 → Fin 7) (u : Fin 4 → Fin 42) (p : Fin 7) :
    r4BothChordsVec50 a u ⟨p.val + 1, by omega⟩ = ∑ k : Fin 4, if a k = p then 1 else 0 := by
  have hs : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
  simp [r4BothChordsVec50, hs]

private lemma ec_r4Vec50_orb (a : Fin 4 → Fin 7) (u : Fin 4 → Fin 42) (w : Fin 42) :
    r4BothChordsVec50 a u ⟨w.val + 8, by omega⟩ = ∑ k : Fin 4, if u k = w then 1 else 0 := by
  have hs : p2IdxEquiv.symm ⟨w.val + 8, by omega⟩ = Sum.inr (Sum.inr w) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr w))
  simp [r4BothChordsVec50, hs]

section FrameVMinusHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

private lemma ec_orbitSame_symm (F : InvolutionFrame G t) (u v : Fin 42) :
    orbitSame F u v = orbitSame F v u := by
  simp only [orbitSame, G.adj_comm]

private lemma ec_orbitOpp_symm (F : InvolutionFrame G t) (u v : Fin 42) :
    orbitOpp F u v = orbitOpp F v u := by
  unfold orbitOpp
  have h : G.Adj (orbitRep F u) (t (orbitRep F v)) ↔ G.Adj (orbitRep F v) (t (orbitRep F u)) := by
    constructor
    · intro hadj
      have h1 := t.map_rel_iff.mpr hadj
      rw [F.ht2] at h1; exact G.adj_symm h1
    · intro hadj
      have h1 := t.map_rel_iff.mpr hadj
      rw [F.ht2] at h1; exact G.adj_symm h1
  simp [h]

private lemma ec_orbitDiff_symm (F : InvolutionFrame G t) (u v : Fin 42) :
    orbitDiff F u v = orbitDiff F v u := by
  unfold orbitDiff; rw [ec_orbitSame_symm, ec_orbitOpp_symm]

private lemma ec_orbitDiff_self (F : InvolutionFrame G t) (u : Fin 42) :
    orbitDiff F u u = 0 := by
  have h := p2_no_edges_of_orbitQNat_eq_zero F (orbitQNat_self_eq_zero F u)
  unfold orbitDiff; rw [h.2.1, h.2.2]; norm_num

private lemma ec_orbitSame_add_opp (F : InvolutionFrame G t) (u v : Fin 42) :
    orbitSame F u v + orbitOpp F u v = orbitQ F u v := by
  unfold orbitSame orbitOpp orbitQ orbitQNat orbitSet
  have hne : orbitRep F v ≠ t (orbitRep F v) := orbitRep_ne_t F v
  by_cases h1 : G.Adj (orbitRep F u) (orbitRep F v) <;>
    by_cases h2 : G.Adj (orbitRep F u) (t (orbitRep F v))
  · have hEq : G.neighborFinset (orbitRep F u) ∩ {orbitRep F v, t (orbitRep F v)} =
        {orbitRep F v, t (orbitRep F v)} := by
      ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, and_iff_right_iff_imp]
      rintro (rfl | rfl); exact h1; exact h2
    rw [hEq, Finset.card_pair hne]; simp [h1, h2]
  · have hEq : G.neighborFinset (orbitRep F u) ∩ {orbitRep F v, t (orbitRep F v)} =
        {orbitRep F v} := by
      ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨ha, rfl | rfl⟩; exact rfl; exact (h2 ha).elim
      · rintro rfl; exact ⟨h1, Or.inl rfl⟩
    rw [hEq, Finset.card_singleton]; simp [h1, h2]
  · have hEq : G.neighborFinset (orbitRep F u) ∩ {orbitRep F v, t (orbitRep F v)} =
        {t (orbitRep F v)} := by
      ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨ha, rfl | rfl⟩; exact (h1 ha).elim; exact rfl
      · rintro rfl; exact ⟨h2, Or.inr rfl⟩
    rw [hEq, Finset.card_singleton]; simp [h1, h2]
  · have hEq : G.neighborFinset (orbitRep F u) ∩ {orbitRep F v, t (orbitRep F v)} = ∅ := by
      ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro ha (rfl | rfl); exact h1 ha; exact h2 ha
    rw [hEq, Finset.card_empty]; simp [h1, h2]

private lemma ec_orbitSameSigned_sub_opp (F : InvolutionFrame G t) (u v : Fin 42)
    {σ₁ σ₂ : ℤ} (h1 : σ₁ = 1 ∨ σ₁ = -1) (h2 : σ₂ = 1 ∨ σ₂ = -1) :
    orbitSameSigned F u v σ₁ σ₂ - orbitOppSigned F u v σ₁ σ₂ =
      σ₁ * σ₂ * orbitDiff F u v := by
  unfold orbitSameSigned orbitOppSigned orbitDiff
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp

private lemma ec_orbitSameSigned_add_opp (F : InvolutionFrame G t) (u v : Fin 42)
    (σ₁ σ₂ : ℤ) :
    orbitSameSigned F u v σ₁ σ₂ + orbitOppSigned F u v σ₁ σ₂ = orbitQ F u v := by
  unfold orbitSameSigned orbitOppSigned
  split_ifs
  · exact ec_orbitSame_add_opp F u v
  · rw [add_comm]; exact ec_orbitSame_add_opp F u v

private lemma ec_vMinusAdjMul_0 (F : InvolutionFrame G t) (y : Fin 50 → ℤ) :
    F.vMinusAdjMul y 0 = 0 := by
  rw [InvolutionFrame.vMinusAdjMul, ec_sum_fin50]
  have hs0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  have h0 : F.vMinusAdj 0 0 * y 0 = 0 := by simp [InvolutionFrame.vMinusAdj, hs0]
  have h1 : ∑ p : Fin 7, F.vMinusAdj 0 ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun p _ => by
      have hsp : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
      simp [InvolutionFrame.vMinusAdj, hs0, hsp]
  have h2 : ∑ u : Fin 42, F.vMinusAdj 0 ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun u _ => by
      have hsu : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
      simp [InvolutionFrame.vMinusAdj, hs0, hsu]
  rw [h0, h1, h2]; norm_num

private lemma ec_vMinusAdjMul_edge (F : InvolutionFrame G t) (y : Fin 50 → ℤ) (p : Fin 7) :
    F.vMinusAdjMul y ⟨p.val + 1, by omega⟩ =
      2 * (-y ⟨p.val + 1, by omega⟩ +
        ∑ u : Fin 42, p2G1MinusSign p u * y ⟨u.val + 8, by omega⟩) := by
  rw [InvolutionFrame.vMinusAdjMul, ec_sum_fin50]
  have hs0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  have hsp : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
  have h0 : F.vMinusAdj ⟨p.val + 1, by omega⟩ 0 * y 0 = 0 := by
    simp [InvolutionFrame.vMinusAdj, hsp, hs0]
  have h1 : ∑ q : Fin 7, F.vMinusAdj ⟨p.val + 1, by omega⟩ ⟨q.val + 1, by omega⟩ *
        y ⟨q.val + 1, by omega⟩ = -2 * y ⟨p.val + 1, by omega⟩ := by
    rw [Finset.sum_eq_single p]
    · simp [InvolutionFrame.vMinusAdj, hsp]
    · intro q _ hqp
      have hsq : p2IdxEquiv.symm ⟨q.val + 1, by omega⟩ = Sum.inr (Sum.inl q) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl q))
      simp [InvolutionFrame.vMinusAdj, hsp, hsq, hqp.symm]
    · intro hp; exact (hp (Finset.mem_univ _)).elim
  have h2 : ∑ u : Fin 42, F.vMinusAdj ⟨p.val + 1, by omega⟩ ⟨u.val + 8, by omega⟩ *
        y ⟨u.val + 8, by omega⟩ =
      2 * ∑ u : Fin 42, p2G1MinusSign p u * y ⟨u.val + 8, by omega⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsu : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
    simp only [InvolutionFrame.vMinusAdj, hsp, hsu]; ring
  rw [h0, zero_add, h1, h2]; ring

private lemma ec_vMinusAdjMul_orb (F : InvolutionFrame G t) (y : Fin 50 → ℤ) (w : Fin 42) :
    F.vMinusAdjMul y ⟨w.val + 8, by omega⟩ =
      2 * ((∑ p : Fin 7, p2G1MinusSign p w * y ⟨p.val + 1, by omega⟩) +
        ∑ v : Fin 42, orbitDiff F w v * y ⟨v.val + 8, by omega⟩) := by
  rw [InvolutionFrame.vMinusAdjMul, ec_sum_fin50]
  have hs0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  have hsw : p2IdxEquiv.symm ⟨w.val + 8, by omega⟩ = Sum.inr (Sum.inr w) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr w))
  have h0 : F.vMinusAdj ⟨w.val + 8, by omega⟩ 0 * y 0 = 0 := by
    simp [InvolutionFrame.vMinusAdj, hsw, hs0]
  have h1 : ∑ p : Fin 7, F.vMinusAdj ⟨w.val + 8, by omega⟩ ⟨p.val + 1, by omega⟩ *
        y ⟨p.val + 1, by omega⟩ =
      2 * ∑ p : Fin 7, p2G1MinusSign p w * y ⟨p.val + 1, by omega⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsp : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
    simp only [InvolutionFrame.vMinusAdj, hsw, hsp]; ring
  have h2 : ∑ v : Fin 42, F.vMinusAdj ⟨w.val + 8, by omega⟩ ⟨v.val + 8, by omega⟩ *
        y ⟨v.val + 8, by omega⟩ =
      2 * ∑ v : Fin 42, orbitDiff F w v * y ⟨v.val + 8, by omega⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsv : p2IdxEquiv.symm ⟨v.val + 8, by omega⟩ = Sum.inr (Sum.inr v) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr v))
    simp only [InvolutionFrame.vMinusAdj, hsw, hsv]; ring
  rw [h0, zero_add, h1, h2]; ring

private lemma ec_vPlusAdjMul_0 (F : InvolutionFrame G t) (y : Fin 50 → ℤ) :
    F.vPlusAdjMul y 0 = 2 * ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ := by
  rw [InvolutionFrame.vPlusAdjMul, ec_sum_fin50, Finset.mul_sum]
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

private lemma ec_vPlusAdjMul_edge (F : InvolutionFrame G t) (y : Fin 50 → ℤ) (p : Fin 7) :
    F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ =
      2 * (y 0 + y ⟨p.val + 1, by omega⟩ +
        ∑ u : Fin 42, if orbitTouch p u then y ⟨u.val + 8, by omega⟩ else 0) := by
  rw [InvolutionFrame.vPlusAdjMul, ec_sum_fin50]
  have hs0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  have hsp : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
  have h0 : F.vPlusAdj ⟨p.val + 1, by omega⟩ 0 * y 0 = 2 * y 0 := by
    simp [InvolutionFrame.vPlusAdj, hsp, hs0]
  have h1 : ∑ q : Fin 7, F.vPlusAdj ⟨p.val + 1, by omega⟩ ⟨q.val + 1, by omega⟩ *
        y ⟨q.val + 1, by omega⟩ = 2 * y ⟨p.val + 1, by omega⟩ := by
    rw [Finset.sum_eq_single p]
    · simp [InvolutionFrame.vPlusAdj, hsp]
    · intro q _ hqp
      have hsq : p2IdxEquiv.symm ⟨q.val + 1, by omega⟩ = Sum.inr (Sum.inl q) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl q))
      simp [InvolutionFrame.vPlusAdj, hsp, hsq, hqp.symm]
    · intro hp; exact (hp (Finset.mem_univ _)).elim
  have h2 : ∑ u : Fin 42, F.vPlusAdj ⟨p.val + 1, by omega⟩ ⟨u.val + 8, by omega⟩ *
        y ⟨u.val + 8, by omega⟩ =
      2 * ∑ u : Fin 42, if orbitTouch p u then y ⟨u.val + 8, by omega⟩ else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsu : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
    simp only [InvolutionFrame.vPlusAdj, hsp, hsu]
    split_ifs <;> ring
  rw [h0, h1, h2]; ring

private lemma ec_vPlusAdjMul_orb (F : InvolutionFrame G t) (y : Fin 50 → ℤ) (w : Fin 42) :
    F.vPlusAdjMul y ⟨w.val + 8, by omega⟩ =
      2 * (y ⟨(orbitI w).val + 1, by omega⟩ + y ⟨(orbitJ w).val + 1, by omega⟩ +
        ∑ u : Fin 42, orbitQ F w u * y ⟨u.val + 8, by omega⟩) := by
  rw [InvolutionFrame.vPlusAdjMul, ec_sum_fin50]
  have hs0 : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  have hsw : p2IdxEquiv.symm ⟨w.val + 8, by omega⟩ = Sum.inr (Sum.inr w) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr w))
  have h0 : F.vPlusAdj ⟨w.val + 8, by omega⟩ 0 * y 0 = 0 := by
    simp [InvolutionFrame.vPlusAdj, hsw, hs0]
  have h1 : ∑ p : Fin 7, F.vPlusAdj ⟨w.val + 8, by omega⟩ ⟨p.val + 1, by omega⟩ *
        y ⟨p.val + 1, by omega⟩ =
      2 * (y ⟨(orbitI w).val + 1, by omega⟩ + y ⟨(orbitJ w).val + 1, by omega⟩) := by
    have hpt : ∀ p : Fin 7, F.vPlusAdj ⟨w.val + 8, by omega⟩ ⟨p.val + 1, by omega⟩ *
        y ⟨p.val + 1, by omega⟩ =
        if p = orbitI w ∨ p = orbitJ w then 2 * y ⟨p.val + 1, by omega⟩ else 0 := fun p => by
      have hsp : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
        p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
      simp only [InvolutionFrame.vPlusAdj, hsw, hsp]
      have ht : orbitTouch p w = true ↔ p = orbitI w ∨ p = orbitJ w := by
        rw [orbitTouch_iff, eq_comm (a := orbitI w), eq_comm (a := orbitJ w)]
      by_cases hp : p = orbitI w ∨ p = orbitJ w
      · rw [ite_eq_left (ht.mpr hp), ite_eq_left hp]
      · have hnf : ¬ orbitTouch p w = true := fun h => hp (ht.mp h)
        rw [ite_eq_right hnf, ite_eq_right hp, zero_mul]
    simp_rw [hpt, ← Finset.sum_filter]
    have hflt : (Finset.univ : Finset (Fin 7)).filter (fun p => p = orbitI w ∨ p = orbitJ w) =
        {orbitI w, orbitJ w} := by ext p; simp
    rw [hflt, Finset.sum_pair (orbitI_ne_orbitJ w)]; ring
  have h2 : ∑ u : Fin 42, F.vPlusAdj ⟨w.val + 8, by omega⟩ ⟨u.val + 8, by omega⟩ *
        y ⟨u.val + 8, by omega⟩ =
      2 * ∑ u : Fin 42, orbitQ F w u * y ⟨u.val + 8, by omega⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsu : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
    simp only [InvolutionFrame.vPlusAdj, hsw, hsu]; ring
  rw [h0, zero_add, h1, h2]; ring

/-- Signed representative vertex of orbit `u` under `σ ∈ {-1, 1}`. -/
private noncomputable def ecSignedVert (F : InvolutionFrame G t) (u : Fin 42) (σ : ℤ) : V :=
  if σ = 1 then orbitRep F u else t (orbitRep F u)

/-- Signed `G₁` vertex `F.edge p (e = -1)` for `e ∈ {-1, 1}`. -/
private noncomputable def ecG1Vert (F : InvolutionFrame G t) (p : Fin 7) (e : ℤ) : V :=
  F.edge p (decide (e = -1))

private lemma ecSignedVert_adj_g1 (F : InvolutionFrame G t) {p : Fin 7} {u : Fin 42} {σ e : ℤ}
    (hp : p ∈ ({orbitI u, orbitJ u} : Finset (Fin 7)))
    (hσ : σ = 1 ∨ σ = -1) (he : e = 1 ∨ e = -1)
    (hsgn : p2G1MinusSign p u = σ * e) :
    G.Adj (ecG1Vert F p e) (ecSignedVert F u σ) := by
  have hspec := zVert_spec F (orbitI_ne_orbitJ u) false (orbitSide u)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · have hs1 : p2G1MinusSign (orbitI u) u = 1 := by simp [p2G1MinusSign]
    rw [hs1] at hsgn
    rcases hσ with rfl | rfl <;> rcases he with rfl | rfl
    · simpa [ecG1Vert, ecSignedVert, orbitRep] using hspec.2.1
    · omega
    · omega
    · have h := t.map_rel_iff.mpr hspec.2.1
      rw [F.edge_swap (orbitI u) false] at h
      simpa [ecG1Vert, ecSignedVert, orbitRep] using h
  · have hs2 : p2G1MinusSign (orbitJ u) u = if orbitSide u then -1 else 1 := by
      simp [p2G1MinusSign, orbitI_ne_orbitJ u]
    rw [hs2] at hsgn
    cases hside : orbitSide u
    · rw [hside] at hsgn; simp at hsgn
      rcases hσ with rfl | rfl <;> rcases he with rfl | rfl
      · simpa [ecG1Vert, ecSignedVert, orbitRep, hside] using hspec.2.2
      · omega
      · omega
      · have h := t.map_rel_iff.mpr hspec.2.2
        rw [hside, F.edge_swap (orbitJ u) false] at h
        simpa [ecG1Vert, ecSignedVert, orbitRep, hside] using h
    · rw [hside] at hsgn; simp at hsgn
      rcases hσ with rfl | rfl <;> rcases he with rfl | rfl
      · omega
      · simpa [ecG1Vert, ecSignedVert, orbitRep, hside] using hspec.2.2
      · have h := t.map_rel_iff.mpr hspec.2.2
        rw [hside, F.edge_swap (orbitJ u) true] at h
        simpa [ecG1Vert, ecSignedVert, orbitRep, hside] using h
      · omega

private lemma ec_adj_signedVert_iff_sameSigned (F : InvolutionFrame G t) {u v : Fin 42}
    {σ₁ σ₂ : ℤ} (h1 : σ₁ = 1 ∨ σ₁ = -1) (h2 : σ₂ = 1 ∨ σ₂ = -1) :
    orbitSameSigned F u v σ₁ σ₂ = 1 ↔ G.Adj (ecSignedVert F u σ₁) (ecSignedVert F v σ₂) := by
  unfold orbitSameSigned ecSignedVert orbitSame orbitOpp
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · simp
  · simp
  · simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
    have ha : G.Adj (t (orbitRep F u)) (orbitRep F v) ↔ G.Adj (orbitRep F u) (t (orbitRep F v)) := by
      constructor
      · intro h; have h' := t.map_rel_iff.mpr h; rw [F.ht2] at h'; exact h'
      · intro h; have h' := t.map_rel_iff.mpr h; rw [F.ht2] at h'; exact h'
    rw [ha]; split_ifs with h <;> simp [h]
  · simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by decide]
    have ha : G.Adj (t (orbitRep F u)) (t (orbitRep F v)) ↔ G.Adj (orbitRep F u) (orbitRep F v) :=
      t.map_rel_iff
    rw [ha]; split_ifs with h <;> simp [h]

private lemma ec_short_chord_sameSigned_zero (F : InvolutionFrame G t) {r : ℕ} (hr : 4 ≤ r)
    {a : Fin r → Fin 7} {u : Fin r → Fin 42} {ε σ : Fin r → ℤ}
    (hcyc : IsEvenHolonomyG1Cycle F hr a u ε σ) (k : Fin r) :
    orbitSameSigned F (u k) (u (finNext (finNext k))) (σ k) (σ (finNext (finNext k))) = 0 := by
  obtain ⟨_, hsgn_val, hstep⟩ := hcyc
  let k1 := finNext k
  let k2 := finNext k1
  have hB01 : σ k * σ k1 * orbitDiff F (u k) (u k1) = 1 := (hstep k).2.2.2
  have hB12 : σ k1 * σ k2 * orbitDiff F (u k1) (u k2) = 1 := (hstep k1).2.2.2
  have hs01_1 : orbitSameSigned F (u k) (u k1) (σ k) (σ k1) = 1 := by
    have hdiff := ec_orbitSameSigned_sub_opp F (u k) (u k1) (hsgn_val k).2 (hsgn_val k1).2
    rw [hB01] at hdiff
    have hs_b : orbitSameSigned F (u k) (u k1) (σ k) (σ k1) = 0 ∨
        orbitSameSigned F (u k) (u k1) (σ k) (σ k1) = 1 := by
      unfold orbitSameSigned orbitSame orbitOpp; split_ifs <;> simp
    have ho_b : orbitOppSigned F (u k) (u k1) (σ k) (σ k1) = 0 ∨
        orbitOppSigned F (u k) (u k1) (σ k) (σ k1) = 1 := by
      unfold orbitOppSigned orbitSame orbitOpp; split_ifs <;> simp
    omega
  have hs12_1 : orbitSameSigned F (u k1) (u k2) (σ k1) (σ k2) = 1 := by
    have hdiff := ec_orbitSameSigned_sub_opp F (u k1) (u k2) (hsgn_val k1).2 (hsgn_val k2).2
    rw [hB12] at hdiff
    have hs_b : orbitSameSigned F (u k1) (u k2) (σ k1) (σ k2) = 0 ∨
        orbitSameSigned F (u k1) (u k2) (σ k1) (σ k2) = 1 := by
      unfold orbitSameSigned orbitSame orbitOpp; split_ifs <;> simp
    have ho_b : orbitOppSigned F (u k1) (u k2) (σ k1) (σ k2) = 0 ∨
        orbitOppSigned F (u k1) (u k2) (σ k1) (σ k2) = 1 := by
      unfold orbitOppSigned orbitSame orbitOpp; split_ifs <;> simp
    omega
  have hs_b : orbitSameSigned F (u k) (u k2) (σ k) (σ k2) = 0 ∨
      orbitSameSigned F (u k) (u k2) (σ k) (σ k2) = 1 := by
    unfold orbitSameSigned orbitSame orbitOpp; split_ifs <;> simp
  rcases hs_b with h0 | h1
  · exact h0
  · exfalso
    have hadj01 : G.Adj (ecSignedVert F (u k) (σ k)) (ecSignedVert F (u k1) (σ k1)) :=
      (ec_adj_signedVert_iff_sameSigned F (hsgn_val k).2 (hsgn_val k1).2).mp hs01_1
    have hadj12 : G.Adj (ecSignedVert F (u k1) (σ k1)) (ecSignedVert F (u k2) (σ k2)) :=
      (ec_adj_signedVert_iff_sameSigned F (hsgn_val k1).2 (hsgn_val k2).2).mp hs12_1
    have hadj02 : G.Adj (ecSignedVert F (u k) (σ k)) (ecSignedVert F (u k2) (σ k2)) :=
      (ec_adj_signedVert_iff_sameSigned F (hsgn_val k).2 (hsgn_val k2).2).mp h1
    have hg1_0 : G.Adj (ecG1Vert F (a k1) (ε k1)) (ecSignedVert F (u k) (σ k)) :=
      ecSignedVert_adj_g1 F ((hstep k).1 ▸ by simp [k1]) (hsgn_val k).2 (hsgn_val k1).1 (hstep k).2.2.1
    have hg1_1 : G.Adj (ecG1Vert F (a k1) (ε k1)) (ecSignedVert F (u k1) (σ k1)) :=
      ecSignedVert_adj_g1 F ((hstep k1).1 ▸ by simp) (hsgn_val k1).2 (hsgn_val k1).1 (hstep k1).2.1
    have heq := (triMate_eq_of_adj F.hG.srg hadj01 (G.adj_symm hg1_0) (G.adj_symm hg1_1)).trans
      (triMate_eq_of_adj F.hG.srg hadj01 hadj02 hadj12).symm
    have hv2_g2 : ecSignedVert F (u k2) (σ k2) ∈ gamma2 G F.v₀ := by
      unfold ecSignedVert
      split_ifs
      · exact orbitRep_mem_gamma2 F (u k2)
      · rw [gamma2_eq_biUnion_orbitSet]
        exact Finset.mem_biUnion.mpr ⟨u k2, Finset.mem_univ _, by simp [orbitSet]⟩
    have hg1_adj_v0 : G.Adj F.v₀ (ecG1Vert F (a k1) (ε k1)) := F.edge_adj (a k1) _
    rw [heq] at hg1_adj_v0
    simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset, true_and, not_or] at hv2_g2
    exact hv2_g2.2 hg1_adj_v0

/-- Canonical `S`-orbit constructor for `IsEvenHolonomyG1Cycle` (`ε ≡ 1, σ ≡ 1`). -/
lemma isEvenHolonomyG1Cycle_of_sameOrbits (F : InvolutionFrame G t) {r : ℕ} (hr : 4 ≤ r)
    {a : Fin r → Fin 7} (ha : Function.Injective a)
    (hB : ∀ k : Fin r,
      orbitDiff F (orbitIdxUnord (a k) (a (finNext k)) false)
        (orbitIdxUnord (a (finNext k)) (a (finNext (finNext k))) false) = 1) :
    IsEvenHolonomyG1Cycle F hr a
      (fun k => orbitIdxUnord (a k) (a (finNext k)) false)
      (fun _ => 1) (fun _ => 1) := by
  have hpair_fn : ∀ i j : Fin 7, i ≠ j →
      ({orbitI (orbitIdxUnord i j false), orbitJ (orbitIdxUnord i j false)} : Finset (Fin 7)) =
        {i, j} := by decide
  have hsgn_fn : ∀ i j : Fin 7, i ≠ j →
      p2G1MinusSign i (orbitIdxUnord i j false) = 1 ∧
      p2G1MinusSign j (orbitIdxUnord i j false) = 1 := by decide
  refine ⟨ha, fun _ => ⟨Or.inl rfl, Or.inl rfl⟩, fun k => ?_⟩
  have hne : a k ≠ a (finNext k) := fun h => finNext_ne_self (by omega) k (ha h).symm
  refine ⟨hpair_fn _ _ hne, ?_, ?_, ?_⟩
  · simpa using (hsgn_fn _ _ hne).1
  · simpa using (hsgn_fn _ _ hne).2
  · simpa using hB k

/-! ### Section 2: Headline Public Theorems -/

/-- **Theorem 1 (`p2_vminus_even_cycle_chord_bound` — Universal `V_-` Even-Holonomy `r`-Cycle Theorem):**
On **ANY** `InvolutionFrame G t`, for any `r ∈ {4, 5, 6, 7}` (`4 ≤ r`) and any even-holonomy
`G₁`-matching `r`-cycle `IsEvenHolonomyG1Cycle F hr a u ε σ`, let
`y := evenCycleVec50 a u ε σ` (`y 0 = 0`). Then:
1. **Exact `3 G₀ - A_-` quadratic identity:**
   `F.vMinusMMinusExactQuad y = -8 * ∑ i : Fin r, ∑ j : Fin r, if IsCycleChord i j then σ i * σ j * orbitDiff F (u i) (u j) else 0`,
   hence `∑_{ordered chord (i, j)} B_σ(i, j) ≤ 0` and `∑_{i < j, chord} B_σ(i, j) ≤ 0`;
2. **Short-chord `λ = 1` ban:** every short chord `{k, k + 2}` has
   `orbitSameSigned F (u k) (u (finNext (finNext k))) (σ k) (σ (finNext (finNext k))) = 0`;
3. **Strict `r ∈ {4, 5, 6}` parity elimination (`r ≤ 6`):**
   `∑_{ordered chord (i, j)} B_σ(i, j) ≤ -2` and `∑_{i < j, chord} B_σ(i, j) ≤ -1` strictly
   (no `0`-chord-sum solution exists!);
4. **General kernel equation (covering `r = 7`):** if `∑_{ordered chord} B_σ = 0`, then for every
   outside orbit `w : Fin 42` (`∀ k, u k ≠ w`),
   `2 * ∑ k : Fin r, σ k * orbitDiff F w (u k) = -(∑ k : Fin r, p2G1MinusSign (a k) w * ε k)`. -/
theorem p2_vminus_even_cycle_chord_bound (F : InvolutionFrame G t) {r : ℕ} (hr : 4 ≤ r)
    {a : Fin r → Fin 7} {u : Fin r → Fin 42} {ε σ : Fin r → ℤ}
    (hcyc : IsEvenHolonomyG1Cycle F hr a u ε σ) :
    let y := evenCycleVec50 a u ε σ
    let Sord : ℤ := ∑ i : Fin r, ∑ j : Fin r,
      if IsCycleChord i j then σ i * σ j * orbitDiff F (u i) (u j) else 0
    let Sunord : ℤ := ∑ i : Fin r, ∑ j : Fin r,
      if i < j ∧ IsCycleChord i j then σ i * σ j * orbitDiff F (u i) (u j) else 0
    Sord = 2 * Sunord ∧
    F.vMinusMMinusExactQuad y = -8 * Sord ∧
    Sord ≤ 0 ∧
    Sunord ≤ 0 ∧
    (∀ k : Fin r,
      orbitSameSigned F (u k) (u (finNext (finNext k))) (σ k) (σ (finNext (finNext k))) = 0) ∧
    (r ≤ 6 → Sord ≤ -2 ∧ Sunord ≤ -1) ∧
    (Sord = 0 → ∀ w : Fin 42, (∀ k : Fin r, u k ≠ w) →
      2 * (∑ k : Fin r, σ k * orbitDiff F w (u k)) =
        -(∑ k : Fin r, p2G1MinusSign (a k) w * ε k)) := by
  obtain ⟨ha_inj, hsgn_val, hstep⟩ := hcyc
  have hu_inj : Function.Injective u := ec_u_injective hr ha_inj (fun k => (hstep k).1)
  let y := evenCycleVec50 a u ε σ
  let Bσ : Fin r → Fin r → ℤ := fun i j => σ i * σ j * orbitDiff F (u i) (u j)
  have hBσ_symm : ∀ i j : Fin r, Bσ i j = Bσ j i := fun i j => by
    dsimp only [Bσ]; rw [ec_orbitDiff_symm]; ring
  have hchord_symm : ∀ i j : Fin r, IsCycleChord i j ↔ IsCycleChord j i := fun i j => by
    unfold IsCycleChord; tauto
  have hSord_eq : (∑ i : Fin r, ∑ j : Fin r, if IsCycleChord i j then Bσ i j else 0) =
      2 * (∑ i : Fin r, ∑ j : Fin r, if i < j ∧ IsCycleChord i j then Bσ i j else 0) := by
    have hsplit : ∀ i j : Fin r,
        (if IsCycleChord i j then Bσ i j else 0) =
          (if i < j ∧ IsCycleChord i j then Bσ i j else 0) +
          (if j < i ∧ IsCycleChord j i then Bσ j i else 0) := fun i j => by
      by_cases hc : IsCycleChord i j
      · have hne : i ≠ j := hc.1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hc, hlt, not_lt_of_gt hlt]
        · have hc' : IsCycleChord j i := (hchord_symm i j).mp hc
          simp [hc, hc', hgt, not_lt_of_gt hgt, hBσ_symm i j]
      · have hc' : ¬ IsCycleChord j i := fun h => hc ((hchord_symm i j).mpr h)
        simp [hc, hc']
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin r, ∑ j : Fin r, if j < i ∧ IsCycleChord j i then Bσ j i else 0) =
        ∑ i : Fin r, ∑ j : Fin r, if i < j ∧ IsCycleChord i j then Bσ i j else 0 :=
      Finset.sum_comm
    rw [hswap]; ring
  -- Evaluate `y` at `a k` and `u k`
  have hy0 : y 0 = 0 := ec_evenCycleVec50_0 a u ε σ
  have hy_a : ∀ k : Fin r, y ⟨(a k).val + 1, by omega⟩ = ε k := fun k => by
    dsimp only [y]; rw [ec_evenCycleVec50_edge, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; exact ite_eq_right (fun h => hjk (ha_inj h))
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  have hy_u : ∀ k : Fin r, y ⟨(u k).val + 8, by omega⟩ = 2 * σ k := fun k => by
    dsimp only [y]; rw [ec_evenCycleVec50_orb, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; exact ite_eq_right (fun h => hjk (hu_inj h))
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  -- Generic sum collapse over `p : Fin 7` and `w : Fin 42` for `y`
  have hsum_edge : ∀ f : Fin 7 → ℤ,
      ∑ p : Fin 7, f p * y ⟨p.val + 1, by omega⟩ = ∑ k : Fin r, f (a k) * ε k := fun f => by
    simp_rw [y, ec_evenCycleVec50_edge, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (a k)]
    · simp
    · intro p _ hpa; simp [Ne.symm hpa]
    · intro ha; exact (ha (Finset.mem_univ _)).elim
  have hsum_orb : ∀ f : Fin 42 → ℤ,
      ∑ w : Fin 42, f w * y ⟨w.val + 8, by omega⟩ = ∑ k : Fin r, f (u k) * (2 * σ k) := fun f => by
    simp_rw [y, ec_evenCycleVec50_orb, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (u k)]
    · simp
    · intro w _ hwu; simp [Ne.symm hwu]
    · intro hu; exact (hu (Finset.mem_univ _)).elim
  -- Compute `p2VMinusGramQuad y = 10 r`
  have hgram : p2VMinusGramQuad y = 10 * (r : ℤ) := by
    rw [p2VMinusGramQuad, ec_sum_fin50]
    have h0 : p2VMinusWeight 0 * (y 0 * y 0) = 0 := by simp [p2VMinusWeight]
    have h1 : ∑ p : Fin 7, p2VMinusWeight ⟨p.val + 1, by omega⟩ *
        (y ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩) = 2 * (r : ℤ) := by
      have hrew : ∀ p : Fin 7, p2VMinusWeight ⟨p.val + 1, by omega⟩ *
          (y ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩) =
          (2 * y ⟨p.val + 1, by omega⟩) * y ⟨p.val + 1, by omega⟩ := fun p => by
        have hne : p.val + 1 ≠ 0 := by omega
        simp only [p2VMinusWeight, hne, ↓reduceIte]; ring
      simp_rw [hrew, hsum_edge (fun p => 2 * y ⟨p.val + 1, by omega⟩)]
      have hpt : ∀ k : Fin r, 2 * y ⟨(a k).val + 1, by omega⟩ * ε k = 2 := fun k => by
        rw [hy_a k]; have := ec_sign_sq (hsgn_val k).1; linarith
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h2 : ∑ w : Fin 42, p2VMinusWeight ⟨w.val + 8, by omega⟩ *
        (y ⟨w.val + 8, by omega⟩ * y ⟨w.val + 8, by omega⟩) = 8 * (r : ℤ) := by
      have hrew : ∀ w : Fin 42, p2VMinusWeight ⟨w.val + 8, by omega⟩ *
          (y ⟨w.val + 8, by omega⟩ * y ⟨w.val + 8, by omega⟩) =
          (2 * y ⟨w.val + 8, by omega⟩) * y ⟨w.val + 8, by omega⟩ := fun w => by
        have hne : w.val + 8 ≠ 0 := by omega
        simp only [p2VMinusWeight, hne, ↓reduceIte]; ring
      simp_rw [hrew, hsum_orb (fun w => 2 * y ⟨w.val + 8, by omega⟩)]
      have hpt : ∀ k : Fin r, 2 * y ⟨(u k).val + 8, by omega⟩ * (2 * σ k) = 8 := fun k => by
        rw [hy_u k]; have := ec_sign_sq (hsgn_val k).2; linarith
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [h0, zero_add, h1, h2]; ring
  -- Compute `(A_- y)_{a k + 1} = 6 * ε k`
  have ha_edge : ∀ k : Fin r, F.vMinusAdjMul y ⟨(a k).val + 1, by omega⟩ = 6 * ε k := by
    intro k
    rw [ec_vMinusAdjMul_edge, hy_a k, hsum_orb (fun w => p2G1MinusSign (a k) w)]
    have hne_kp : k ≠ finPrev k := fun h =>
      finNext_ne_self (by omega) (finPrev k) (by rw [finNext_finPrev, ← h])
    have hsum_2 : ∑ j : Fin r, p2G1MinusSign (a k) (u j) * (2 * σ j) =
        p2G1MinusSign (a k) (u k) * (2 * σ k) +
        p2G1MinusSign (a k) (u (finPrev k)) * (2 * σ (finPrev k)) := by
      rw [← Finset.sum_pair (f := fun j => p2G1MinusSign (a k) (u j) * (2 * σ j)) hne_kp]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hnot : a k ∉ ({orbitI (u j), orbitJ (u j)} : Finset (Fin 7)) := by
        rw [(hstep j).1]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => hj.1 (ha_inj h).symm, fun h => hj.2 ?_⟩
        exact (finNext_eq_iff j k).mp (ha_inj h).symm
      rw [ec_p2G1MinusSign_eq_zero_of_not_mem _ _ hnot, zero_mul]
    rw [hsum_2, (hstep k).2.1]
    have hprev_sgn : p2G1MinusSign (a k) (u (finPrev k)) = σ (finPrev k) * ε k := by
      have h := (hstep (finPrev k)).2.2.1
      rwa [finNext_finPrev] at h
    rw [hprev_sgn]
    rcases (hsgn_val k).2 with h1 | h1 <;>
      rcases (hsgn_val (finPrev k)).2 with h2 | h2 <;> simp only [h1, h2] <;> ring
  -- Compute `(A_- y)_{w + 8}` for any `w : Fin 42`, and specialize to `w = u k`
  have ha_orb_gen : ∀ w : Fin 42, F.vMinusAdjMul y ⟨w.val + 8, by omega⟩ =
      2 * ((∑ k : Fin r, p2G1MinusSign (a k) w * ε k) +
        2 * ∑ j : Fin r, σ j * orbitDiff F w (u j)) := by
    intro w
    rw [ec_vMinusAdjMul_orb, hsum_edge (fun p => p2G1MinusSign p w),
      hsum_orb (fun v => orbitDiff F w v), Finset.mul_sum]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have ha_orb : ∀ k : Fin r, F.vMinusAdjMul y ⟨(u k).val + 8, by omega⟩ =
      12 * σ k + 4 * σ k * ∑ j : Fin r, if IsCycleChord k j then Bσ k j else 0 := by
    intro k
    rw [ha_orb_gen (u k)]
    have hne_kn : k ≠ finNext k := (finNext_ne_self (by omega) k).symm
    have hg1_sum : ∑ j : Fin r, p2G1MinusSign (a j) (u k) * ε j = 2 * σ k := by
      have hsub : ∑ j : Fin r, p2G1MinusSign (a j) (u k) * ε j =
          ∑ j ∈ ({k, finNext k} : Finset (Fin r)), p2G1MinusSign (a j) (u k) * ε j := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hnot : a j ∉ ({orbitI (u k), orbitJ (u k)} : Finset (Fin 7)) := by
          rw [(hstep k).1]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hj.1 (ha_inj h), fun h => hj.2 (ha_inj h)⟩
        rw [ec_p2G1MinusSign_eq_zero_of_not_mem _ _ hnot, zero_mul]
      rw [hsub, Finset.sum_pair hne_kn, (hstep k).2.1, (hstep k).2.2.1]
      rcases (hsgn_val k).1 with h1 | h1 <;>
        rcases (hsgn_val (finNext k)).1 with h2 | h2 <;> simp only [h1, h2] <;> ring
    have hne_kp : k ≠ finPrev k := fun h =>
      finNext_ne_self (by omega) (finPrev k) (by rw [finNext_finPrev, ← h])
    have hne_np : finNext k ≠ finPrev k := finNext_ne_finPrev (by omega) k
    have horb_sum : ∑ j : Fin r, σ j * orbitDiff F (u k) (u j) =
        2 * σ k + σ k * ∑ j : Fin r, if IsCycleChord k j then Bσ k j else 0 := by
      have hsqk := ec_sign_sq (hsgn_val k).2
      have hsplit : ∀ j : Fin r, σ j * orbitDiff F (u k) (u j) =
          (if j ∈ ({k, finNext k, finPrev k} : Finset (Fin r)) then σ j * orbitDiff F (u k) (u j) else 0) +
          (if IsCycleChord k j then σ k * Bσ k j else 0) := fun j => by
        have hmem_iff : j ∈ ({k, finNext k, finPrev k} : Finset (Fin r)) ↔ ¬ IsCycleChord k j := by
          simp only [Finset.mem_insert, Finset.mem_singleton, IsCycleChord, not_and_or, not_not]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (finNext_finPrev k))
          · rintro (h | h | h)
            · exact Or.inl h.symm
            · exact Or.inr (Or.inl h.symm)
            · exact Or.inr (Or.inr ((finNext_eq_iff j k).mp h))
        by_cases hc : IsCycleChord k j
        · have hnot : j ∉ ({k, finNext k, finPrev k} : Finset (Fin r)) := fun h => hmem_iff.mp h hc
          rw [ite_eq_right hnot, ite_eq_left hc, zero_add]
          dsimp only [Bσ]
          calc σ j * orbitDiff F (u k) (u j) = (σ k * σ k) * (σ j * orbitDiff F (u k) (u j)) := by
                rw [hsqk, one_mul]
            _ = σ k * (σ k * σ j * orbitDiff F (u k) (u j)) := by ring
        · have hmem : j ∈ ({k, finNext k, finPrev k} : Finset (Fin r)) := hmem_iff.mpr hc
          rw [ite_eq_left hmem, ite_eq_right hc, add_zero]
      rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib]
      have hfilt : (∑ j : Fin r, if j ∈ ({k, finNext k, finPrev k} : Finset (Fin r)) then
            σ j * orbitDiff F (u k) (u j) else 0) =
          ∑ j ∈ ({k, finNext k, finPrev k} : Finset (Fin r)), σ j * orbitDiff F (u k) (u j) := by
        rw [← Finset.sum_filter]; congr 1; ext j; simp
      have hnot_in : k ∉ ({finNext k, finPrev k} : Finset (Fin r)) := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h1
        · exact hne_kn h1
        · exact hne_kp (Finset.mem_singleton.mp h1)
      rw [hfilt, Finset.sum_insert hnot_in, Finset.sum_pair hne_np,
        ec_orbitDiff_self, mul_zero, zero_add]
      have hterm_n : σ (finNext k) * orbitDiff F (u k) (u (finNext k)) = σ k := by
        have h := (hstep k).2.2.2
        rcases (hsgn_val k).2 with h1 | h1 <;> rw [h1] at h ⊢ <;> linarith
      have hterm_p : σ (finPrev k) * orbitDiff F (u k) (u (finPrev k)) = σ k := by
        have h := (hstep (finPrev k)).2.2.2
        rw [finNext_finPrev] at h
        rw [ec_orbitDiff_symm]
        rcases (hsgn_val k).2 with h1 | h1 <;> rw [h1] at h ⊢ <;> linarith
      rw [hterm_n, hterm_p]
      have hfac : ∑ j : Fin r, (if IsCycleChord k j then σ k * Bσ k j else 0) =
          σ k * ∑ j : Fin r, (if IsCycleChord k j then Bσ k j else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hfac]; ring
    rw [hg1_sum, horb_sum]; ring
  -- Compute `yᵀ A_- y = 30 r + 8 Sord` and `F.vMinusMMinusExactQuad y = -8 Sord`
  have hquad : F.vMinusAdjQuad y = 30 * (r : ℤ) +
      8 * ∑ i : Fin r, ∑ j : Fin r, if IsCycleChord i j then Bσ i j else 0 := by
    rw [InvolutionFrame.vMinusAdjQuad, ec_sum_fin50, hy0, zero_mul, zero_add]
    have h1 : ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ * F.vMinusAdjMul y ⟨p.val + 1, by omega⟩ =
        6 * (r : ℤ) := by
      have hcomm : ∀ p : Fin 7, y ⟨p.val + 1, by omega⟩ * F.vMinusAdjMul y ⟨p.val + 1, by omega⟩ =
          F.vMinusAdjMul y ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ := fun p => mul_comm _ _
      simp_rw [hcomm, hsum_edge (fun p => F.vMinusAdjMul y ⟨p.val + 1, by omega⟩)]
      have hpt : ∀ k : Fin r, F.vMinusAdjMul y ⟨(a k).val + 1, by omega⟩ * ε k = 6 := fun k => by
        rw [ha_edge k]; have := ec_sign_sq (hsgn_val k).1; nlinarith
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h2 : ∑ w : Fin 42, y ⟨w.val + 8, by omega⟩ * F.vMinusAdjMul y ⟨w.val + 8, by omega⟩ =
        24 * (r : ℤ) + 8 * ∑ i : Fin r, ∑ j : Fin r, if IsCycleChord i j then Bσ i j else 0 := by
      have hcomm : ∀ w : Fin 42, y ⟨w.val + 8, by omega⟩ * F.vMinusAdjMul y ⟨w.val + 8, by omega⟩ =
          F.vMinusAdjMul y ⟨w.val + 8, by omega⟩ * y ⟨w.val + 8, by omega⟩ := fun w => mul_comm _ _
      simp_rw [hcomm, hsum_orb (fun w => F.vMinusAdjMul y ⟨w.val + 8, by omega⟩)]
      have hpt : ∀ k : Fin r, F.vMinusAdjMul y ⟨(u k).val + 8, by omega⟩ * (2 * σ k) =
          24 + 8 * ∑ j : Fin r, if IsCycleChord k j then Bσ k j else 0 := fun k => by
        rw [ha_orb k]
        rcases (hsgn_val k).2 with h1 | h1 <;> simp only [h1] <;> ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]; ring
    rw [h1, h2]; ring
  have hM_eq : F.vMinusMMinusExactQuad y =
      -8 * ∑ i : Fin r, ∑ j : Fin r, if IsCycleChord i j then Bσ i j else 0 := by
    rw [InvolutionFrame.vMinusMMinusExactQuad, hgram, hquad]; ring
  have hpsd := (p2_vminus_psd_and_kernel_lift F y).1
  have hSord_le : (∑ i : Fin r, ∑ j : Fin r, if IsCycleChord i j then Bσ i j else 0) ≤ 0 := by
    linarith
  have hker_eq : (∑ i : Fin r, ∑ j : Fin r, if IsCycleChord i j then Bσ i j else 0) = 0 →
      ∀ w : Fin 42, (∀ k : Fin r, u k ≠ w) →
        2 * (∑ k : Fin r, σ k * orbitDiff F w (u k)) =
          -(∑ k : Fin r, p2G1MinusSign (a k) w * ε k) := by
    intro h0 w hw
    have hM0 : F.vMinusMMinusExactQuad y = 0 := by rw [hM_eq, h0]; norm_num
    have hrow := (p2_vminus_psd_and_kernel_lift F y).2.2.2.2.1.mp hM0 ⟨w.val + 8, by omega⟩
    rw [InvolutionFrame.vMinusMMinusRow, ha_orb_gen w] at hrow
    have hyw : y ⟨w.val + 8, by omega⟩ = 0 := by
      dsimp only [y]; rw [ec_evenCycleVec50_orb]
      exact Finset.sum_eq_zero fun k _ => by simp [hw k]
    rw [hyw, mul_zero, zero_sub] at hrow
    linarith
  refine ⟨hSord_eq, hM_eq, hSord_le, by linarith,
    fun k => ec_short_chord_sameSigned_zero F hr ⟨ha_inj, hsgn_val, hstep⟩ k, ?_, hker_eq⟩
  -- Parity elimination for `r ≤ 6`
  intro hr6
  have hSord_ne0 : (∑ i : Fin r, ∑ j : Fin r, if IsCycleChord i j then Bσ i j else 0) ≠ 0 := by
    intro h0
    -- Pick `b : Fin 7` not in `Finset.univ.image a` (card `r ≤ 6 < 7`)
    have himg_lt : (Finset.univ.image a).card < (Finset.univ : Finset (Fin 7)).card := by
      rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]; omega
    obtain ⟨b, _, hb_not⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
    have hb_ne : ∀ k : Fin r, a k ≠ b := fun k h => hb_not (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h⟩)
    let k0 : Fin r := ⟨0, by omega⟩
    let w := orbitIdxUnord (a k0) b false
    have hpair_w : ({orbitI w, orbitJ w} : Finset (Fin 7)) = {a k0, b} :=
      (by decide : ∀ i j : Fin 7, i ≠ j →
        ({orbitI (orbitIdxUnord i j false), orbitJ (orbitIdxUnord i j false)} : Finset (Fin 7)) = {i, j})
        (a k0) b (hb_ne k0)
    have hw_notU : ∀ k : Fin r, u k ≠ w := fun k heq => by
      have hb_in : b ∈ ({a k, a (finNext k)} : Finset (Fin 7)) := by
        rw [← (hstep k).1, heq, hpair_w]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
      rcases hb_in with h | h
      · exact hb_ne k h.symm
      · exact hb_ne (finNext k) h.symm
    have hker := hker_eq h0 w hw_notU
    have hsgn_sum : ∑ k : Fin r, p2G1MinusSign (a k) w * ε k = ε k0 := by
      rw [Finset.sum_eq_single k0]
      · have hs1 : p2G1MinusSign (a k0) w = 1 :=
          (by decide : ∀ i j : Fin 7, i ≠ j → p2G1MinusSign i (orbitIdxUnord i j false) = 1)
            (a k0) b (hb_ne k0)
        rw [hs1, one_mul]
      · intro k _ hk0
        have hnot : a k ∉ ({orbitI w, orbitJ w} : Finset (Fin 7)) := by
          rw [hpair_w]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hk0 (ha_inj h), hb_ne k⟩
        rw [ec_p2G1MinusSign_eq_zero_of_not_mem _ _ hnot, zero_mul]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    rw [hsgn_sum] at hker
    rcases (hsgn_val k0).1 with h1 | h1 <;> rw [h1] at hker <;> omega
  dsimp only [Bσ] at hSord_eq hSord_le hSord_ne0
  exact ⟨by omega, by omega⟩

/-- **Theorem 2 (`p2_vminus_r4_ochord_and_both_chords_vplus_kernel` — `r = 4` `o`-Chord Forcing &
Both-Chords `V_+` Kernel):**
On **ANY** `InvolutionFrame G t`, for any even-holonomy `G₁`-matching `4`-cycle
`IsEvenHolonomyG1Cycle F (by decide : 4 ≤ 4) a u ε σ`:
1. Both chords `{0, 2}` and `{1, 3}` have `s_σ = 0` (`λ = 1`), and at least one has **`o_σ = 1`**:
   `orbitOppSigned F (u 0) (u 2) (σ 0) (σ 2) = 1 ∨ orbitOppSigned F (u 1) (u 3) (σ 1) (σ 3) = 1`;
2. In particular, in the canonical `S`-orbit gauge (`ε ≡ 1, σ ≡ 1`):
   **`orbitOpp F (u 0) (u 2) = 1 ∨ orbitOpp F (u 1) (u 3) = 1`**;
3. If **both** chords have `o_σ = 1`, then `z := r4BothChordsVec50 a u` (`2 e_{v₀} + 1_{a₀..a₃} + 1_U`)
   satisfies `p2LinearSum z = 18`, `F.vPlusMMinusQuad z = 0`, `∀ x : Fin 50, F.vPlusMMinusRow z x = 0`,
   and for **every** outside orbit `w : Fin 42` (`∀ k : Fin 4, u k ≠ w`):
   - `({orbitI w, orbitJ w} ∩ Finset.univ.image a).card ≤ 2`,
   - **`∑ k : Fin 4, orbitQNat F w (u k) = 2 - ({orbitI w, orbitJ w} ∩ Finset.univ.image a).card`**,
   - and whenever `orbitI w ∈ Finset.univ.image a ∧ orbitJ w ∈ Finset.univ.image a` (all `8`
     other orbits inside `{a₀..a₃}`), **`∀ k : Fin 4, orbitQNat F w (u k) = 0 ∧
     orbitSame F w (u k) = 0 ∧ orbitOpp F w (u k) = 0`** (`64` zero literals!). -/
theorem p2_vminus_r4_ochord_and_both_chords_vplus_kernel (F : InvolutionFrame G t)
    {a : Fin 4 → Fin 7} {u : Fin 4 → Fin 42} {ε σ : Fin 4 → ℤ}
    (hcyc : IsEvenHolonomyG1Cycle F (by decide : 4 ≤ 4) a u ε σ) :
    (orbitSameSigned F (u 0) (u 2) (σ 0) (σ 2) = 0 ∧
     orbitSameSigned F (u 1) (u 3) (σ 1) (σ 3) = 0 ∧
     (orbitOppSigned F (u 0) (u 2) (σ 0) (σ 2) = 1 ∨
      orbitOppSigned F (u 1) (u 3) (σ 1) (σ 3) = 1)) ∧
    ((∀ k : Fin 4, σ k = 1) →
      orbitOpp F (u 0) (u 2) = 1 ∨ orbitOpp F (u 1) (u 3) = 1) ∧
    (orbitOppSigned F (u 0) (u 2) (σ 0) (σ 2) = 1 →
     orbitOppSigned F (u 1) (u 3) (σ 1) (σ 3) = 1 →
      let z := r4BothChordsVec50 a u
      let A4 : Finset (Fin 7) := Finset.univ.image a
      p2LinearSum z = 18 ∧
      F.vPlusMMinusQuad z = 0 ∧
      (∀ x : Fin 50, F.vPlusMMinusRow z x = 0) ∧
      (∀ w : Fin 42, (∀ k : Fin 4, u k ≠ w) →
        (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ A4).card ≤ 2 ∧
        (∑ k : Fin 4, orbitQNat F w (u k)) =
          2 - (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ A4).card ∧
        (orbitI w ∈ A4 → orbitJ w ∈ A4 →
          ∀ k : Fin 4, orbitQNat F w (u k) = 0 ∧
            orbitSame F w (u k) = 0 ∧ orbitOpp F w (u k) = 0))) := by
  have hmain := p2_vminus_even_cycle_chord_bound F (by decide : 4 ≤ 4) hcyc
  obtain ⟨ha_inj, hsgn_val, hstep⟩ := hcyc
  have hu_inj : Function.Injective u := ec_u_injective (by decide : 4 ≤ 4) ha_inj (fun k => (hstep k).1)
  have hs02 : orbitSameSigned F (u 0) (u 2) (σ 0) (σ 2) = 0 := by
    simpa [finNext] using hmain.2.2.2.2.1 0
  have hs13 : orbitSameSigned F (u 1) (u 3) (σ 1) (σ 3) = 0 := by
    simpa [finNext] using hmain.2.2.2.2.1 1
  have hSunord_le : (∑ i : Fin 4, ∑ j : Fin 4,
      if i < j ∧ IsCycleChord i j then σ i * σ j * orbitDiff F (u i) (u j) else 0) ≤ -1 :=
    (hmain.2.2.2.2.2.1 (by decide)).2
  have hSunord_eval : (∑ i : Fin 4, ∑ j : Fin 4,
      if i < j ∧ IsCycleChord i j then σ i * σ j * orbitDiff F (u i) (u j) else 0) =
      σ 0 * σ 2 * orbitDiff F (u 0) (u 2) + σ 1 * σ 3 * orbitDiff F (u 1) (u 3) := by
    simp [Fin.sum_univ_four, IsCycleChord, finNext]
  rw [hSunord_eval] at hSunord_le
  have hB02 : σ 0 * σ 2 * orbitDiff F (u 0) (u 2) = -orbitOppSigned F (u 0) (u 2) (σ 0) (σ 2) := by
    have h := ec_orbitSameSigned_sub_opp F (u 0) (u 2) (hsgn_val 0).2 (hsgn_val 2).2
    rw [hs02] at h; linarith
  have hB13 : σ 1 * σ 3 * orbitDiff F (u 1) (u 3) = -orbitOppSigned F (u 1) (u 3) (σ 1) (σ 3) := by
    have h := ec_orbitSameSigned_sub_opp F (u 1) (u 3) (hsgn_val 1).2 (hsgn_val 3).2
    rw [hs13] at h; linarith
  have ho02_b : orbitOppSigned F (u 0) (u 2) (σ 0) (σ 2) = 0 ∨
      orbitOppSigned F (u 0) (u 2) (σ 0) (σ 2) = 1 := by
    unfold orbitOppSigned orbitSame orbitOpp; split_ifs <;> simp
  have ho13_b : orbitOppSigned F (u 1) (u 3) (σ 1) (σ 3) = 0 ∨
      orbitOppSigned F (u 1) (u 3) (σ 1) (σ 3) = 1 := by
    unfold orbitOppSigned orbitSame orbitOpp; split_ifs <;> simp
  have hor : orbitOppSigned F (u 0) (u 2) (σ 0) (σ 2) = 1 ∨
      orbitOppSigned F (u 1) (u 3) (σ 1) (σ 3) = 1 := by
    rcases ho02_b with h1 | h1 <;> rcases ho13_b with h2 | h2
    · omega
    · exact Or.inr h2
    · exact Or.inl h1
    · exact Or.inl h1
  refine ⟨⟨hs02, hs13, hor⟩, ?_, ?_⟩
  · intro hσ1
    simpa [orbitOppSigned, hσ1 0, hσ1 1, hσ1 2, hσ1 3] using hor
  · -- Both chords `o_σ = 1` ⇒ `z = 2 e_{v₀} + 1_{a₀..a₃} + 1_U ∈ ker(M_-|_{V_+})`
    intro ho02 ho13
    let z := r4BothChordsVec50 a u
    let A4 : Finset (Fin 7) := Finset.univ.image a
    -- Step A: All `6` unordered pairs in `U` have `orbitQ F (u i) (u j) = 1`
    have hQ_adj : ∀ k : Fin 4, orbitQ F (u k) (u (finNext k)) = 1 := by
      intro k
      have hB := (hstep k).2.2.2
      have hsub := ec_orbitSameSigned_sub_opp F (u k) (u (finNext k))
        (hsgn_val k).2 (hsgn_val (finNext k)).2
      have hadd := ec_orbitSameSigned_add_opp F (u k) (u (finNext k)) (σ k) (σ (finNext k))
      have hs_b : orbitSameSigned F (u k) (u (finNext k)) (σ k) (σ (finNext k)) = 0 ∨
          orbitSameSigned F (u k) (u (finNext k)) (σ k) (σ (finNext k)) = 1 := by
        unfold orbitSameSigned orbitSame orbitOpp; split_ifs <;> simp
      have ho_b : orbitOppSigned F (u k) (u (finNext k)) (σ k) (σ (finNext k)) = 0 ∨
          orbitOppSigned F (u k) (u (finNext k)) (σ k) (σ (finNext k)) = 1 := by
        unfold orbitOppSigned orbitSame orbitOpp; split_ifs <;> simp
      omega
    have hQ02 : orbitQ F (u 0) (u 2) = 1 := by
      rw [← ec_orbitSameSigned_add_opp F (u 0) (u 2) (σ 0) (σ 2), hs02, ho02]; norm_num
    have hQ13 : orbitQ F (u 1) (u 3) = 1 := by
      rw [← ec_orbitSameSigned_add_opp F (u 1) (u 3) (σ 1) (σ 3), hs13, ho13]; norm_num
    have hQ_ne : ∀ i j : Fin 4, i ≠ j → orbitQ F (u i) (u j) = 1 := by
      intro i j hij
      have h01 : orbitQ F (u 0) (u 1) = 1 := by simpa [finNext] using hQ_adj 0
      have h12 : orbitQ F (u 1) (u 2) = 1 := by simpa [finNext] using hQ_adj 1
      have h23 : orbitQ F (u 2) (u 3) = 1 := by simpa [finNext] using hQ_adj 2
      have h30 : orbitQ F (u 3) (u 0) = 1 := by simpa [finNext] using hQ_adj 3
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
      · exact h01
      · exact hQ02
      · rw [orbitQ_symm]; exact h30
      · rw [orbitQ_symm]; exact h01
      · exact h12
      · exact hQ13
      · rw [orbitQ_symm]; exact hQ02
      · rw [orbitQ_symm]; exact h12
      · exact h23
      · exact h30
      · rw [orbitQ_symm]; exact hQ13
      · rw [orbitQ_symm]; exact h23
    -- Step B: Helper sum collapses for `z`
    have hz0 : z 0 = 2 := ec_r4Vec50_0 a u
    have hz_a : ∀ k : Fin 4, z ⟨(a k).val + 1, by omega⟩ = 1 := fun k => by
      dsimp only [z]; rw [ec_r4Vec50_edge, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; exact ite_eq_right (fun h => hjk (ha_inj h))
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    have hz_u : ∀ k : Fin 4, z ⟨(u k).val + 8, by omega⟩ = 1 := fun k => by
      dsimp only [z]; rw [ec_r4Vec50_orb, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; exact ite_eq_right (fun h => hjk (hu_inj h))
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    have hsum_edge : ∀ f : Fin 7 → ℤ,
        ∑ p : Fin 7, f p * z ⟨p.val + 1, by omega⟩ = ∑ k : Fin 4, f (a k) := fun f => by
      simp_rw [z, ec_r4Vec50_edge, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (a k)]
      · simp
      · intro p _ hpa; simp [Ne.symm hpa]
      · intro ha; exact (ha (Finset.mem_univ _)).elim
    have hsum_orb : ∀ f : Fin 42 → ℤ,
        ∑ w : Fin 42, f w * z ⟨w.val + 8, by omega⟩ = ∑ k : Fin 4, f (u k) := fun f => by
      simp_rw [z, ec_r4Vec50_orb, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (u k)]
      · simp
      · intro w _ hwu; simp [Ne.symm hwu]
      · intro hu; exact (hu (Finset.mem_univ _)).elim
    have hz_edge_mem : ∀ p : Fin 7, z ⟨p.val + 1, by omega⟩ = if p ∈ A4 then 1 else 0 := fun p => by
      by_cases hp : p ∈ A4
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
        rw [ite_eq_left hp, hz_a k]
      · rw [ite_eq_right hp]
        dsimp only [z]; rw [ec_r4Vec50_edge]
        exact Finset.sum_eq_zero fun k _ =>
          ite_eq_right (fun h => hp (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h⟩))
    -- Step C: `p2LinearSum z = 18`, `p2GramQuad z = 20`, `F.vPlusAdjQuad z = 96`
    have hlin : p2LinearSum z = 18 := by
      rw [p2LinearSum, ec_sum_fin50, hz0]
      have h0 : p2Weight 0 * 2 = 2 := by simp [p2Weight]
      have h1 : ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ * z ⟨p.val + 1, by omega⟩ = 8 := by
        have hrew : ∀ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ * z ⟨p.val + 1, by omega⟩ =
            (2 : ℤ) * z ⟨p.val + 1, by omega⟩ := fun p => by simp [p2Weight]
        simp_rw [hrew, hsum_edge (fun _ => (2 : ℤ))]; norm_num
      have h2 : ∑ w : Fin 42, p2Weight ⟨w.val + 8, by omega⟩ * z ⟨w.val + 8, by omega⟩ = 8 := by
        have hrew : ∀ w : Fin 42, p2Weight ⟨w.val + 8, by omega⟩ * z ⟨w.val + 8, by omega⟩ =
            (2 : ℤ) * z ⟨w.val + 8, by omega⟩ := fun w => by simp [p2Weight]
        simp_rw [hrew, hsum_orb (fun _ => (2 : ℤ))]; norm_num
      rw [h0, h1, h2]; norm_num
    have hgram : p2GramQuad z = 20 := by
      rw [p2GramQuad, ec_sum_fin50, hz0]
      have h0 : p2Weight 0 * (2 * 2) = 4 := by simp [p2Weight]
      have h1 : ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ *
          (z ⟨p.val + 1, by omega⟩ * z ⟨p.val + 1, by omega⟩) = 8 := by
        have hrew : ∀ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ *
            (z ⟨p.val + 1, by omega⟩ * z ⟨p.val + 1, by omega⟩) =
            (2 * z ⟨p.val + 1, by omega⟩) * z ⟨p.val + 1, by omega⟩ := fun p => by
          have hne : p.val + 1 ≠ 0 := by omega
          simp only [p2Weight, hne, ↓reduceIte]; ring
        simp_rw [hrew, hsum_edge (fun p => 2 * z ⟨p.val + 1, by omega⟩)]
        simp_rw [hz_a]; norm_num
      have h2 : ∑ w : Fin 42, p2Weight ⟨w.val + 8, by omega⟩ *
          (z ⟨w.val + 8, by omega⟩ * z ⟨w.val + 8, by omega⟩) = 8 := by
        have hrew : ∀ w : Fin 42, p2Weight ⟨w.val + 8, by omega⟩ *
            (z ⟨w.val + 8, by omega⟩ * z ⟨w.val + 8, by omega⟩) =
            (2 * z ⟨w.val + 8, by omega⟩) * z ⟨w.val + 8, by omega⟩ := fun w => by
          have hne : w.val + 8 ≠ 0 := by omega
          simp only [p2Weight, hne, ↓reduceIte]; ring
        simp_rw [hrew, hsum_orb (fun w => 2 * z ⟨w.val + 8, by omega⟩)]
        simp_rw [hz_u]; norm_num
      rw [h0, h1, h2]; norm_num
    have ha0 : F.vPlusAdjMul z 0 = 8 := by
      rw [ec_vPlusAdjMul_0]
      have h1 : ∑ p : Fin 7, z ⟨p.val + 1, by omega⟩ = 4 := by
        have := hsum_edge (fun _ => (1 : ℤ))
        simpa using this
      rw [h1]; norm_num
    have ha_edge : ∀ k : Fin 4, F.vPlusAdjMul z ⟨(a k).val + 1, by omega⟩ = 10 := by
      intro k
      rw [ec_vPlusAdjMul_edge, hz0, hz_a k]
      have ht : ∑ w : Fin 42, (if orbitTouch (a k) w then z ⟨w.val + 8, by omega⟩ else 0) = 2 := by
        have hrew : ∀ w : Fin 42, (if orbitTouch (a k) w then z ⟨w.val + 8, by omega⟩ else 0) =
            (if orbitTouch (a k) w then (1 : ℤ) else 0) * z ⟨w.val + 8, by omega⟩ := fun w => by
          split_ifs <;> ring
        simp_rw [hrew, hsum_orb (fun w => if orbitTouch (a k) w then (1 : ℤ) else 0)]
        have hne_kp : k ≠ finPrev k := fun h =>
          finNext_ne_self (by decide) (finPrev k) (by rw [finNext_finPrev, ← h])
        have htouch_iff : ∀ j : Fin 4, orbitTouch (a k) (u j) = true ↔ j = k ∨ j = finPrev k := by
          intro j
          rw [orbitTouch_iff]
          have hm : a k ∈ ({orbitI (u j), orbitJ (u j)} : Finset (Fin 7)) ↔
              a k ∈ ({a j, a (finNext j)} : Finset (Fin 7)) := by rw [(hstep j).1]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          constructor
          · intro h
            rcases hm.mp (by rcases h with h | h; exact Or.inl h.symm; exact Or.inr h.symm) with h1 | h1
            · exact Or.inl (ha_inj h1).symm
            · exact Or.inr ((finNext_eq_iff j k).mp (ha_inj h1).symm)
          · rintro (rfl | rfl)
            · rcases hm.mpr (Or.inl rfl) with h | h; exact Or.inl h.symm; exact Or.inr h.symm
            · have h : a k = a (finNext (finPrev k)) := by rw [finNext_finPrev]
              rcases hm.mpr (Or.inr h) with h' | h'; exact Or.inl h'.symm; exact Or.inr h'.symm
        have hsub : ∑ j : Fin 4, (if orbitTouch (a k) (u j) = true then (1 : ℤ) else 0) =
            ∑ j ∈ ({k, finPrev k} : Finset (Fin 4)), (1 : ℤ) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j; simp [htouch_iff j]
        rw [hsub, Finset.sum_pair hne_kp]; norm_num
      rw [ht]; norm_num
    have ha_orb_gen : ∀ w : Fin 42, F.vPlusAdjMul z ⟨w.val + 8, by omega⟩ =
        2 * ((({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ A4).card +
          ∑ k : Fin 4, orbitQ F w (u k)) := by
      intro w
      rw [ec_vPlusAdjMul_orb, hz_edge_mem, hz_edge_mem, hsum_orb (fun v => orbitQ F w v)]
      have hcard : ((({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ A4).card : ℤ) =
          (if orbitI w ∈ A4 then 1 else 0) + (if orbitJ w ∈ A4 then 1 else 0) := by
        rw [Finset.card_eq_sum_ones]
        have hflt : ∑ _p ∈ ({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ A4, (1 : ℕ) =
            ∑ p ∈ ({orbitI w, orbitJ w} : Finset (Fin 7)), if p ∈ A4 then 1 else 0 := by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext p; simp [and_comm]) fun _ _ => rfl
        rw [hflt, Finset.sum_pair (orbitI_ne_orbitJ w)]
        by_cases h1 : orbitI w ∈ A4 <;> by_cases h2 : orbitJ w ∈ A4 <;> simp [h1, h2]
      rw [hcard]
    have ha_orb : ∀ k : Fin 4, F.vPlusAdjMul z ⟨(u k).val + 8, by omega⟩ = 10 := by
      intro k
      rw [ha_orb_gen (u k)]
      have hc2 : (({orbitI (u k), orbitJ (u k)} : Finset (Fin 7)) ∩ A4).card = 2 := by
        rw [(hstep k).1]
        have hsub : ({a k, a (finNext k)} : Finset (Fin 7)) ⊆ A4 := by
          intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair]
        exact fun h => finNext_ne_self (by decide) k (ha_inj h).symm
      have hq3 : ∑ j : Fin 4, orbitQ F (u k) (u j) = 3 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), orbitQ_self_eq_zero, zero_add]
        have h1 : ∑ j ∈ (Finset.univ : Finset (Fin 4)).erase k, orbitQ F (u k) (u j) =
            ∑ _j ∈ (Finset.univ : Finset (Fin 4)).erase k, (1 : ℤ) :=
          Finset.sum_congr rfl fun j hj => hQ_ne k j (Finset.mem_erase.mp hj).1.symm
        rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin]; norm_num
      rw [hc2, hq3]; norm_num
    have hquad : F.vPlusAdjQuad z = 96 := by
      rw [InvolutionFrame.vPlusAdjQuad, ec_sum_fin50, hz0, ha0]
      have h1 : ∑ p : Fin 7, z ⟨p.val + 1, by omega⟩ * F.vPlusAdjMul z ⟨p.val + 1, by omega⟩ = 40 := by
        have hcomm : ∀ p : Fin 7, z ⟨p.val + 1, by omega⟩ * F.vPlusAdjMul z ⟨p.val + 1, by omega⟩ =
            F.vPlusAdjMul z ⟨p.val + 1, by omega⟩ * z ⟨p.val + 1, by omega⟩ := fun p => mul_comm _ _
        simp_rw [hcomm, hsum_edge (fun p => F.vPlusAdjMul z ⟨p.val + 1, by omega⟩), ha_edge]; norm_num
      have h2 : ∑ w : Fin 42, z ⟨w.val + 8, by omega⟩ * F.vPlusAdjMul z ⟨w.val + 8, by omega⟩ = 40 := by
        have hcomm : ∀ w : Fin 42, z ⟨w.val + 8, by omega⟩ * F.vPlusAdjMul z ⟨w.val + 8, by omega⟩ =
            F.vPlusAdjMul z ⟨w.val + 8, by omega⟩ * z ⟨w.val + 8, by omega⟩ := fun w => mul_comm _ _
        simp_rw [hcomm, hsum_orb (fun w => F.vPlusAdjMul z ⟨w.val + 8, by omega⟩), ha_orb]; norm_num
      rw [h1, h2]; norm_num
    have hm0 : F.vPlusMMinusQuad z = 0 := by
      rw [InvolutionFrame.vPlusMMinusQuad, hgram, hquad, hlin]; norm_num
    have hrows : ∀ x : Fin 50, F.vPlusMMinusRow z x = 0 :=
      (p2_vplus_mminus_psd_and_kernel_lift F z).2.2.mp hm0
    refine ⟨hlin, hm0, hrows, fun w hw => ?_⟩
    have hrow := hrows ⟨w.val + 8, by omega⟩
    rw [InvolutionFrame.vPlusMMinusRow, hlin, ha_orb_gen w] at hrow
    have hzw : z ⟨w.val + 8, by omega⟩ = 0 := by
      dsimp only [z]; rw [ec_r4Vec50_orb]
      exact Finset.sum_eq_zero fun k _ => by simp [hw k]
    have hwt : p2Weight ⟨w.val + 8, by omega⟩ = 2 := by simp [p2Weight]
    rw [hzw, hwt] at hrow
    have hcast : ∑ k : Fin 4, orbitQ F w (u k) = ((∑ k : Fin 4, orbitQNat F w (u k) : ℕ) : ℤ) := by
      simp [orbitQ, Nat.cast_sum]
    rw [hcast] at hrow
    have hnat : (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ A4).card +
        (∑ k : Fin 4, orbitQNat F w (u k)) = 2 := by
      have hz : ((({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ A4).card : ℤ) +
          ((∑ k : Fin 4, orbitQNat F w (u k) : ℕ) : ℤ) = 2 := by linarith
      exact_mod_cast hz
    dsimp only [A4] at hnat
    refine ⟨by omega, by omega, fun hi hj k => ?_⟩
    have hc2 : (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ A4).card = 2 := by
      have hsub : ({orbitI w, orbitJ w} : Finset (Fin 7)) ⊆ A4 := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl; exact hi; exact hj
      rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair (orbitI_ne_orbitJ w)]
    have hsum0 : ∑ j : Fin 4, orbitQNat F w (u j) = 0 := by omega
    have hq0 : orbitQNat F w (u k) = 0 := Finset.sum_eq_zero_iff.mp hsum0 k (Finset.mem_univ k)
    have hne := p2_no_edges_of_orbitQNat_eq_zero F hq0
    exact ⟨hq0, hne.2.1, hne.2.2⟩

/-- **Theorem 3 (`p2_no_t_invariant_hoffman_coclique_22` — `2`-Line No `t`-Invariant `C₂₂` Theorem):**
On **ANY** involution frame `F : InvolutionFrame G t` of **ANY** Conway-99 graph `G`, NO
Hoffman-bound `22`-coclique `C : Finset V` (`C.card = 22`, independent) can be `t`-invariant
(`∀ v : V, t v ∈ C ↔ v ∈ C`):
- If `F.v₀ ∈ C`, `t` acts fixed-point-freely on `C.erase F.v₀` (size `21`), contradicting `2 ∣ 21`;
- If `F.v₀ ∉ C`, `conway99_mplus_psd_and_kernel_lift_int` forces `|N(F.v₀) ∩ C| = 4`, yet every
  `v ∈ N(F.v₀) ∩ C` satisfies `G.Adj v (t v)` with `t v ∈ C`, contradicting independence of `C`. -/
theorem p2_no_t_invariant_hoffman_coclique_22 (F : InvolutionFrame G t)
    (C : Finset V) (hcard : C.card = 22)
    (hind : ∀ x ∈ C, ∀ y ∈ C, ¬ G.Adj x y) :
    ¬ (∀ v : V, t v ∈ C ↔ v ∈ C) := by
  intro hinv
  by_cases hv0 : F.v₀ ∈ C
  · -- Case 1: `t` acts as a fixed-point-free involution on `C.erase F.v₀` (`card = 21`)
    let S := C.erase F.v₀
    have hS21 : S.card = 21 := by rw [Finset.card_erase_of_mem hv0, hcard]
    have hmap : ∀ x ∈ S, t x ∈ S := fun x hx => by
      rcases Finset.mem_erase.mp hx with ⟨hne, hxC⟩
      refine Finset.mem_erase.mpr ⟨fun h => hne ?_, (hinv x).mpr hxC⟩
      rw [← F.ht2 x, h, F.t_v0]
    have hne : ∀ x ∈ S, t x ≠ x := fun x hx hfix =>
      (Finset.mem_erase.mp hx).1 ((F.fix_iff x).mp hfix)
    let Orbs : Finset (Finset V) := S.image fun x => ({x, t x} : Finset V)
    have hfib : ∀ B ∈ Orbs, (S.filter fun x => ({x, t x} : Finset V) = B).card = 2 := by
      intro B hB
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hB
      have hEq : (S.filter fun y => ({y, t y} : Finset V) = {x, t x}) = {x, t x} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩
          have hm : y ∈ ({x, t x} : Finset V) := h ▸ by simp
          simpa using hm
        · rintro (rfl | rfl)
          · exact ⟨hx, rfl⟩
          · exact ⟨hmap x hx, by rw [F.ht2 x, Finset.pair_comm]⟩
      rw [hEq, Finset.card_pair (hne x hx).symm]
    have hsum := Finset.card_eq_sum_card_fiberwise (s := S) (t := Orbs)
      (f := fun x => ({x, t x} : Finset V)) (fun x hx => Finset.mem_image_of_mem _ hx)
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hS21] at hsum
    omega
  · -- Case 2: `F.v₀ ∉ C` ⇒ `M_+ 1_C = 0` forces `|N(F.v₀) ∩ C| = 4`, contradicting `N(v₀) ≅ 7 K₂`
    let f : V → ℤ := fun v => if v ∈ C then 1 else 0
    have hsum : ∑ v : V, f v = 22 := by
      dsimp only [f]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hflt : (Finset.univ : Finset V).filter (fun v => v ∈ C) = C := by ext v; simp
      rw [hflt, hcard]; norm_num
    have hsq : ∑ v : V, f v * f v = 22 := by
      have hpt : ∀ v : V, f v * f v = f v := fun v => by dsimp only [f]; split_ifs <;> norm_num
      simp_rw [hpt]; exact hsum
    have hquad : ∑ v : V, ∑ w ∈ G.neighborFinset v, f v * f w = 0 :=
      Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w hw => by
        dsimp only [f]
        by_cases hv : v ∈ C
        · by_cases hw' : w ∈ C
          · exact (hind v hv w hw' ((SimpleGraph.mem_neighborFinset G _ _).mp hw)).elim
          · simp [hw']
        · simp [hv]
    have hM0 : 11 * (4 * (∑ v : V, f v * f v) + ∑ v : V, ∑ w ∈ G.neighborFinset v, f v * f w) -
        2 * ((∑ v : V, f v) * (∑ v : V, f v)) = 0 := by
      rw [hsum, hsq, hquad]; norm_num
    have hrow := (conway99_mplus_psd_and_kernel_lift_int F.hG f).2.mp hM0 F.v₀
    rw [hsum] at hrow
    have hfv0 : f F.v₀ = 0 := by simp [f, hv0]
    have hnb : ∑ w ∈ G.neighborFinset F.v₀, f w = ((G.neighborFinset F.v₀ ∩ C).card : ℤ) := by
      dsimp only [f]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hflt : (G.neighborFinset F.v₀).filter (fun w => w ∈ C) = G.neighborFinset F.v₀ ∩ C := by
        ext w; simp
      rw [hflt]
    rw [hfv0, hnb] at hrow
    have hdeg4 : (G.neighborFinset F.v₀ ∩ C).card = 4 := by
      have hz : ((G.neighborFinset F.v₀ ∩ C).card : ℤ) = 4 := by linarith
      exact_mod_cast hz
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset F.v₀ ∩ C).card)
    rcases Finset.mem_inter.mp hw with ⟨hwN, hwC⟩
    have hadj_t : G.Adj w (t w) :=
      (F.adj_t_iff w).mpr ((SimpleGraph.mem_neighborFinset G F.v₀ w).mp hwN)
    exact hind w hwC (t w) ((hinv w).mpr hwC) hadj_t

end FrameVMinusHelpers

end P2VMinusEvenCycleDefs

end Graphs.Conway99
