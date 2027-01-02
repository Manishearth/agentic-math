import Graphs.Conway99.P2RCycleMMinusKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 `p = 2` `G_{L₂(3)} = ∅` Zero-Computer Theorems & Universal Prism-Pair Must-Cross (`V5-10`)

Formalizes all four zero-computer Wave-50a `p = 2` (`InvolutionFrame`) theorems in pure integer
and combinatorial arithmetic (**zero floating point, zero `ℝ`, zero `√2`, zero `native_decide`,
zero `sorry`, zero extra axioms, zero edits to existing proofs**):

1. **Theorem 1 — `k_a ≠ 5` & No `r = 5`-Cycle (`p2_hub_five_pairs_forces_sixth`,
   `p2_empty_hubPairCount_ne_five_and_no_r5`):**
   - *Unconditional:* if `10` of the `12` `a`-touching `Γ₂(v₀)` orbits are `q₂`-closed (`5`
     `a`-sharing `q₂`-pairs) leaving `{u, v}`, then `orbitQ_sum_cn` + `P2IndexSharingZeroCross`
     unconditionally forces `IsOrbitQ2 F u v`. If `{orbitI u, orbitJ u} = {orbitI v, orbitJ v}`,
     this forces an induced `L₂(3)` edge `(l23PairGraph F).Adj (orbitI u) (orbitJ u)`; otherwise
     it promotes `k_a = 5 → 6`.
   - *Under `G_{L₂(3)} = ∅` (`∀ i j, ¬ (l23PairGraph F).Adj i j`):* for every `a : Fin 7`,
     `p2HubPairCount F a ≠ 5` (hence `k_a ∈ {0, 1, 2, 3, 4, 6}`), NO `q₂`-closed `touchPairOrbits a B`
     with `a ∉ B` and `B.card = 5` exists (eliminating both `C_5 ⊔ K_1` and `(C_2 ⊔ C_3) ⊔ K_1`),
     and in particular NO `r = 5`-cycle `IsRCycleAt F a (by decide : 2 ≤ 5) b sOut` exists.
2. **Theorem 2 — `19v` Triangle `M₋` Kernel & Twin-Leaf / Tri19-Vertex `k_b ≤ 3` Exclusion
   (`p2_tri19_mminus_kernel`, `p2_twin_leaf_and_tri19_vertex_hubPairCount_le_three`):**
   - Any `19v` `|∩| = 1` Triangle `IsTri19At F a b c s_ab s_ac s_bc` places
     `y₁₉ = 3 e_{v₀} + 2 · 1_{a,b,c} + 1_{U_tri}` (`∑ y₁₉ = 27`) into `ker(M₋)` via the exact
     pure-`ℤ` identity `y₁₉ᵀ M₋ y₁₉ = -36 (q_a + q_b + q_c) ≥ 0`, killing all `3` free internal
     cross-pairs (`q_a = q_b = q_c = 0`) and forcing `∑_{u ∈ U_tri} Q(w, u) = 3 - 2 |pair(w) ∩ {a,b,c}|`
     for all `36` outside orbits (`1` on all `24` mixed orbits, `3` on all `12` disjoint orbits).
   - Combining Zero-Cross at `b` with the `M₋` outer-degree bound `≤ 1` yields `4 ≤ 10 - 2 k_b`,
     proving unconditionally `p2HubPairCount F b₀ ≤ 3 ∧ p2HubPairCount F b₁ ≤ 3` for every
     `Twin(a; b₀, b₁)` and `p2HubPairCount F a ≤ 3 ∧ p2HubPairCount F b ≤ 3 ∧ p2HubPairCount F c ≤ 3`
     for every `Tri19(a, b, c)` (plus the `H_a = C_2 + C_2 + C_2` corollary forcing `k_b ≤ 3` for all `b ≠ a`).
3. **Theorem 3 — `n₁ = 21` Zero-`1`-Cycle Theorem (`p2_n1_21_zero_one_cycle`):**
   - Proves `p2ShareOnePairCount F ≤ 21` unconditionally; whenever `n₁ = p2ShareOnePairCount F = 21`,
     every edge `{i, j}` (`i ≠ j : Fin 7`) satisfies `orbitQNat F S_{ij} O_{ij} = 0`,
     `orbitSame = orbitOpp = 0`, zero edges between `sameOrbit F i j` and `oppOrbit F i j`,
     `¬ (l23PairGraph F).Adj i j`, and `¬ G.Adj (zVert F i s j false) (zVert F i s j true)`
     (`1`-cycle-free on every `M_{i,s}`).
4. **Theorem 4 — Bonus Kernel 5: Universal Prism-Pair Must-Cross
   (`p2_prism_pair_must_cross_disjoint`, `p2_prism_pair_must_cross_overlap_chain_mix`):**
   Pure-`ℤ` `50`-dimensional `V_+` `M₋` (`p2_vplus_mminus_psd_and_kernel_lift`) lower bounds on
   the cross-edge sum `∑ Q(P₁, P₂)` between any two `q₂`-pairs:
   - *Disjoint `|∩| = 1` pairs* (`6` distinct indices): `∑ Q(P₁, P₂) ≥ 2` via `[4,2,2,-4,-2,-2; 4,5,-4,-5]`
     (`0 ≤ 576 q₀₀ + 720 q₀₁ + 720 q₁₀ + 900 q₁₁ - 612`, symmetric under swaps).
   - *Share-1-leaf `|∩| = 1` pairs* (`5` distinct indices): `∑ Q(P₁, P₂) ≥ 1` via `[-2,-1,2,1; -2,-2,2,2]`
     (`0 ≤ 144 ∑ Q - 72`).
   - *Chain `|∩| = 1` pairs* (`5` distinct indices, hub `c` is a leaf of `a`): Zero-Cross forces
     `Q(u_link, v₀) = Q(u_link, v₁) = 0`, and `[-4,-2,2,2,2; -4,-3,4,4]` gives
     `0 ≤ 576 (Q(u_free, v₀) + Q(u_free, v₁)) - 14`, forcing `1 ≤ Q(u_free, v₀) + Q(u_free, v₁)`.
   - *Mix (`|∩| = 1` + disjoint `|∩| = 0` `KG(7, 2)` pair, all `7` indices distinct):*
     `∑ Q(P₁, P₂) ≥ 1` via `[-2,-1,-1,1,1,1,1; -2,-2,2,2]` (`0 ≤ 144 ∑ Q - 72`).
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Pure `Fin 7` / `Fin 42` Orbit Helpers & Public Definitions -/

section P2EmptyDefs

private lemma p2e_sum_fin50 (g : Fin 50 → ℤ) :
    ∑ x : Fin 50, g x =
      g 0 + (∑ p : Fin 7, g ⟨p.val + 1, by omega⟩) +
        (∑ u : Fin 42, g ⟨u.val + 8, by omega⟩) := by
  rw [← Fintype.sum_equiv p2IdxEquiv (fun c => g (p2IdxEquiv c)) g (fun _ => rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]
  rfl

private lemma p2e_orbitTouch_card (a : Fin 7) :
    ((Finset.univ : Finset (Fin 42)).filter fun w => orbitTouch a w = true).card = 12 :=
  (by decide : ∀ i : Fin 7,
    ((Finset.univ : Finset (Fin 42)).filter fun w => orbitTouch i w = true).card = 12) a

private lemma p2e_orbitIdxUnord_comm (i j : Fin 7) (s : Bool) :
    orbitIdxUnord i j s = orbitIdxUnord j i s := by
  revert i j s; decide

private lemma p2e_orbitIdxUnord_orbitTable (u : Fin 42) :
    orbitIdxUnord (orbitI u) (orbitJ u) (orbitSide u) = u := by
  revert u; decide

private lemma p2e_orbitIdxUnord_pair_eq {i j : Fin 7} (hij : i ≠ j) (s : Bool) :
    ({orbitI (orbitIdxUnord i j s), orbitJ (orbitIdxUnord i j s)} : Finset (Fin 7)) = {i, j} := by
  revert i j s hij; decide

private lemma p2e_orbitIdxUnord_side {i j : Fin 7} (hij : i ≠ j) (s : Bool) :
    orbitSide (orbitIdxUnord i j s) = s := by
  revert i j s hij; decide

private lemma p2e_orbitI_lt_orbitJ (u : Fin 42) : orbitI u < orbitJ u := by
  revert u; decide

private lemma p2e_orbitTouch_orbitIdxUnord {i j p : Fin 7} (hij : i ≠ j) (s : Bool) :
    orbitTouch p (orbitIdxUnord i j s) = true ↔ p = i ∨ p = j := by
  rw [orbitTouch_iff]
  have hm : p ∈ ({orbitI (orbitIdxUnord i j s), orbitJ (orbitIdxUnord i j s)} : Finset (Fin 7)) ↔
      p ∈ ({i, j} : Finset (Fin 7)) := by rw [p2e_orbitIdxUnord_pair_eq hij s]
  simpa [eq_comm] using hm

private lemma p2e_orbitIdxUnord_eq_iff {a b₁ b₂ : Fin 7} (h1 : a ≠ b₁) (h2 : a ≠ b₂)
    (s₁ s₂ : Bool) :
    orbitIdxUnord a b₁ s₁ = orbitIdxUnord a b₂ s₂ ↔ b₁ = b₂ ∧ s₁ = s₂ := by
  constructor
  · intro h
    have hs : s₁ = s₂ := by
      rw [← p2e_orbitIdxUnord_side h1 s₁, ← p2e_orbitIdxUnord_side h2 s₂, h]
    have hp : ({a, b₁} : Finset (Fin 7)) = {a, b₂} := by
      rw [← p2e_orbitIdxUnord_pair_eq h1 s₁, ← p2e_orbitIdxUnord_pair_eq h2 s₂, h]
    have hb_in : b₁ ∈ ({a, b₂} : Finset (Fin 7)) := hp ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
    exact ⟨hb_in.resolve_left h1.symm, hs⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma p2e_pair_ne_of_left {α : Type*} [DecidableEq α] {i₁ j₁ i₂ j₂ : α}
    (h1 : i₁ ≠ i₂) (h2 : i₁ ≠ j₂) : ({i₁, j₁} : Finset α) ≠ {i₂, j₂} := by
  intro h
  have hm : i₁ ∈ ({i₂, j₂} : Finset α) := h ▸ by simp
  simp [h1, h2] at hm

private lemma p2e_pair_ne_of_right {α : Type*} [DecidableEq α] {i₁ j₁ i₂ j₂ : α}
    (h1 : j₁ ≠ i₂) (h2 : j₁ ≠ j₂) : ({i₁, j₁} : Finset α) ≠ {i₂, j₂} := by
  intro h
  have hm : j₁ ∈ ({i₂, j₂} : Finset α) := h ▸ by simp
  simp [h1, h2] at hm

private lemma p2e_orbitIdxUnord_ne_of_pair_ne {i₁ j₁ i₂ j₂ : Fin 7}
    (h1 : i₁ ≠ j₁) (h2 : i₂ ≠ j₂) (s₁ s₂ : Bool)
    (hpair : ({i₁, j₁} : Finset (Fin 7)) ≠ {i₂, j₂}) :
    orbitIdxUnord i₁ j₁ s₁ ≠ orbitIdxUnord i₂ j₂ s₂ := by
  intro h
  apply hpair
  rw [← p2e_orbitIdxUnord_pair_eq h1 s₁, ← p2e_orbitIdxUnord_pair_eq h2 s₂, h]

private lemma p2e_orbitIdxUnord_ne_not {i j : Fin 7} (hij : i ≠ j) (s : Bool) :
    orbitIdxUnord i j s ≠ orbitIdxUnord i j (!s) := by
  intro h
  have hs := ((p2e_orbitIdxUnord_eq_iff hij hij s (!s)).mp h).2
  cases s <;> simp at hs

private lemma p2e_notMem_of_card_insert_eq {α : Type*} [DecidableEq α] {x : α} {s : Finset α}
    {n : ℕ} (hcard : (insert x s).card = n + 1) (hle : s.card ≤ n) : x ∉ s ∧ s.card = n := by
  by_cases hx : x ∈ s
  · rw [Finset.insert_eq_of_mem hx] at hcard; omega
  · rw [Finset.card_insert_of_notMem hx] at hcard; exact ⟨hx, by omega⟩

private lemma p2e_card_le_insert {α : Type*} [DecidableEq α] (x : α) {s : Finset α} {n : ℕ}
    (h : s.card ≤ n) : (insert x s).card ≤ n + 1 :=
  (Finset.card_insert_le x s).trans (Nat.add_le_add_right h 1)

private lemma p2e_card2_ne {α : Type*} [DecidableEq α] {a b : α}
    (h : ({a, b} : Finset α).card = 2) : a ≠ b := by
  intro hab; subst hab; simp at h

private lemma p2e_card3_step {α : Type*} [DecidableEq α] {a b c : α}
    (h : ({a, b, c} : Finset α).card = 3) :
    (a ≠ b ∧ a ≠ c) ∧ ({b, c} : Finset α).card = 2 := by
  have ⟨hm, hc⟩ := p2e_notMem_of_card_insert_eq h Finset.card_le_two
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  exact ⟨hm, hc⟩

private lemma p2e_card4_step {α : Type*} [DecidableEq α] {a b c d : α}
    (h : ({a, b, c, d} : Finset α).card = 4) :
    (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ ({b, c, d} : Finset α).card = 3 := by
  have ⟨hm, hc⟩ := p2e_notMem_of_card_insert_eq h (p2e_card_le_insert b Finset.card_le_two)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  exact ⟨hm, hc⟩

private lemma p2e_card5_step {α : Type*} [DecidableEq α] {a b c d e : α}
    (h : ({a, b, c, d, e} : Finset α).card = 5) :
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e) ∧ ({b, c, d, e} : Finset α).card = 4 := by
  have ⟨hm, hc⟩ := p2e_notMem_of_card_insert_eq h
    (p2e_card_le_insert b (p2e_card_le_insert c Finset.card_le_two))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  exact ⟨hm, hc⟩

private lemma p2e_card6_step {α : Type*} [DecidableEq α] {a b c d e f : α}
    (h : ({a, b, c, d, e, f} : Finset α).card = 6) :
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f) ∧ ({b, c, d, e, f} : Finset α).card = 5 := by
  have ⟨hm, hc⟩ := p2e_notMem_of_card_insert_eq h
    (p2e_card_le_insert b (p2e_card_le_insert c (p2e_card_le_insert d Finset.card_le_two)))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  exact ⟨hm, hc⟩

private lemma p2e_card7_step {α : Type*} [DecidableEq α] {a b c d e f g : α}
    (h : ({a, b, c, d, e, f, g} : Finset α).card = 7) :
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ a ≠ g) ∧ ({b, c, d, e, f, g} : Finset α).card = 6 := by
  have ⟨hm, hc⟩ := p2e_notMem_of_card_insert_eq h
    (p2e_card_le_insert b (p2e_card_le_insert c (p2e_card_le_insert d (p2e_card_le_insert e Finset.card_le_two))))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  exact ⟨hm, hc⟩

private lemma p2e_same_pair_of_two_touches {a b : Fin 7} (hab : a ≠ b) {u : Fin 42}
    (ha : orbitTouch a u = true) (hb : orbitTouch b u = true) :
    ({orbitI u, orbitJ u} : Finset (Fin 7)) = {a, b} := by
  rcases (orbitTouch_iff a u).mp ha with hi | hj <;>
    rcases (orbitTouch_iff b u).mp hb with hi' | hj'
  · exact (hab (hi.symm.trans hi')).elim
  · rw [hi, hj']
  · rw [hi', hj, Finset.pair_comm]
  · exact (hab (hj.symm.trans hj')).elim

private lemma p2e_same_ij_of_pair_eq {u v : Fin 42}
    (h : ({orbitI u, orbitJ u} : Finset (Fin 7)) = {orbitI v, orbitJ v}) :
    orbitI u = orbitI v ∧ orbitJ u = orbitJ v := by
  have hu := p2e_orbitI_lt_orbitJ u
  have hv := p2e_orbitI_lt_orbitJ v
  have hi : orbitI u ∈ ({orbitI v, orbitJ v} : Finset (Fin 7)) := h ▸ by simp
  have hj : orbitJ u ∈ ({orbitI v, orbitJ v} : Finset (Fin 7)) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with h1 | h1 <;> rcases hj with h2 | h2
  · exact (ne_of_lt hu (h1.trans h2.symm)).elim
  · exact ⟨h1, h2⟩
  · rw [h1, h2] at hu; exact (lt_asymm hu hv).elim
  · exact (ne_of_lt hu (h1.trans h2.symm)).elim

private lemma p2e_orbit_eq_of_same_ij_ne {u v : Fin 42} (hne : u ≠ v)
    (hi : orbitI u = orbitI v) (hj : orbitJ u = orbitJ v) :
    (u = orbitIdxUnord (orbitI u) (orbitJ u) false ∧ v = orbitIdxUnord (orbitI u) (orbitJ u) true) ∨
    (u = orbitIdxUnord (orbitI u) (orbitJ u) true ∧ v = orbitIdxUnord (orbitI u) (orbitJ u) false) := by
  have hu := p2e_orbitIdxUnord_orbitTable u
  have hv := p2e_orbitIdxUnord_orbitTable v
  cases hsu : orbitSide u <;> cases hsv : orbitSide v
  · exact (hne (by rw [← hu, ← hv, hi, hj, hsu, hsv])).elim
  · exact Or.inl ⟨hsu ▸ hu.symm, by rw [← hi, ← hj] at hv; exact hsv ▸ hv.symm⟩
  · exact Or.inr ⟨hsu ▸ hu.symm, by rw [← hi, ← hj] at hv; exact hsv ▸ hv.symm⟩
  · exact (hne (by rw [← hu, ← hv, hi, hj, hsu, hsv])).elim

private lemma p2e_pair_inter_card_eq (T : Finset (Fin 7)) (u : Fin 42) :
    (({orbitI u, orbitJ u} : Finset (Fin 7)) ∩ T).card =
      (if orbitI u ∈ T then 1 else 0) + (if orbitJ u ∈ T then 1 else 0) := by
  rw [Finset.card_eq_sum_ones]
  have hflt : ∑ _p ∈ ({orbitI u, orbitJ u} : Finset (Fin 7)) ∩ T, (1 : ℕ) =
      ∑ p ∈ ({orbitI u, orbitJ u} : Finset (Fin 7)), if p ∈ T then 1 else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext p; simp [and_comm]) fun _ _ => rfl
  rw [hflt, Finset.sum_pair (orbitI_ne_orbitJ u)]

/-- The `6` `Γ₂(v₀)` `t`-orbits lying inside the triple `{a, b, c}`. -/
def tri19Orbits (a b c : Fin 7) : Finset (Fin 42) :=
  Finset.univ.filter fun u =>
    orbitI u ∈ ({a, b, c} : Finset (Fin 7)) ∧ orbitJ u ∈ ({a, b, c} : Finset (Fin 7))

/-- Pure-integer `50`-coordinate `V_+` kernel vector for a `19v` Triangle on `{a, b, c}`:
`y₁₉ = 3 · e_{v₀} + 2 · 1_{a, b, c} + 1_{tri19Orbits a b c}` (`∑ y₁₉ = 27`). -/
def tri19Vec50 (a b c : Fin 7) (x : Fin 50) : ℤ :=
  match p2IdxEquiv.symm x with
  | Sum.inl () => 3
  | Sum.inr (Sum.inl p) => if p ∈ ({a, b, c} : Finset (Fin 7)) then 2 else 0
  | Sum.inr (Sum.inr u) => if u ∈ tri19Orbits a b c then 1 else 0

/-- Generic `50`-coordinate `V_+` test vector (`y 0 = 0`) supported on `Fin 7` (`wE`) and `4`
orbits `u₀, u₁, v₀, v₁ : Fin 42` with weights `w₀, w₁, z₀, z₁ : ℤ`. -/
def pairCrossVec50 (wE : Fin 7 → ℤ) (u₀ u₁ v₀ v₁ : Fin 42) (w₀ w₁ z₀ z₁ : ℤ) (x : Fin 50) : ℤ :=
  match p2IdxEquiv.symm x with
  | Sum.inl () => 0
  | Sum.inr (Sum.inl p) => wE p
  | Sum.inr (Sum.inr u) =>
      (if u = u₀ then w₀ else 0) + (if u = u₁ then w₁ else 0) +
      (if u = v₀ then z₀ else 0) + (if u = v₁ then z₁ else 0)

section FrameDefs

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- Every `Γ₂(v₀)` `t`-orbit `u : Fin 42` has a unique `q₂`-partner `v : Fin 42` with `IsOrbitQ2 F u v`. -/
lemma existsUnique_orbitQ2_partner (F : InvolutionFrame G t) (u : Fin 42) :
    ∃! v : Fin 42, IsOrbitQ2 F u v := by
  obtain ⟨_, _, _, _, v₀', hfix', _, _, hq2p, _⟩ :=
    conway99_involution_unique F.hG t F.ht2 F.ht_ne
  have hv0_eq : v₀' = F.v₀ := (F.fix_iff v₀').mp ((hfix' v₀').mpr rfl)
  rw [hv0_eq] at hq2p
  have hu_g2 : orbitRep F u ∈ gamma2 G F.v₀ := orbitRep_mem_gamma2 F u
  obtain ⟨hcard2, hsub, hinv⟩ := hq2p (orbitRep F u) hu_g2
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (q2 G t (orbitRep F u)).card)
  have hw_g2 : w ∈ gamma2 G F.v₀ := hsub hw
  rw [gamma2_eq_biUnion_orbitSet] at hw_g2
  obtain ⟨v, _, hwv⟩ := Finset.mem_biUnion.mp hw_g2
  have hwt_eq : ({w, t w} : Finset V) = orbitSet F v := by
    simp only [orbitSet, Finset.mem_insert, Finset.mem_singleton] at hwv
    rcases hwv with rfl | rfl
    · rfl
    · rw [F.ht2, Finset.pair_comm]; rfl
  have hq : IsOrbitQ2 F u v := by
    unfold IsOrbitQ2
    rw [(hinv w hw).1, hwt_eq]
  refine ⟨v, hq, fun v' hv' => ?_⟩
  by_contra hne
  have heq : orbitSet F v' = orbitSet F v := hv'.symm.trans hq
  have hdisj : Disjoint (orbitSet F v') (orbitSet F v) :=
    orbitSet_pairwiseDisjoint F (Finset.mem_coe.mpr (Finset.mem_univ v'))
      (Finset.mem_coe.mpr (Finset.mem_univ v)) hne
  have hm : orbitRep F v' ∈ orbitSet F v' := by simp [orbitSet]
  exact Finset.disjoint_left.mp hdisj hm (heq ▸ hm)

/-- The unique `q₂`-partner `v : Fin 42` of orbit `u : Fin 42` (`IsOrbitQ2 F u v`). -/
noncomputable def orbitQ2Partner (F : InvolutionFrame G t) (u : Fin 42) : Fin 42 :=
  (existsUnique_orbitQ2_partner F u).choose

lemma orbitQ2Partner_spec (F : InvolutionFrame G t) (u : Fin 42) :
    IsOrbitQ2 F u (orbitQ2Partner F u) :=
  (existsUnique_orbitQ2_partner F u).choose_spec.1

lemma orbitQ2Partner_eq_of_isOrbitQ2 (F : InvolutionFrame G t) {u v : Fin 42}
    (h : IsOrbitQ2 F u v) : orbitQ2Partner F u = v :=
  ((existsUnique_orbitQ2_partner F u).choose_spec.2 v h).symm

lemma orbitQ2Partner_invol (F : InvolutionFrame G t) (u : Fin 42) :
    orbitQ2Partner F (orbitQ2Partner F u) = u :=
  orbitQ2Partner_eq_of_isOrbitQ2 F (isOrbitQ2_symm F (orbitQ2Partner_spec F u))

lemma orbitQ2Partner_ne_self (F : InvolutionFrame G t) (u : Fin 42) :
    orbitQ2Partner F u ≠ u := by
  intro h
  have hq := orbitQ2Partner_spec F u
  rw [h] at hq
  have h2 := (isOrbitQ2_iff_orbitQNat_eq_two F u u).mp hq
  rw [orbitQNat_self_eq_zero] at h2
  omega

/-- Exact bridge between `IsOrbitQ2` on `S_{ij}, O_{ij}` and adjacency in `l23PairGraph F`. -/
lemma isOrbitQ2_same_opp_iff_l23PairGraph (F : InvolutionFrame G t) {i j : Fin 7} (hij : i ≠ j) :
    IsOrbitQ2 F (orbitIdxUnord i j false) (orbitIdxUnord i j true) ↔ (l23PairGraph F).Adj i j := by
  have hlt_case : ∀ (a b : Fin 7), a < b →
      (IsOrbitQ2 F (orbitIdx a b false) (orbitIdx a b true) ↔ IsQ2Pair F a b) := by
    intro a b hab
    have ht0 := orbitTable_orbitIdx hab false
    have ht1 := orbitTable_orbitIdx hab true
    have hrep : orbitRep F (orbitIdx a b false) = zVert F a false b false := by
      dsimp only [orbitRep, orbitI, orbitJ, orbitSide]; rw [ht0]
    have hset : orbitSet F (orbitIdx a b true) = oppOrbit F a b := by
      rw [orbitSet_eq_orbitSetPair]
      dsimp only [orbitSetPair, orbitI, orbitJ, orbitSide]; rw [ht1]; rfl
    unfold IsOrbitQ2 IsQ2Pair; rw [hrep, hset]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 : orbitIdxUnord i j false = orbitIdx i j false := ite_eq_left hlt
    have h2 : orbitIdxUnord i j true = orbitIdx i j true := ite_eq_left hlt
    rw [h1, h2, hlt_case i j hlt]
    exact ⟨fun h => ⟨hij, h⟩, fun h => h.2⟩
  · have h1 : orbitIdxUnord i j false = orbitIdx j i false := ite_eq_right (not_lt_of_gt hgt)
    have h2 : orbitIdxUnord i j true = orbitIdx j i true := ite_eq_right (not_lt_of_gt hgt)
    rw [h1, h2, hlt_case j i hgt]
    exact ⟨fun h => ⟨hij, isQ2Pair_symm F hij.symm h⟩,
      fun h => isQ2Pair_symm F hij h.2⟩

/-- Global `#L₂(3) = 0` implies `G_{L₂(3)} = ∅` (`∀ i j, ¬ (l23PairGraph F).Adj i j`). -/
lemma l23PairGraph_empty_of_no_l23 (F : InvolutionFrame G t)
    (hNoL23 : ∀ M : Finset V, ¬ IsInducedL23 G M) :
    ∀ i j : Fin 7, ¬ (l23PairGraph F).Adj i j := by
  intro i j ⟨hij, hq2⟩
  exact hNoL23 (candH F i j) (isInducedL23_candH_of_q2 F hij hq2).1

open Classical in
/-- Orbits `u : Fin 42` belonging to a `|∩| = 1` `q₂`-pair sharing index `a : Fin 7`. -/
noncomputable def hubShareOneOrbits (F : InvolutionFrame G t) (a : Fin 7) : Finset (Fin 42) :=
  Finset.univ.filter fun u =>
    orbitTouch a u = true ∧
    orbitTouch a (orbitQ2Partner F u) = true ∧
    ¬ (orbitI u = orbitI (orbitQ2Partner F u) ∧ orbitJ u = orbitJ (orbitQ2Partner F u))

/-- Number `k_a` of `|∩| = 1` `q₂`-pairs sharing index `a : Fin 7`. -/
noncomputable def p2HubPairCount (F : InvolutionFrame G t) (a : Fin 7) : ℕ :=
  (hubShareOneOrbits F a).card / 2

/-- Total number `n₁ = ∑_{a : Fin 7} k_a` of `|∩| = 1` `q₂`-pairs across all `7` indices. -/
noncomputable def p2ShareOnePairCount (F : InvolutionFrame G t) : ℕ :=
  ∑ a : Fin 7, p2HubPairCount F a

/-- A `19v` `|∩| = 1` Triangle `Tri19(a, b, c)`: pairwise distinct `a, b, c : Fin 7` whose `6`
orbits on `{a, b}, {a, c}, {b, c}` are partitioned into `3` `|∩| = 1` `q₂`-pairs sharing
`a`, `b`, and `c` respectively. -/
def IsTri19At (F : InvolutionFrame G t) (a b c : Fin 7) (s_ab s_ac s_bc : Bool) : Prop :=
  a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
  IsOrbitQ2 F (orbitIdxUnord a b s_ab) (orbitIdxUnord a c s_ac) ∧
  IsOrbitQ2 F (orbitIdxUnord a b (!s_ab)) (orbitIdxUnord b c s_bc) ∧
  IsOrbitQ2 F (orbitIdxUnord a c (!s_ac)) (orbitIdxUnord b c (!s_bc))

private lemma even_card_fpf_invol_p2e {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α)
    (hmap : ∀ x ∈ S, f x ∈ S) (hinvol : ∀ x ∈ S, f (f x) = x) (hne : ∀ x ∈ S, f x ≠ x) :
    2 ∣ S.card := by
  classical
  let Orbs : Finset (Finset α) := S.image fun x => ({x, f x} : Finset α)
  have hfib : ∀ B ∈ Orbs, (S.filter fun x => ({x, f x} : Finset α) = B).card = 2 := by
    intro B hB
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hB
    have hEq : (S.filter fun y => ({y, f y} : Finset α) = {x, f x}) = {x, f x} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h⟩
        have hm : y ∈ ({x, f x} : Finset α) := h ▸ by simp
        simpa using hm
      · rintro (rfl | rfl)
        · exact ⟨hx, rfl⟩
        · exact ⟨hmap x hx, by rw [hinvol x hx, Finset.pair_comm]⟩
    rw [hEq, Finset.card_pair (hne x hx).symm]
  have hsum := Finset.card_eq_sum_card_fiberwise (s := S) (t := Orbs)
    (f := fun x => ({x, f x} : Finset α)) (fun x hx => Finset.mem_image_of_mem _ hx)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
  exact ⟨Orbs.card, by linarith⟩

lemma card_hubShareOneOrbits_eq_two_mul (F : InvolutionFrame G t) (a : Fin 7) :
    (hubShareOneOrbits F a).card = 2 * p2HubPairCount F a := by
  have heven : 2 ∣ (hubShareOneOrbits F a).card := by
    refine even_card_fpf_invol_p2e (hubShareOneOrbits F a) (orbitQ2Partner F) ?_
      (fun u _ => orbitQ2Partner_invol F u) (fun u _ => orbitQ2Partner_ne_self F u)
    intro u hu
    obtain ⟨hta, htv, hne⟩ := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, htv, ?_, ?_⟩
    · rw [orbitQ2Partner_invol]; exact hta
    · rw [orbitQ2Partner_invol]; exact fun ⟨h1, h2⟩ => hne ⟨h1.symm, h2.symm⟩
  obtain ⟨k, hk⟩ := heven
  unfold p2HubPairCount; rw [hk]; omega

lemma hubShareOneOrbits_pairwiseDisjoint (F : InvolutionFrame G t) :
    ((Finset.univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint (hubShareOneOrbits F) := by
  intro a₁ _ a₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  obtain ⟨h1u, h1v, hneij⟩ := (Finset.mem_filter.mp hu₁).2
  obtain ⟨h2u, h2v, _⟩ := (Finset.mem_filter.mp hu₂).2
  have hp1 := p2e_same_pair_of_two_touches hne h1u h2u
  have hp2 := p2e_same_pair_of_two_touches hne h1v h2v
  exact hneij (p2e_same_ij_of_pair_eq (hp1.trans hp2.symm))

end FrameDefs

end P2EmptyDefs

/-! ### Section 2: Theorem 1 (`k_a ≠ 5` & No `r = 5`-Cycle) -/

section Theorem1KaNeFive

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- **Theorem 1a (`p2_hub_five_pairs_forces_sixth` — Unconditional Promotion & Dichotomy):**
For **ANY** involution frame `F : InvolutionFrame G t` and **ANY** index `a : Fin 7`, if `P` is a
`q₂`-closed subset of `10` `a`-touching orbits (`5` `a`-sharing `q₂`-pairs) leaving two distinct
orbits `{u, v}` (`u, v ∉ P`, `orbitTouch a u = true`, `orbitTouch a v = true`), then:
1. `IsOrbitQ2 F u v` (`orbitQ2Partner F u = v`) is **unconditionally forced**;
2. If `orbitI u = orbitI v ∧ orbitJ u = orbitJ v` (isolated leaf `b`), then
   `(l23PairGraph F).Adj (orbitI u) (orbitJ u)` (forcing an induced `L₂(3)` on `{a, b}`);
3. Otherwise, if `P ⊆ hubShareOneOrbits F a`, then `p2HubPairCount F a = 6` (`k_a = 5 → 6`). -/
theorem p2_hub_five_pairs_forces_sixth (F : InvolutionFrame G t) {a : Fin 7}
    {P : Finset (Fin 42)} {u v : Fin 42}
    (hP_touch : ∀ w ∈ P, orbitTouch a w = true)
    (hP_closed : ∀ w ∈ P, ∃ w' ∈ P, IsOrbitQ2 F w w')
    (hP_card : P.card = 10)
    (hu_touch : orbitTouch a u = true) (hv_touch : orbitTouch a v = true)
    (huv : u ≠ v) (hu_notP : u ∉ P) (hv_notP : v ∉ P) :
    IsOrbitQ2 F u v ∧
    (orbitI u = orbitI v ∧ orbitJ u = orbitJ v → (l23PairGraph F).Adj (orbitI u) (orbitJ u)) ∧
    (P ⊆ hubShareOneOrbits F a → ¬ (orbitI u = orbitI v ∧ orbitJ u = orbitJ v) →
      p2HubPairCount F a = 6) := by
  let Aa : Finset (Fin 42) := Finset.univ.filter fun w => orbitTouch a w = true
  have hAa12 : Aa.card = 12 := p2e_orbitTouch_card a
  have hP_sub : P ⊆ Aa := fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_touch w hw⟩
  have huv_sub : ({u, v} : Finset (Fin 42)) ⊆ Aa := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_touch⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_touch⟩
  have hdisj : Disjoint P {u, v} := by
    rw [Finset.disjoint_right]; intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl; exact hu_notP; exact hv_notP
  have hAa_eq : Aa = P ∪ {u, v} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.union_subset hP_sub huv_sub) ?_).symm
    rw [Finset.card_union_of_disjoint hdisj, hP_card, Finset.card_pair huv, hAa12]
  -- `orbitQ_sum_cn F a u` gives `∑ w ∈ Aa, orbitQ F u w = 2`
  have hsum_cn : ∑ w ∈ Aa, orbitQ F u w = 2 := by
    have h := orbitQ_sum_cn F a u
    rw [ite_eq_left hu_touch, ← Finset.sum_filter] at h
    exact h
  -- Zero-Cross kills `orbitQ F u w = 0` for every `w ∈ P`
  have hP_zero : ∑ w ∈ P, orbitQ F u w = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    obtain ⟨w', hw', hq⟩ := hP_closed w hw
    have hu_ne_w : u ≠ w := fun h => hu_notP (h ▸ hw)
    have hu_ne_w' : u ≠ w' := fun h => hu_notP (h ▸ hw')
    have h0 := (p2_indexSharing_q2_zero_other_touching F (hP_touch w hw) (hP_touch w' hw') hq).2
      u hu_touch hu_ne_w hu_ne_w'
    rw [orbitQ, h0.1]; rfl
  rw [hAa_eq, Finset.sum_union hdisj, hP_zero, zero_add, Finset.sum_pair huv,
    orbitQ_self_eq_zero, zero_add] at hsum_cn
  have hq_nat : orbitQNat F u v = 2 := by
    unfold orbitQ at hsum_cn; exact_mod_cast hsum_cn
  have hq_uv : IsOrbitQ2 F u v := (isOrbitQ2_iff_orbitQNat_eq_two F u v).mpr hq_nat
  refine ⟨hq_uv, ?_, ?_⟩
  · rintro ⟨hi, hj⟩
    rcases p2e_orbit_eq_of_same_ij_ne huv hi hj with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
    · rw [hu0, hv1] at hq_uv
      exact (isOrbitQ2_same_opp_iff_l23PairGraph F (orbitI_ne_orbitJ u)).mp hq_uv
    · rw [hu1, hv0] at hq_uv
      exact (isOrbitQ2_same_opp_iff_l23PairGraph F (orbitI_ne_orbitJ u)).mp (isOrbitQ2_symm F hq_uv)
  · intro hP_hub hneij
    have hu_part : orbitQ2Partner F u = v := orbitQ2Partner_eq_of_isOrbitQ2 F hq_uv
    have hv_part : orbitQ2Partner F v = u := orbitQ2Partner_eq_of_isOrbitQ2 F (isOrbitQ2_symm F hq_uv)
    have hu_in : u ∈ hubShareOneOrbits F a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_touch, hu_part ▸ hv_touch, hu_part ▸ hneij⟩
    have hv_in : v ∈ hubShareOneOrbits F a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_touch, hv_part ▸ hu_touch,
        hv_part ▸ fun ⟨h1, h2⟩ => hneij ⟨h1.symm, h2.symm⟩⟩
    have hhub_eq : hubShareOneOrbits F a = Aa := by
      refine Finset.Subset.antisymm (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩) ?_
      rw [hAa_eq]
      refine Finset.union_subset hP_hub ?_
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl; exact hu_in; exact hv_in
    have h2k := card_hubShareOneOrbits_eq_two_mul F a
    rw [hhub_eq, hAa12] at h2k
    omega

/-- **Theorem 1b (`p2_empty_hubPairCount_ne_five_and_no_r5` — `k_a ≠ 5` & No `r = 5`-Cycle in `G_{L₂(3)} = ∅`):**
Whenever `G_{L₂(3)} = ∅` (`∀ i j, ¬ (l23PairGraph F).Adj i j`), for **EVERY** index `a : Fin 7`:
1. `p2HubPairCount F a ≤ 6` and `p2HubPairCount F a ≠ 5` (so `k_a ∈ {0, 1, 2, 3, 4, 6}`);
2. NO `B : Finset (Fin 7)` with `a ∉ B` and `B.card = 5` can have `q₂`-closed `touchPairOrbits a B`
   (simultaneously refuting both `C_5 ⊔ K_1` and `(C_2 ⊔ C_3) ⊔ K_1`);
3. In particular, NO `r = 5`-cycle `IsRCycleAt F a (by decide : 2 ≤ 5) b sOut` exists! -/
theorem p2_empty_hubPairCount_ne_five_and_no_r5 (F : InvolutionFrame G t)
    (hEmpty : ∀ i j : Fin 7, ¬ (l23PairGraph F).Adj i j) (a : Fin 7) :
    p2HubPairCount F a ≤ 6 ∧
    p2HubPairCount F a ≠ 5 ∧
    (∀ B : Finset (Fin 7), a ∉ B → B.card = 5 →
      ¬ (∀ u ∈ touchPairOrbits a B, ∃ v ∈ touchPairOrbits a B, IsOrbitQ2 F u v)) ∧
    (∀ (b : Fin 5 → Fin 7) (sOut : Fin 5 → Bool), ¬ IsRCycleAt F a (by decide : 2 ≤ 5) b sOut) := by
  let Aa : Finset (Fin 42) := Finset.univ.filter fun w => orbitTouch a w = true
  have hAa12 : Aa.card = 12 := p2e_orbitTouch_card a
  have hsub_Aa : hubShareOneOrbits F a ⊆ Aa := fun w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
  have hk_le6 : p2HubPairCount F a ≤ 6 := by
    have hle := Finset.card_le_card hsub_Aa
    rw [card_hubShareOneOrbits_eq_two_mul, hAa12] at hle
    omega
  have hk_ne5 : p2HubPairCount F a ≠ 5 := by
    intro hk5
    have hP10 : (hubShareOneOrbits F a).card = 10 := by
      rw [card_hubShareOneOrbits_eq_two_mul, hk5]
    have hdiff2 : (Aa \ hubShareOneOrbits F a).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub_Aa, hAa12, hP10]
    obtain ⟨u, v, huv, hEq⟩ := Finset.card_eq_two.mp hdiff2
    have hu_sd : u ∈ Aa \ hubShareOneOrbits F a := by rw [hEq]; simp
    have hv_sd : v ∈ Aa \ hubShareOneOrbits F a := by rw [hEq]; simp
    obtain ⟨huA, hu_notP⟩ := Finset.mem_sdiff.mp hu_sd
    obtain ⟨hvA, hv_notP⟩ := Finset.mem_sdiff.mp hv_sd
    have hP_closed : ∀ w ∈ hubShareOneOrbits F a, ∃ w' ∈ hubShareOneOrbits F a, IsOrbitQ2 F w w' := by
      intro w hw
      obtain ⟨h1, h2, hne⟩ := (Finset.mem_filter.mp hw).2
      refine ⟨orbitQ2Partner F w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, ?_, ?_⟩,
        orbitQ2Partner_spec F w⟩
      · rw [orbitQ2Partner_invol]; exact h1
      · rw [orbitQ2Partner_invol]; exact fun ⟨x, y⟩ => hne ⟨x.symm, y.symm⟩
    have hres := p2_hub_five_pairs_forces_sixth F
      (fun w hw => (Finset.mem_filter.mp hw).2.1) hP_closed hP10
      (Finset.mem_filter.mp huA).2 (Finset.mem_filter.mp hvA).2 huv hu_notP hv_notP
    by_cases hsame : orbitI u = orbitI v ∧ orbitJ u = orbitJ v
    · exact hEmpty _ _ (hres.2.1 hsame)
    · have hk6 := hres.2.2 (Finset.Subset.refl _) hsame
      omega
  have hno_B5 : ∀ B : Finset (Fin 7), a ∉ B → B.card = 5 →
      ¬ (∀ u ∈ touchPairOrbits a B, ∃ v ∈ touchPairOrbits a B, IsOrbitQ2 F u v) := by
    intro B haB hB5 hclosed
    have hB_sub : B ⊆ Finset.univ.erase a := fun p hp =>
      Finset.mem_erase.mpr ⟨fun h => haB (h ▸ hp), Finset.mem_univ _⟩
    have hdiff1 : ((Finset.univ.erase a) \ B).card = 1 := by
      rw [Finset.card_sdiff_of_subset hB_sub, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin, hB5]
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hdiff1
    have hb_sd : b ∈ (Finset.univ.erase a) \ B := by rw [hb_eq]; simp
    obtain ⟨hb_er, hb_notB⟩ := Finset.mem_sdiff.mp hb_sd
    have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
    let u0 := orbitIdxUnord a b false
    let u1 := orbitIdxUnord a b true
    have hu01 : u0 ≠ u1 := fun h => Bool.false_ne_true ((p2e_orbitIdxUnord_eq_iff hba.symm hba.symm false true).mp h).2
    have hu0_t : orbitTouch a u0 = true := (p2e_orbitTouch_orbitIdxUnord hba.symm false).mpr (Or.inl rfl)
    have hu1_t : orbitTouch a u1 = true := (p2e_orbitTouch_orbitIdxUnord hba.symm true).mpr (Or.inl rfl)
    have hnot_in_U : ∀ s : Bool, orbitIdxUnord a b s ∉ touchPairOrbits a B := by
      intro s hm
      have hpair := p2e_orbitIdxUnord_pair_eq hba.symm s
      rcases (Finset.mem_filter.mp hm).2.2 with hiB | hjB
      · have hmi : orbitI (orbitIdxUnord a b s) ∈ ({a, b} : Finset (Fin 7)) := by rw [← hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmi
        rcases hmi with h | h; exact haB (h ▸ hiB); exact hb_notB (h ▸ hiB)
      · have hmj : orbitJ (orbitIdxUnord a b s) ∈ ({a, b} : Finset (Fin 7)) := by rw [← hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmj
        rcases hmj with h | h; exact haB (h ▸ hjB); exact hb_notB (h ▸ hjB)
    have hU10 : (touchPairOrbits a B).card = 10 := by
      have h := (p2_q2Closed_at_index_mminus_kernel F haB hclosed).1
      rw [hB5] at h; exact h
    have hres := p2_hub_five_pairs_forces_sixth F
      (fun w hw => (Finset.mem_filter.mp hw).2.1) hclosed hU10
      hu0_t hu1_t hu01 (hnot_in_U false) (hnot_in_U true)
    have hsame_ij : orbitI u0 = orbitI u1 ∧ orbitJ u0 = orbitJ u1 :=
      p2e_same_ij_of_pair_eq ((p2e_orbitIdxUnord_pair_eq hba.symm false).trans
        (p2e_orbitIdxUnord_pair_eq hba.symm true).symm)
    exact hEmpty _ _ (hres.2.1 hsame_ij)
  have hno_r5 : ∀ (b : Fin 5 → Fin 7) (sOut : Fin 5 → Bool), ¬ IsRCycleAt F a (by decide : 2 ≤ 5) b sOut := by
    intro b sOut hcyc
    obtain ⟨hinj, hnea, hpair⟩ := hcyc
    let B : Finset (Fin 7) := Finset.univ.image b
    have haB : a ∉ B := fun hm => by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm; exact hnea k hk
    have hB5 : B.card = 5 := by
      dsimp only [B]; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    refine hno_B5 B haB hB5 fun u hu => ?_
    -- Extract `b k` and parity `s` from `u ∈ touchPairOrbits a B`
    rcases (Finset.mem_filter.mp hu).2 with ⟨hta, hB⟩
    have hmem_pair : ∃ p ∈ B, ∃ s : Bool, u = orbitIdxUnord a p s := by
      rcases (orbitTouch_iff a u).mp hta with hi | hj
      · rcases hB with hiB | hjB
        · exact (haB (hi ▸ hiB)).elim
        · exact ⟨orbitJ u, hjB, orbitSide u, by rw [← hi, p2e_orbitIdxUnord_orbitTable]⟩
      · rcases hB with hiB | hjB
        · exact ⟨orbitI u, hiB, orbitSide u, by rw [← hj, p2e_orbitIdxUnord_comm, p2e_orbitIdxUnord_orbitTable]⟩
        · exact (haB (hj ▸ hjB)).elim
    obtain ⟨p, hpB, s, rfl⟩ := hmem_pair
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hpB
    have hmem_U : ∀ (m : Fin 5) (sb : Bool), orbitIdxUnord a (b m) sb ∈ touchPairOrbits a B := by
      intro m sb
      have habm : a ≠ b m := (hnea m).symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (p2e_orbitTouch_orbitIdxUnord habm sb).mpr (Or.inl rfl), ?_⟩
      have htb : orbitTouch (b m) (orbitIdxUnord a (b m) sb) = true :=
        (p2e_orbitTouch_orbitIdxUnord habm sb).mpr (Or.inr rfl)
      have hmemB : ∀ x : Fin 7, b m = x → x ∈ B := fun x hx =>
        hx ▸ Finset.mem_image_of_mem b (Finset.mem_univ m)
      rcases (orbitTouch_iff (b m) _).mp htb with h | h
      · exact Or.inl (hmemB _ h.symm)
      · exact Or.inr (hmemB _ h.symm)
    by_cases hs : s = sOut k
    · subst hs
      let kn : Fin 5 := ⟨(k.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
      exact ⟨orbitIdxUnord a (b kn) (!(sOut kn)), hmem_U kn (!(sOut kn)), hpair k⟩
    · have hs_eq : s = !(sOut k) := by cases h1 : s <;> cases h2 : sOut k <;> simp_all
      subst hs_eq
      let kp : Fin 5 := ⟨(k.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
      have hkp_next : (⟨(kp.val + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = k := by
        fin_cases k <;> decide
      have hpk := hpair kp
      rw [hkp_next] at hpk
      exact ⟨orbitIdxUnord a (b kp) (sOut kp), hmem_U kp (sOut kp), isOrbitQ2_symm F hpk⟩
  exact ⟨hk_le6, hk_ne5, hno_B5, hno_r5⟩

end Theorem1KaNeFive

/-! ### Section 3: Theorem 2 (`19v` Triangle `M₋` Kernel & Twin-Leaf / Tri19-Vertex `k_b ≤ 3`) -/

section Theorem2Tri19AndTwinLeaf

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

private lemma p2e_vPlusAdjMul_0 (F : InvolutionFrame G t) (y : Fin 50 → ℤ) :
    F.vPlusAdjMul y 0 = 2 * ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ := by
  rw [InvolutionFrame.vPlusAdjMul, p2e_sum_fin50, Finset.mul_sum]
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

private lemma p2e_vPlusAdjMul_edge (F : InvolutionFrame G t) (y : Fin 50 → ℤ) (p : Fin 7) :
    F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ =
      2 * (y 0 + y ⟨p.val + 1, by omega⟩ +
        ∑ u : Fin 42, if orbitTouch p u then y ⟨u.val + 8, by omega⟩ else 0) := by
  rw [InvolutionFrame.vPlusAdjMul, p2e_sum_fin50]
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

private lemma p2e_vPlusAdjMul_orb (F : InvolutionFrame G t) (y : Fin 50 → ℤ) (u : Fin 42) :
    F.vPlusAdjMul y ⟨u.val + 8, by omega⟩ =
      2 * (y ⟨(orbitI u).val + 1, by omega⟩ + y ⟨(orbitJ u).val + 1, by omega⟩ +
        ∑ v : Fin 42, orbitQ F u v * y ⟨v.val + 8, by omega⟩) := by
  rw [InvolutionFrame.vPlusAdjMul, p2e_sum_fin50]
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

private lemma p2e_tri19_six_ne {a b c : Fin 7} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (s_ab s_ac s_bc : Bool) :
    let u1 := orbitIdxUnord a b s_ab
    let u2 := orbitIdxUnord a c s_ac
    let u3 := orbitIdxUnord a b (!s_ab)
    let u4 := orbitIdxUnord b c s_bc
    let u5 := orbitIdxUnord a c (!s_ac)
    let u6 := orbitIdxUnord b c (!s_bc)
    u1 ≠ u2 ∧ u1 ≠ u3 ∧ u1 ≠ u4 ∧ u1 ≠ u5 ∧ u1 ≠ u6 ∧
    u2 ≠ u3 ∧ u2 ≠ u4 ∧ u2 ≠ u5 ∧ u2 ≠ u6 ∧
    u3 ≠ u4 ∧ u3 ≠ u5 ∧ u3 ≠ u6 ∧
    u4 ≠ u5 ∧ u4 ≠ u6 ∧ u5 ≠ u6 := by
  have hac : a ≠ c := hca.symm
  have h12 : ({a, b} : Finset (Fin 7)) ≠ {a, c} := p2e_pair_ne_of_right hab.symm hbc
  have h14 : ({a, b} : Finset (Fin 7)) ≠ {b, c} := p2e_pair_ne_of_left hab hac
  have h24 : ({a, c} : Finset (Fin 7)) ≠ {b, c} := p2e_pair_ne_of_left hab hac
  exact ⟨
    p2e_orbitIdxUnord_ne_of_pair_ne hab hac s_ab s_ac h12,
    p2e_orbitIdxUnord_ne_not hab s_ab,
    p2e_orbitIdxUnord_ne_of_pair_ne hab hbc s_ab s_bc h14,
    p2e_orbitIdxUnord_ne_of_pair_ne hab hac s_ab (!s_ac) h12,
    p2e_orbitIdxUnord_ne_of_pair_ne hab hbc s_ab (!s_bc) h14,
    p2e_orbitIdxUnord_ne_of_pair_ne hac hab s_ac (!s_ab) h12.symm,
    p2e_orbitIdxUnord_ne_of_pair_ne hac hbc s_ac s_bc h24,
    p2e_orbitIdxUnord_ne_not hac s_ac,
    p2e_orbitIdxUnord_ne_of_pair_ne hac hbc s_ac (!s_bc) h24,
    p2e_orbitIdxUnord_ne_of_pair_ne hab hbc (!s_ab) s_bc h14,
    p2e_orbitIdxUnord_ne_of_pair_ne hab hac (!s_ab) (!s_ac) h12,
    p2e_orbitIdxUnord_ne_of_pair_ne hab hbc (!s_ab) (!s_bc) h14,
    p2e_orbitIdxUnord_ne_of_pair_ne hbc hac s_bc (!s_ac) h24.symm,
    p2e_orbitIdxUnord_ne_not hbc s_bc,
    p2e_orbitIdxUnord_ne_of_pair_ne hac hbc (!s_ac) (!s_bc) h24⟩

private lemma tri19Orbits_eq_six {a b c : Fin 7} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (s_ab s_ac s_bc : Bool) :
    tri19Orbits a b c =
      {orbitIdxUnord a b s_ab, orbitIdxUnord a c s_ac,
       orbitIdxUnord a b (!s_ab), orbitIdxUnord b c s_bc,
       orbitIdxUnord a c (!s_ac), orbitIdxUnord b c (!s_bc)} ∧
    (tri19Orbits a b c).card = 6 ∧
    (∀ p : Fin 7, ((tri19Orbits a b c).filter fun u => orbitTouch p u = true).card =
      if p ∈ ({a, b, c} : Finset (Fin 7)) then 4 else 0) := by
  let u1 := orbitIdxUnord a b s_ab
  let u2 := orbitIdxUnord a c s_ac
  let u3 := orbitIdxUnord a b (!s_ab)
  let u4 := orbitIdxUnord b c s_bc
  let u5 := orbitIdxUnord a c (!s_ac)
  let u6 := orbitIdxUnord b c (!s_bc)
  have h6 := p2e_tri19_six_ne hab hbc hca s_ab s_ac s_bc
  have hbool : ∀ x y : Bool, x = y ∨ x = !y := by decide
  have hmem_tri : ∀ {x y : Fin 7}, x ≠ y → x ∈ ({a, b, c} : Finset (Fin 7)) →
      y ∈ ({a, b, c} : Finset (Fin 7)) → ∀ s : Bool, orbitIdxUnord x y s ∈ tri19Orbits a b c := by
    intro x y hxy hx hy s
    have hp := p2e_orbitIdxUnord_pair_eq hxy s
    have hsub : ({orbitI (orbitIdxUnord x y s), orbitJ (orbitIdxUnord x y s)} : Finset (Fin 7)) ⊆ {a, b, c} := by
      rw [hp]; intro p hp'; simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
      rcases hp' with rfl | rfl; exact hx; exact hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (by simp), hsub (by simp)⟩
  have hU_eq : tri19Orbits a b c = {u1, u2, u3, u4, u5, u6} := by
    ext u
    constructor
    · intro hu
      obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp hu).2
      have hne := orbitI_ne_orbitJ u
      have ht := p2e_orbitIdxUnord_orbitTable u
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj ⊢
      rcases hi with h1 | h1 | h1 <;> rcases hj with h2 | h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · rcases hbool (orbitSide u) s_ab with hs | hs
        · exact Or.inl (by rw [← ht, h1, h2, hs])
        · exact Or.inr (Or.inr (Or.inl (by rw [← ht, h1, h2, hs])))
      · rcases hbool (orbitSide u) s_ac with hs | hs
        · exact Or.inr (Or.inl (by rw [← ht, h1, h2, hs]))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← ht, h1, h2, hs])))))
      · rcases hbool (orbitSide u) s_ab with hs | hs
        · exact Or.inl (by rw [← ht, h1, h2, hs, p2e_orbitIdxUnord_comm])
        · exact Or.inr (Or.inr (Or.inl (by rw [← ht, h1, h2, hs, p2e_orbitIdxUnord_comm])))
      · exact (hne (h1.trans h2.symm)).elim
      · rcases hbool (orbitSide u) s_bc with hs | hs
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← ht, h1, h2, hs]))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [← ht, h1, h2, hs])))))
      · rcases hbool (orbitSide u) s_ac with hs | hs
        · exact Or.inr (Or.inl (by rw [← ht, h1, h2, hs, p2e_orbitIdxUnord_comm]))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← ht, h1, h2, hs, p2e_orbitIdxUnord_comm])))))
      · rcases hbool (orbitSide u) s_bc with hs | hs
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← ht, h1, h2, hs, p2e_orbitIdxUnord_comm]))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [← ht, h1, h2, hs, p2e_orbitIdxUnord_comm])))))
      · exact (hne (h1.trans h2.symm)).elim
    · intro hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem_tri hab (by simp) (by simp) s_ab
      · exact hmem_tri hca.symm (by simp) (by simp) s_ac
      · exact hmem_tri hab (by simp) (by simp) (!s_ab)
      · exact hmem_tri hbc (by simp) (by simp) s_bc
      · exact hmem_tri hca.symm (by simp) (by simp) (!s_ac)
      · exact hmem_tri hbc (by simp) (by simp) (!s_bc)
  have hU6 : (tri19Orbits a b c).card = 6 := by
    rw [hU_eq]
    dsimp only [u1, u2, u3, u4, u5, u6]
    rw [Finset.card_insert_of_notMem (by simp [h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1]),
      Finset.card_insert_of_notMem (by simp [h6.2.2.2.2.2.1, h6.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.2.2.1]),
      Finset.card_insert_of_notMem (by simp [h6.2.2.2.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.2.2.2.2.2.1]),
      Finset.card_insert_of_notMem (by simp [h6.2.2.2.2.2.2.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.2.2.2.2.2.2.2.1]),
      Finset.card_pair h6.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hU_touch : ∀ p : Fin 7, ((tri19Orbits a b c).filter fun u => orbitTouch p u = true).card =
      if p ∈ ({a, b, c} : Finset (Fin 7)) then 4 else 0 := by
    intro p
    rw [Finset.card_filter, hU_eq]
    dsimp only [u1, u2, u3, u4, u5, u6]
    rw [Finset.sum_insert (by simp [h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1]),
      Finset.sum_insert (by simp [h6.2.2.2.2.2.1, h6.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.2.2.1]),
      Finset.sum_insert (by simp [h6.2.2.2.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.2.2.2.2.2.1]),
      Finset.sum_insert (by simp [h6.2.2.2.2.2.2.2.2.2.2.2.2.1, h6.2.2.2.2.2.2.2.2.2.2.2.2.2.1]),
      Finset.sum_pair h6.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    simp only [p2e_orbitTouch_orbitIdxUnord hab, p2e_orbitTouch_orbitIdxUnord hca.symm,
      p2e_orbitTouch_orbitIdxUnord hbc, Finset.mem_insert, Finset.mem_singleton]
    by_cases hpa : p = a
    · subst hpa; simp [hab, hca.symm]
    · by_cases hpb : p = b
      · subst hpb; simp [hab.symm, hbc]
      · by_cases hpc : p = c
        · subst hpc; simp [hca, hbc.symm]
        · simp [hpa, hpb, hpc]
  exact ⟨hU_eq, hU6, hU_touch⟩

private lemma tri19Vec50_0 (a b c : Fin 7) : tri19Vec50 a b c 0 = 3 := by
  have hs : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  simp [tri19Vec50, hs]

private lemma tri19Vec50_edge (a b c p : Fin 7) :
    tri19Vec50 a b c ⟨p.val + 1, by omega⟩ =
      if p ∈ ({a, b, c} : Finset (Fin 7)) then 2 else 0 := by
  have hs : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
  simp [tri19Vec50, hs]

private lemma tri19Vec50_orb (a b c : Fin 7) (u : Fin 42) :
    tri19Vec50 a b c ⟨u.val + 8, by omega⟩ =
      if u ∈ tri19Orbits a b c then 1 else 0 := by
  have hs : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
  simp [tri19Vec50, hs]

/-- **Theorem 2a (`p2_tri19_mminus_kernel` — `19v` `|∩| = 1` Triangle `M₋` Kernel):**
For **ANY** involution frame `F : InvolutionFrame G t` and **ANY** `19v` Triangle
`IsTri19At F a b c s_ab s_ac s_bc` (`U := tri19Orbits a b c`, `y := tri19Vec50 a b c`):
1. `U.card = 6`, `p2LinearSum y = 27`, `F.vPlusMMinusQuad y = 0`, and all `50` rows
   `F.vPlusMMinusRow y x = 0` vanish globally;
2. All `3` free internal cross-pairs vanish (`orbitQNat = 0`, `orbitSame = 0`, `orbitOpp = 0`):
   - at `a`: `(orbitIdxUnord a b (!s_ab), orbitIdxUnord a c (!s_ac))`
   - at `b`: `(orbitIdxUnord a b s_ab, orbitIdxUnord b c (!s_bc))`
   - at `c`: `(orbitIdxUnord a c s_ac, orbitIdxUnord b c s_bc)`;
3. Every outside orbit `w ∉ U` (`36` orbits) satisfies
   `∑ u ∈ U, orbitQNat F w u = 3 - 2 * (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ {a, b, c}).card`
   (exact `1` on all `24` mixed orbits, exact `3` on all `12` disjoint orbits). -/
theorem p2_tri19_mminus_kernel (F : InvolutionFrame G t) {a b c : Fin 7} {s_ab s_ac s_bc : Bool}
    (htri : IsTri19At F a b c s_ab s_ac s_bc) :
    let U := tri19Orbits a b c
    let y := tri19Vec50 a b c
    U.card = 6 ∧
    p2LinearSum y = 27 ∧
    F.vPlusMMinusQuad y = 0 ∧
    (∀ x : Fin 50, F.vPlusMMinusRow y x = 0) ∧
    orbitQNat F (orbitIdxUnord a b (!s_ab)) (orbitIdxUnord a c (!s_ac)) = 0 ∧
    orbitQNat F (orbitIdxUnord a b s_ab) (orbitIdxUnord b c (!s_bc)) = 0 ∧
    orbitQNat F (orbitIdxUnord a c s_ac) (orbitIdxUnord b c s_bc) = 0 ∧
    (∀ w : Fin 42, w ∉ U →
      2 * (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ ({a, b, c} : Finset (Fin 7))).card ≤ 3 ∧
      ∑ u ∈ U, orbitQNat F w u =
        3 - 2 * (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ ({a, b, c} : Finset (Fin 7))).card) := by
  intro U y
  obtain ⟨hab, hbc, hca, hq_a, hq_b, hq_c⟩ := htri
  obtain ⟨hU_eq, hU6, hU_touch⟩ := tri19Orbits_eq_six hab hbc hca s_ab s_ac s_bc
  let T : Finset (Fin 7) := {a, b, c}
  have hT3 : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]; simp [hab, hca.symm]
  let u1 := orbitIdxUnord a b s_ab
  let u2 := orbitIdxUnord a c s_ac
  let u3 := orbitIdxUnord a b (!s_ab)
  let u4 := orbitIdxUnord b c s_bc
  let u5 := orbitIdxUnord a c (!s_ac)
  let u6 := orbitIdxUnord b c (!s_bc)
  have h6_ne : u1 ≠ u2 ∧ u1 ≠ u3 ∧ u1 ≠ u4 ∧ u1 ≠ u5 ∧ u1 ≠ u6 ∧
      u2 ≠ u3 ∧ u2 ≠ u4 ∧ u2 ≠ u5 ∧ u2 ≠ u6 ∧
      u3 ≠ u4 ∧ u3 ≠ u5 ∧ u3 ≠ u6 ∧
      u4 ≠ u5 ∧ u4 ≠ u6 ∧ u5 ≠ u6 :=
    p2e_tri19_six_ne hab hbc hca s_ab s_ac s_bc
  have ht_a : orbitTouch a u1 = true ∧ orbitTouch a u2 = true ∧ orbitTouch a u3 = true ∧ orbitTouch a u5 = true :=
    ⟨(p2e_orbitTouch_orbitIdxUnord hab s_ab).mpr (Or.inl rfl),
     (p2e_orbitTouch_orbitIdxUnord hca.symm s_ac).mpr (Or.inl rfl),
     (p2e_orbitTouch_orbitIdxUnord hab (!s_ab)).mpr (Or.inl rfl),
     (p2e_orbitTouch_orbitIdxUnord hca.symm (!s_ac)).mpr (Or.inl rfl)⟩
  have ht_b : orbitTouch b u3 = true ∧ orbitTouch b u4 = true ∧ orbitTouch b u1 = true ∧ orbitTouch b u6 = true :=
    ⟨(p2e_orbitTouch_orbitIdxUnord hab (!s_ab)).mpr (Or.inr rfl),
     (p2e_orbitTouch_orbitIdxUnord hbc s_bc).mpr (Or.inl rfl),
     (p2e_orbitTouch_orbitIdxUnord hab s_ab).mpr (Or.inr rfl),
     (p2e_orbitTouch_orbitIdxUnord hbc (!s_bc)).mpr (Or.inl rfl)⟩
  have ht_c : orbitTouch c u5 = true ∧ orbitTouch c u6 = true ∧ orbitTouch c u2 = true ∧ orbitTouch c u4 = true :=
    ⟨(p2e_orbitTouch_orbitIdxUnord hca.symm (!s_ac)).mpr (Or.inr rfl),
     (p2e_orbitTouch_orbitIdxUnord hbc (!s_bc)).mpr (Or.inr rfl),
     (p2e_orbitTouch_orbitIdxUnord hca.symm s_ac).mpr (Or.inr rfl),
     (p2e_orbitTouch_orbitIdxUnord hbc s_bc).mpr (Or.inr rfl)⟩
  -- `3` `q₂` pairs (`Q = 2`)
  have hQ12 : orbitQ F u1 u2 = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u1 u2).mp hq_a]; norm_num
  have hQ34 : orbitQ F u3 u4 = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u3 u4).mp hq_b]; norm_num
  have hQ56 : orbitQ F u5 u6 = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u5 u6).mp hq_c]; norm_num
  -- `9` Zero-Cross pairs (`Q = 0`)
  have hza := (p2_indexSharing_q2_zero_other_touching F ht_a.1 ht_a.2.1 hq_a).2
  have hzb := (p2_indexSharing_q2_zero_other_touching F ht_b.1 ht_b.2.1 hq_b).2
  have hzc := (p2_indexSharing_q2_zero_other_touching F ht_c.1 ht_c.2.1 hq_c).2
  have hQ13 : orbitQ F u1 u3 = 0 := by rw [orbitQ, orbitQNat_symm, (hza u3 ht_a.2.2.1 h6_ne.2.1.symm h6_ne.2.2.2.2.2.1.symm).1]; rfl
  have hQ15 : orbitQ F u1 u5 = 0 := by rw [orbitQ, orbitQNat_symm, (hza u5 ht_a.2.2.2 h6_ne.2.2.2.1.symm h6_ne.2.2.2.2.2.2.2.1.symm).1]; rfl
  have hQ23 : orbitQ F u2 u3 = 0 := by rw [orbitQ, orbitQNat_symm, (hza u3 ht_a.2.2.1 h6_ne.2.1.symm h6_ne.2.2.2.2.2.1.symm).2.1]; rfl
  have hQ25 : orbitQ F u2 u5 = 0 := by rw [orbitQ, orbitQNat_symm, (hza u5 ht_a.2.2.2 h6_ne.2.2.2.1.symm h6_ne.2.2.2.2.2.2.2.1.symm).2.1]; rfl
  have hQ14 : orbitQ F u1 u4 = 0 := by rw [orbitQ, (hzb u1 ht_b.2.2.1 h6_ne.2.1 h6_ne.2.2.1).2.1]; rfl
  have hQ36 : orbitQ F u3 u6 = 0 := by rw [orbitQ, orbitQNat_symm, (hzb u6 ht_b.2.2.2 h6_ne.2.2.2.2.2.2.2.2.2.2.2.1.symm h6_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm).1]; rfl
  have hQ46 : orbitQ F u4 u6 = 0 := by rw [orbitQ, orbitQNat_symm, (hzb u6 ht_b.2.2.2 h6_ne.2.2.2.2.2.2.2.2.2.2.2.1.symm h6_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm).2.1]; rfl
  have hQ26 : orbitQ F u2 u6 = 0 := by rw [orbitQ, (hzc u2 ht_c.2.2.1 h6_ne.2.2.2.2.2.2.2.1 h6_ne.2.2.2.2.2.2.2.2.1).2.1]; rfl
  have hQ45 : orbitQ F u4 u5 = 0 := by rw [orbitQ, (hzc u4 ht_c.2.2.2 h6_ne.2.2.2.2.2.2.2.2.2.2.2.2.1 h6_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1]; rfl
  -- Linear sum, Gram norm, and `A_+ y`
  have hsum_T : ∀ k : ℤ, (∑ p : Fin 7, if p ∈ T then k else 0) = 3 * k := fun k => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hflt : (Finset.univ : Finset (Fin 7)).filter (fun p => p ∈ T) = T := by ext p; simp
    rw [hflt, hT3]; norm_num
  have hsum_edge : ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ = 6 := by
    simp_rw [y, tri19Vec50_edge]; exact hsum_T 2
  have hsum_orb : ∑ u : Fin 42, y ⟨u.val + 8, by omega⟩ = 6 := by
    simp_rw [y, tri19Vec50_orb, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hflt : (Finset.univ : Finset (Fin 42)).filter (fun u => u ∈ U) = U := by ext u; simp
    rw [hflt, hU6]; norm_num
  have hlin : p2LinearSum y = 27 := by
    rw [p2LinearSum, p2e_sum_fin50]
    have h0 : p2Weight 0 * y 0 = 3 := by simp [p2Weight, y, tri19Vec50_0]
    have h1 : ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ =
        2 * ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by simp [p2Weight]
    have h2 : ∑ u : Fin 42, p2Weight ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩ =
        2 * ∑ u : Fin 42, y ⟨u.val + 8, by omega⟩ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by simp [p2Weight]
    rw [h0, h1, h2, hsum_edge, hsum_orb]; norm_num
  have hgram : p2GramQuad y = 45 := by
    rw [p2GramQuad, p2e_sum_fin50]
    have h0 : p2Weight 0 * (y 0 * y 0) = 9 := by simp [p2Weight, y, tri19Vec50_0]
    have h1 : ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ * (y ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩) =
        2 * ∑ p : Fin 7, if p ∈ T then (4 : ℤ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hwt : p2Weight ⟨p.val + 1, by omega⟩ = 2 := by simp [p2Weight]
      rw [hwt]; dsimp only [y]; rw [tri19Vec50_edge]; dsimp only [T]; split_ifs <;> norm_num
    have h2 : ∑ u : Fin 42, p2Weight ⟨u.val + 8, by omega⟩ * (y ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩) =
        2 * ∑ u : Fin 42, y ⟨u.val + 8, by omega⟩ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hsq : y ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩ = y ⟨u.val + 8, by omega⟩ := by
        dsimp only [y]; rw [tri19Vec50_orb]; split_ifs <;> norm_num
      simp [p2Weight, hsq]
    rw [h0, h1, hsum_T 4, h2, hsum_orb]; norm_num
  have ha0 : F.vPlusAdjMul y 0 = 12 := by
    rw [p2e_vPlusAdjMul_0, hsum_edge]; norm_num
  have ha_edge : ∀ p : Fin 7, F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ =
      if p ∈ T then 18 else 6 := by
    intro p
    rw [p2e_vPlusAdjMul_edge, show y 0 = 3 from tri19Vec50_0 a b c,
      show y ⟨p.val + 1, by omega⟩ = if p ∈ T then 2 else 0 from tri19Vec50_edge a b c p]
    have ht : (∑ u : Fin 42, if orbitTouch p u then y ⟨u.val + 8, by omega⟩ else 0) =
        if p ∈ T then 4 else 0 := by
      have hpt : ∀ u : Fin 42,
          (if orbitTouch p u then y ⟨u.val + 8, by omega⟩ else 0) =
            if u ∈ U.filter (fun u => orbitTouch p u = true) then (1 : ℤ) else 0 := fun u => by
        simp only [y, tri19Vec50_orb, Finset.mem_filter]
        by_cases h1 : orbitTouch p u = true <;> by_cases h2 : u ∈ U <;> simp [U, h1, h2]
      simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hflt : Finset.univ.filter (fun u => u ∈ U.filter (fun u => orbitTouch p u = true)) =
          U.filter (fun u => orbitTouch p u = true) := by ext u; simp
      rw [hflt, hU_touch p]
      split_ifs <;> norm_num
    rw [ht]; split_ifs <;> norm_num
  have ha_orb_gen : ∀ w : Fin 42, F.vPlusAdjMul y ⟨w.val + 8, by omega⟩ =
      2 * (2 * ((({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ T).card : ℤ) + ∑ u ∈ U, orbitQ F w u) := by
    intro w
    rw [p2e_vPlusAdjMul_orb,
      show y ⟨(orbitI w).val + 1, by omega⟩ = if orbitI w ∈ T then 2 else 0 from tri19Vec50_edge a b c _,
      show y ⟨(orbitJ w).val + 1, by omega⟩ = if orbitJ w ∈ T then 2 else 0 from tri19Vec50_edge a b c _,
      p2e_pair_inter_card_eq T w]
    have hqsum : ∑ u : Fin 42, orbitQ F w u * y ⟨u.val + 8, by omega⟩ = ∑ u ∈ U, orbitQ F w u := by
      simp_rw [y, tri19Vec50_orb, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      congr 1; ext u; simp [U]
    rw [hqsum]
    by_cases hi : orbitI w ∈ T <;> by_cases hj : orbitJ w ∈ T <;> simp [hi, hj]
  -- Evaluate `∑_{u ∈ U} ∑_{v ∈ U} Q(u, v) = 12 + 2 * (Q(u3, u5) + Q(u1, u6) + Q(u2, u4))`
  have hsum_U_fn : ∀ f : Fin 42 → ℤ,
      ∑ u ∈ U, f u = f u1 + f u2 + f u3 + f u4 + f u5 + f u6 := fun f => by
    have hU' : U = {u1, u2, u3, u4, u5, u6} := hU_eq
    rw [hU',
      Finset.sum_insert (by simp [h6_ne.1, h6_ne.2.1, h6_ne.2.2.1, h6_ne.2.2.2.1, h6_ne.2.2.2.2.1]),
      Finset.sum_insert (by simp [h6_ne.2.2.2.2.2.1, h6_ne.2.2.2.2.2.2.1, h6_ne.2.2.2.2.2.2.2.1, h6_ne.2.2.2.2.2.2.2.2.1]),
      Finset.sum_insert (by simp [h6_ne.2.2.2.2.2.2.2.2.2.1, h6_ne.2.2.2.2.2.2.2.2.2.2.1, h6_ne.2.2.2.2.2.2.2.2.2.2.2.1]),
      Finset.sum_insert (by simp [h6_ne.2.2.2.2.2.2.2.2.2.2.2.2.1, h6_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.1]),
      Finset.sum_pair h6_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    ring
  have hQ_internal : ∑ u ∈ U, ∑ v ∈ U, orbitQ F u v =
      12 + 2 * (orbitQ F u3 u5 + orbitQ F u1 u6 + orbitQ F u2 u4) := by
    rw [hsum_U_fn]
    simp_rw [hsum_U_fn, orbitQ_self_eq_zero,
      hQ12, hQ34, hQ56, hQ13, hQ15, hQ23, hQ25, hQ14, hQ36, hQ46, hQ26, hQ45,
      orbitQ_symm F u2 u1, hQ12, orbitQ_symm F u4 u3, hQ34, orbitQ_symm F u6 u5, hQ56,
      orbitQ_symm F u3 u1, hQ13, orbitQ_symm F u5 u1, hQ15,
      orbitQ_symm F u3 u2, hQ23, orbitQ_symm F u5 u2, hQ25,
      orbitQ_symm F u4 u1, hQ14, orbitQ_symm F u6 u3, hQ36, orbitQ_symm F u6 u4, hQ46,
      orbitQ_symm F u6 u2, hQ26, orbitQ_symm F u5 u4, hQ45,
      orbitQ_symm F u5 u3, orbitQ_symm F u6 u1, orbitQ_symm F u4 u2]
    ring
  have hquad : F.vPlusAdjQuad y = 216 + 4 * (orbitQ F u3 u5 + orbitQ F u1 u6 + orbitQ F u2 u4) := by
    rw [InvolutionFrame.vPlusAdjQuad, p2e_sum_fin50, show y 0 = 3 from tri19Vec50_0 a b c, ha0]
    have h1 : ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ * F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ = 108 := by
      have hpt : ∀ p : Fin 7, y ⟨p.val + 1, by omega⟩ * F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ =
          if p ∈ T then 36 else 0 := fun p => by
        rw [show y ⟨p.val + 1, by omega⟩ = if p ∈ T then 2 else 0 from tri19Vec50_edge a b c p, ha_edge p]
        split_ifs <;> norm_num
      simp_rw [hpt]; rw [hsum_T 36]; norm_num
    have h2 : ∑ u : Fin 42, y ⟨u.val + 8, by omega⟩ * F.vPlusAdjMul y ⟨u.val + 8, by omega⟩ =
        72 + 4 * (orbitQ F u3 u5 + orbitQ F u1 u6 + orbitQ F u2 u4) := by
      have hpt : ∀ u : Fin 42, y ⟨u.val + 8, by omega⟩ * F.vPlusAdjMul y ⟨u.val + 8, by omega⟩ =
          if u ∈ U then F.vPlusAdjMul y ⟨u.val + 8, by omega⟩ else 0 := fun u => by
        rw [show y ⟨u.val + 8, by omega⟩ = if u ∈ U then 1 else 0 from tri19Vec50_orb a b c u]
        split_ifs <;> ring
      simp_rw [hpt, ← Finset.sum_filter]
      have hflt : (Finset.univ : Finset (Fin 42)).filter (fun u => u ∈ U) = U := by ext u; simp
      rw [hflt]
      have hin : ∀ u ∈ U, F.vPlusAdjMul y ⟨u.val + 8, by omega⟩ = 8 + 2 * ∑ v ∈ U, orbitQ F u v := by
        intro u hu
        rw [ha_orb_gen u, p2e_pair_inter_card_eq T u]
        obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp hu).2
        simp [T, hi, hj]; ring
      rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        hU6, ← Finset.mul_sum, hQ_internal]
      ring
    rw [h1, h2]; ring
  have hpsd := (p2_vplus_mminus_psd_and_kernel_lift F y).1
  have hm_eq : F.vPlusMMinusQuad y = -36 * (orbitQ F u3 u5 + orbitQ F u1 u6 + orbitQ F u2 u4) := by
    rw [InvolutionFrame.vPlusMMinusQuad, hgram, hquad, hlin]; ring
  have hq35_nn : 0 ≤ orbitQ F u3 u5 := Nat.cast_nonneg _
  have hq16_nn : 0 ≤ orbitQ F u1 u6 := Nat.cast_nonneg _
  have hq24_nn : 0 ≤ orbitQ F u2 u4 := Nat.cast_nonneg _
  have hq35_0 : orbitQNat F u3 u5 = 0 := by
    have : orbitQ F u3 u5 = 0 := by linarith
    unfold orbitQ at this; exact_mod_cast this
  have hq16_0 : orbitQNat F u1 u6 = 0 := by
    have : orbitQ F u1 u6 = 0 := by linarith
    unfold orbitQ at this; exact_mod_cast this
  have hq24_0 : orbitQNat F u2 u4 = 0 := by
    have : orbitQ F u2 u4 = 0 := by linarith
    unfold orbitQ at this; exact_mod_cast this
  have hm0 : F.vPlusMMinusQuad y = 0 := by
    rw [hm_eq, show orbitQ F u3 u5 = 0 from by simp [orbitQ, hq35_0],
      show orbitQ F u1 u6 = 0 from by simp [orbitQ, hq16_0],
      show orbitQ F u2 u4 = 0 from by simp [orbitQ, hq24_0]]
    norm_num
  have hrows : ∀ x : Fin 50, F.vPlusMMinusRow y x = 0 :=
    (p2_vplus_mminus_psd_and_kernel_lift F y).2.2.mp hm0
  refine ⟨hU6, hlin, hm0, hrows, hq35_0, hq16_0, hq24_0, fun w hw => ?_⟩
  have hrow := hrows ⟨w.val + 8, by omega⟩
  rw [InvolutionFrame.vPlusMMinusRow, hlin, ha_orb_gen w] at hrow
  have hyw : y ⟨w.val + 8, by omega⟩ = 0 := by
    dsimp only [y]; rw [tri19Vec50_orb, ite_eq_right hw]
  have hwt : p2Weight ⟨w.val + 8, by omega⟩ = 2 := by simp [p2Weight]
  rw [hyw, hwt] at hrow
  have hcast : ∑ u ∈ U, orbitQ F w u = ((∑ u ∈ U, orbitQNat F w u : ℕ) : ℤ) := by
    simp [orbitQ, Nat.cast_sum]
  rw [hcast] at hrow
  have hnat : (∑ u ∈ U, orbitQNat F w u) +
      2 * (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ T).card = 3 := by
    have hz : ((∑ u ∈ U, orbitQNat F w u : ℕ) : ℤ) +
        2 * ((({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ T).card : ℤ) = 3 := by linarith
    exact_mod_cast hz
  dsimp only [T] at hnat
  exact ⟨by omega, by omega⟩

/-- Unified `4 ≤ 10 - 2 k_b` engine: if `u₁ ≠ u₂` are two `b`-touching orbits with `Q(u₁, u₂) = 0`,
neither lies in `hubShareOneOrbits F b`, and every remaining `b`-touching orbit outside
`hubShareOneOrbits F b ∪ {u₁, u₂}` has `Q(w, u₁) + Q(w, u₂) ≤ 1`, then `p2HubPairCount F b ≤ 3`. -/
private lemma p2_two_zero_orbits_hubPairCount_le_three (F : InvolutionFrame G t) {b : Fin 7}
    {u₁ u₂ : Fin 42} (hu12 : u₁ ≠ u₂)
    (ht1 : orbitTouch b u₁ = true) (ht2 : orbitTouch b u₂ = true)
    (hq0 : orbitQNat F u₁ u₂ = 0)
    (hn1 : u₁ ∉ hubShareOneOrbits F b) (hn2 : u₂ ∉ hubShareOneOrbits F b)
    (hbound : ∀ w : Fin 42, orbitTouch b w = true → w ∉ hubShareOneOrbits F b →
      w ≠ u₁ → w ≠ u₂ → orbitQNat F w u₁ + orbitQNat F w u₂ ≤ 1) :
    p2HubPairCount F b ≤ 3 := by
  let Ab : Finset (Fin 42) := Finset.univ.filter fun w => orbitTouch b w = true
  let Pb : Finset (Fin 42) := hubShareOneOrbits F b
  let Rb : Finset (Fin 42) := Ab \ (Pb ∪ {u₁, u₂})
  have hAb12 : Ab.card = 12 := p2e_orbitTouch_card b
  have hPb_sub : Pb ⊆ Ab := fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
  have hu_sub : ({u₁, u₂} : Finset (Fin 42)) ⊆ Ab := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2⟩
  have hdisj_Pu : Disjoint Pb {u₁, u₂} := by
    rw [Finset.disjoint_right]; intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl; exact hn1; exact hn2
  have hsub_all : Pb ∪ {u₁, u₂} ⊆ Ab := Finset.union_subset hPb_sub hu_sub
  have hRb_card : Rb.card + (Pb.card + 2) = 12 := by
    have h := Finset.card_sdiff_add_card_eq_card hsub_all
    rw [Finset.card_union_of_disjoint hdisj_Pu, Finset.card_pair hu12, hAb12] at h
    exact h
  -- Every `w ∈ Pb` has `Q(w, u₁) = Q(w, u₂) = 0` by Zero-Cross at `b`
  have hPb_zero : ∀ w ∈ Pb, orbitQNat F u₁ w = 0 ∧ orbitQNat F u₂ w = 0 := by
    intro w hw
    obtain ⟨hwb, hvb, _⟩ := (Finset.mem_filter.mp hw).2
    let v := orbitQ2Partner F w
    have hq := orbitQ2Partner_spec F w
    have hv_in : v ∈ Pb := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb, ?_, ?_⟩
      · rw [orbitQ2Partner_invol]; exact hwb
      · rw [orbitQ2Partner_invol]
        have hne := (Finset.mem_filter.mp hw).2.2.2
        exact fun ⟨x, y⟩ => hne ⟨x.symm, y.symm⟩
    have hzc := (p2_indexSharing_q2_zero_other_touching F hwb hvb hq).2
    have h1 := (hzc u₁ ht1 (fun h => hn1 (h ▸ hw)) (fun h => hn1 (h ▸ hv_in))).1
    have h2 := (hzc u₂ ht2 (fun h => hn2 (h ▸ hw)) (fun h => hn2 (h ▸ hv_in))).1
    exact ⟨orbitQNat_symm F u₁ w ▸ h1, orbitQNat_symm F u₂ w ▸ h2⟩
  -- For `i ∈ {1, 2}`, `∑ w ∈ Rb, Q(w, u_i) = 2`
  have hsum_Rb : ∀ u : Fin 42, u ∈ ({u₁, u₂} : Finset (Fin 42)) →
      ∑ w ∈ Rb, orbitQNat F w u = 2 := by
    intro u hu
    have ht_u : orbitTouch b u = true := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl; exact ht1; exact ht2
    have hcn : ∑ w ∈ Ab, orbitQNat F u w = 2 := by
      have h := orbitQ_sum_cn F b u
      rw [ite_eq_left ht_u, ← Finset.sum_filter] at h
      have hcast : ∑ w ∈ Ab, orbitQ F u w = ((∑ w ∈ Ab, orbitQNat F u w : ℕ) : ℤ) := by
        simp [orbitQ, Nat.cast_sum]
      rw [hcast] at h; exact_mod_cast h
    have hAb_split : Ab = Rb ∪ (Pb ∪ {u₁, u₂}) := (Finset.sdiff_union_of_subset hsub_all).symm
    have hdisj_R : Disjoint Rb (Pb ∪ {u₁, u₂}) := Finset.sdiff_disjoint
    have hP0 : ∑ w ∈ Pb, orbitQNat F u w = 0 := Finset.sum_eq_zero fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact (hPb_zero w hw).1
      · exact (hPb_zero w hw).2
    have hu0 : ∑ w ∈ ({u₁, u₂} : Finset (Fin 42)), orbitQNat F u w = 0 := by
      rw [Finset.sum_pair hu12]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rw [orbitQNat_self_eq_zero, hq0]
      · rw [orbitQNat_symm, hq0, orbitQNat_self_eq_zero]
    rw [hAb_split, Finset.sum_union hdisj_R, Finset.sum_union hdisj_Pu, hP0, hu0, add_zero, add_zero] at hcn
    rw [← hcn]
    exact Finset.sum_congr rfl fun w _ => orbitQNat_symm F w u
  have hsum4 : ∑ w ∈ Rb, (orbitQNat F w u₁ + orbitQNat F w u₂) = 4 := by
    rw [Finset.sum_add_distrib, hsum_Rb u₁ (by simp), hsum_Rb u₂ (by simp)]
  have hsum_le : ∑ w ∈ Rb, (orbitQNat F w u₁ + orbitQNat F w u₂) ≤ Rb.card := by
    calc ∑ w ∈ Rb, (orbitQNat F w u₁ + orbitQNat F w u₂)
        ≤ ∑ _w ∈ Rb, 1 := Finset.sum_le_sum fun w hw => by
          obtain ⟨hwA, hwNot⟩ := Finset.mem_sdiff.mp hw
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hwNot
          exact hbound w (Finset.mem_filter.mp hwA).2 hwNot.1 hwNot.2.1 hwNot.2.2
      _ = Rb.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have h2k := card_hubShareOneOrbits_eq_two_mul F b
  change Pb.card = 2 * p2HubPairCount F b at h2k
  omega

/-- **Theorem 2b (`p2_twin_leaf_and_tri19_vertex_hubPairCount_le_three` — Twin-Leaf & Tri19-Vertex `k_b ≤ 3`):**
For **ANY** involution frame `F : InvolutionFrame G t` (unconditionally, even without `G_{L₂(3)} = ∅`):
1. Any Twin `Twin(a; b₀, b₁)` (`hb0 : b₀ ≠ a`, `hb1 : b₁ ≠ a`, `hb01 : b₀ ≠ b₁`,
   `IsOrbitQ2 F (a,b₀,s₀) (a,b₁,t₀)` and `IsOrbitQ2 F (a,b₀,!s₀) (a,b₁,!t₀)`) forces
   **`p2HubPairCount F b₀ ≤ 3 ∧ p2HubPairCount F b₁ ≤ 3`**;
2. Any `19v` Triangle `IsTri19At F a b c s_ab s_ac s_bc` forces
   **`p2HubPairCount F a ≤ 3 ∧ p2HubPairCount F b ≤ 3 ∧ p2HubPairCount F c ≤ 3`**;
3. *Corollary (`H_a = C_2 + C_2 + C_2`):* if every `b ≠ a` is paired into a Twin at `a`, then
   **`∀ b : Fin 7, b ≠ a → p2HubPairCount F b ≤ 3`**. -/
theorem p2_twin_leaf_and_tri19_vertex_hubPairCount_le_three (F : InvolutionFrame G t) :
    (∀ {a b₀ b₁ : Fin 7} (_hb0 : b₀ ≠ a) (_hb1 : b₁ ≠ a) (_hb01 : b₀ ≠ b₁) (s₀ t₀ : Bool),
      IsOrbitQ2 F (orbitIdxUnord a b₀ s₀) (orbitIdxUnord a b₁ t₀) →
      IsOrbitQ2 F (orbitIdxUnord a b₀ (!s₀)) (orbitIdxUnord a b₁ (!t₀)) →
      p2HubPairCount F b₀ ≤ 3 ∧ p2HubPairCount F b₁ ≤ 3) ∧
    (∀ {a b c : Fin 7} {s_ab s_ac s_bc : Bool},
      IsTri19At F a b c s_ab s_ac s_bc →
      p2HubPairCount F a ≤ 3 ∧ p2HubPairCount F b ≤ 3 ∧ p2HubPairCount F c ≤ 3) ∧
    (∀ (a : Fin 7),
      (∀ b : Fin 7, b ≠ a → ∃ c : Fin 7, c ≠ a ∧ b ≠ c ∧ ∃ s₀ t₀ : Bool,
        IsOrbitQ2 F (orbitIdxUnord a b s₀) (orbitIdxUnord a c t₀) ∧
        IsOrbitQ2 F (orbitIdxUnord a b (!s₀)) (orbitIdxUnord a c (!t₀))) →
      ∀ b : Fin 7, b ≠ a → p2HubPairCount F b ≤ 3) := by
  -- Helper for one leaf `b₀` of `Twin(a; b₀, b₁)`
  have htwin_one : ∀ {a b₀ b₁ : Fin 7} (_hb0 : b₀ ≠ a) (_hb1 : b₁ ≠ a) (_hb01 : b₀ ≠ b₁)
      (s₀ t₀ : Bool),
      IsOrbitQ2 F (orbitIdxUnord a b₀ s₀) (orbitIdxUnord a b₁ t₀) →
      IsOrbitQ2 F (orbitIdxUnord a b₀ (!s₀)) (orbitIdxUnord a b₁ (!t₀)) →
      p2HubPairCount F b₀ ≤ 3 := by
    intro a b₀ b₁ hb0 hb1 hb01 s₀ t₀ hq₁ hq₂
    let u₁ := orbitIdxUnord a b₀ s₀
    let u₂ := orbitIdxUnord a b₀ (!s₀)
    let v₁ := orbitIdxUnord a b₁ t₀
    let v₂ := orbitIdxUnord a b₁ (!t₀)
    have hu12 : u₁ ≠ u₂ := fun h => by
      have := ((p2e_orbitIdxUnord_eq_iff hb0.symm hb0.symm s₀ (!s₀)).mp h).2
      cases s₀ <;> simp at this
    have ht1_b : orbitTouch b₀ u₁ = true := (p2e_orbitTouch_orbitIdxUnord hb0.symm s₀).mpr (Or.inr rfl)
    have ht2_b : orbitTouch b₀ u₂ = true := (p2e_orbitTouch_orbitIdxUnord hb0.symm (!s₀)).mpr (Or.inr rfl)
    have ht1_a : orbitTouch a u₁ = true := (p2e_orbitTouch_orbitIdxUnord hb0.symm s₀).mpr (Or.inl rfl)
    have ht2_a : orbitTouch a u₂ = true := (p2e_orbitTouch_orbitIdxUnord hb0.symm (!s₀)).mpr (Or.inl rfl)
    have htv1_a : orbitTouch a v₁ = true := (p2e_orbitTouch_orbitIdxUnord hb1.symm t₀).mpr (Or.inl rfl)
    have hu2_ne_v1 : u₂ ≠ v₁ := fun h =>
      hb01 ((p2e_orbitIdxUnord_eq_iff hb0.symm hb1.symm (!s₀) t₀).mp h).1
    have hq0 : orbitQNat F u₁ u₂ = 0 := by
      rw [orbitQNat_symm]
      exact ((p2_indexSharing_q2_zero_other_touching F ht1_a htv1_a hq₁).2 u₂ ht2_a hu12.symm hu2_ne_v1).1
    have htv1_nb : orbitTouch b₀ v₁ = false :=
      Bool.eq_false_iff.mpr fun h => by
        rcases (p2e_orbitTouch_orbitIdxUnord hb1.symm t₀).mp h with h' | h'
        · exact hb0 h'
        · exact hb01 h'
    have htv2_nb : orbitTouch b₀ v₂ = false :=
      Bool.eq_false_iff.mpr fun h => by
        rcases (p2e_orbitTouch_orbitIdxUnord hb1.symm (!t₀)).mp h with h' | h'
        · exact hb0 h'
        · exact hb01 h'
    have hn1 : u₁ ∉ hubShareOneOrbits F b₀ := fun hm => by
      have htb := (Finset.mem_filter.mp hm).2.2.1
      rw [orbitQ2Partner_eq_of_isOrbitQ2 F hq₁, htv1_nb] at htb; exact Bool.false_ne_true htb
    have hn2 : u₂ ∉ hubShareOneOrbits F b₀ := fun hm => by
      have htb := (Finset.mem_filter.mp hm).2.2.1
      rw [orbitQ2Partner_eq_of_isOrbitQ2 F hq₂, htv2_nb] at htb; exact Bool.false_ne_true htb
    have htwin := (p2_twin_r2_mminus_kernel F hb0 hb1 hb01 s₀ t₀ hq₁ hq₂).2.2.2
    let U := touchPairOrbits a {b₀, b₁}
    have hu1_U : u₁ ∈ U := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1_a, ?_⟩
      rcases (orbitTouch_iff b₀ u₁).mp ht1_b with h | h
      · exact Or.inl (by rw [h]; simp)
      · exact Or.inr (by rw [h]; simp)
    have hu2_U : u₂ ∈ U := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2_a, ?_⟩
      rcases (orbitTouch_iff b₀ u₂).mp ht2_b with h | h
      · exact Or.inl (by rw [h]; simp)
      · exact Or.inr (by rw [h]; simp)
    refine p2_two_zero_orbits_hubPairCount_le_three F hu12 ht1_b ht2_b hq0 hn1 hn2
      fun w hwb _ hw1 hw2 => ?_
    have hw_notU : w ∉ U := by
      intro hm
      have hwa : orbitTouch a w = true := (Finset.mem_filter.mp hm).2.1
      have hp := p2e_same_pair_of_two_touches hb0.symm hwa hwb
      have hpu1 := p2e_orbitIdxUnord_pair_eq hb0.symm s₀
      have hsame := p2e_same_ij_of_pair_eq (hp.trans hpu1.symm)
      have hside : orbitSide w = s₀ ∨ orbitSide w = !s₀ := by cases orbitSide w <;> cases s₀ <;> decide
      have hw_eq : ∀ s : Bool, orbitSide w = s → w = orbitIdxUnord a b₀ s := fun s hs => by
        have h1 : orbitIdxUnord (orbitI w) (orbitJ w) (orbitSide w) = w := p2e_orbitIdxUnord_orbitTable w
        have h2 : orbitIdxUnord (orbitI u₁) (orbitJ u₁) s = orbitIdxUnord a b₀ s := by
          rcases lt_or_gt_of_ne hb0.symm with hlt | hgt
          · have ht := orbitTable_orbitIdx hlt s₀
            have hu1' : u₁ = orbitIdx a b₀ s₀ := ite_eq_left hlt
            have hi : orbitI u₁ = a := by dsimp [orbitI]; rw [hu1', ht]
            have hj : orbitJ u₁ = b₀ := by dsimp [orbitJ]; rw [hu1', ht]
            rw [hi, hj]
          · have ht := orbitTable_orbitIdx hgt s₀
            have hu1' : u₁ = orbitIdx b₀ a s₀ := ite_eq_right (not_lt_of_gt hgt)
            have hi : orbitI u₁ = b₀ := by dsimp [orbitI]; rw [hu1', ht]
            have hj : orbitJ u₁ = a := by dsimp [orbitJ]; rw [hu1', ht]
            rw [hi, hj, p2e_orbitIdxUnord_comm]
        rw [← h1, hsame.1, hsame.2, hs, h2]
      rcases hside with hs | hs
      · exact hw1 (hw_eq s₀ hs)
      · exact hw2 (hw_eq (!s₀) hs)
    have hsum_le1 : ∑ u ∈ U, orbitQNat F w u ≤ 1 := by
      have hw_twin := htwin w hw_notU
      cases hwa : orbitTouch a w
      · by_cases hwb1 : orbitTouch b₁ w = true
        · rw [hw_twin.2.1 ⟨hwb, hwb1⟩]; omega
        · have hc1 : (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ ({b₀, b₁} : Finset (Fin 7))).card = 1 := by
            rw [p2e_pair_inter_card_eq]
            rcases (orbitTouch_iff b₀ w).mp hwb with hi | hj
            · have hj_nb0 : orbitJ w ≠ b₀ := hi ▸ (orbitI_ne_orbitJ w).symm
              have hj_nb1 : orbitJ w ≠ b₁ := fun h => hwb1 ((orbitTouch_iff b₁ w).mpr (Or.inr h))
              simp [hi, hj_nb0, hj_nb1]
            · have hi_nb0 : orbitI w ≠ b₀ := hj ▸ orbitI_ne_orbitJ w
              have hi_nb1 : orbitI w ≠ b₁ := fun h => hwb1 ((orbitTouch_iff b₁ w).mpr (Or.inl h))
              simp [hj, hi_nb0, hi_nb1]
          rw [hw_twin.2.2.1 hwa hc1]
      · rw [hw_twin.1 hwa]; omega
    have hsub2 : ({u₁, u₂} : Finset (Fin 42)) ⊆ U := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hu1_U; exact hu2_U
    have hle := Finset.sum_le_sum_of_subset (f := fun u => orbitQNat F w u) hsub2
    rw [Finset.sum_pair hu12] at hle
    exact hle.trans hsum_le1
  -- Helper for vertex `a` of `Tri19(a, b, c)` (by cyclic symmetry covers `b` and `c` too!)
  have htri_a : ∀ {a b c : Fin 7} {s_ab s_ac s_bc : Bool},
      IsTri19At F a b c s_ab s_ac s_bc → p2HubPairCount F a ≤ 3 := by
    intro a b c s_ab s_ac s_bc htri
    have ⟨hab, hbc, hca, _, hq_b, hq_c⟩ := htri
    have hker := p2_tri19_mminus_kernel F htri
    let u₁ := orbitIdxUnord a b (!s_ab)
    let u₂ := orbitIdxUnord a c (!s_ac)
    have hu12 : u₁ ≠ u₂ := fun h =>
      hbc ((p2e_orbitIdxUnord_eq_iff hab hca.symm (!s_ab) (!s_ac)).mp h).1
    have ht1 : orbitTouch a u₁ = true := (p2e_orbitTouch_orbitIdxUnord hab (!s_ab)).mpr (Or.inl rfl)
    have ht2 : orbitTouch a u₂ = true := (p2e_orbitTouch_orbitIdxUnord hca.symm (!s_ac)).mpr (Or.inl rfl)
    have hq0 : orbitQNat F u₁ u₂ = 0 := hker.2.2.2.2.1
    have hbc_na1 : orbitTouch a (orbitIdxUnord b c s_bc) = false :=
      Bool.eq_false_iff.mpr fun h => by
        rcases (p2e_orbitTouch_orbitIdxUnord hbc s_bc).mp h with h' | h'
        · exact hab h'
        · exact hca h'.symm
    have hbc_na2 : orbitTouch a (orbitIdxUnord b c (!s_bc)) = false :=
      Bool.eq_false_iff.mpr fun h => by
        rcases (p2e_orbitTouch_orbitIdxUnord hbc (!s_bc)).mp h with h' | h'
        · exact hab h'
        · exact hca h'.symm
    have hn1 : u₁ ∉ hubShareOneOrbits F a := fun hm => by
      have hta := (Finset.mem_filter.mp hm).2.2.1
      rw [orbitQ2Partner_eq_of_isOrbitQ2 F hq_b, hbc_na1] at hta; exact Bool.false_ne_true hta
    have hn2 : u₂ ∉ hubShareOneOrbits F a := fun hm => by
      have hta := (Finset.mem_filter.mp hm).2.2.1
      rw [orbitQ2Partner_eq_of_isOrbitQ2 F hq_c, hbc_na2] at hta; exact Bool.false_ne_true hta
    let U := tri19Orbits a b c
    obtain ⟨hU_eq, _, _⟩ := tri19Orbits_eq_six hab hbc hca s_ab s_ac s_bc
    have hu1_U : u₁ ∈ U := by dsimp only [U]; rw [hU_eq]; simp [u₁]
    have hu2_U : u₂ ∈ U := by dsimp only [U]; rw [hU_eq]; simp [u₂]
    refine p2_two_zero_orbits_hubPairCount_le_three F hu12 ht1 ht2 hq0 hn1 hn2
      fun w hwa hw_notP hw1 hw2 => ?_
    have hw_notU : w ∉ U := by
      intro hm
      dsimp only [U] at hm
      rw [hU_eq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hq_a := htri.2.2.2.1
      have ha1_in : orbitIdxUnord a b s_ab ∈ hubShareOneOrbits F a := by
        have hpart := orbitQ2Partner_eq_of_isOrbitQ2 F hq_a
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (p2e_orbitTouch_orbitIdxUnord hab s_ab).mpr (Or.inl rfl),
          hpart ▸ (p2e_orbitTouch_orbitIdxUnord hca.symm s_ac).mpr (Or.inl rfl), ?_⟩
        rw [hpart]; intro ⟨hi, hj⟩
        have hp1 := p2e_orbitIdxUnord_pair_eq hab s_ab
        have hp2 := p2e_orbitIdxUnord_pair_eq hca.symm s_ac
        have hpeq : ({a, b} : Finset (Fin 7)) = {a, c} := by rw [← hp1, ← hp2, hi, hj]
        have hb_in : b ∈ ({a, c} : Finset (Fin 7)) := hpeq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
        rcases hb_in with h | h; exact hab h.symm; exact hbc h
      have ha2_in : orbitIdxUnord a c s_ac ∈ hubShareOneOrbits F a := by
        have hpart := orbitQ2Partner_eq_of_isOrbitQ2 F (isOrbitQ2_symm F hq_a)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (p2e_orbitTouch_orbitIdxUnord hca.symm s_ac).mpr (Or.inl rfl),
          hpart ▸ (p2e_orbitTouch_orbitIdxUnord hab s_ab).mpr (Or.inl rfl), ?_⟩
        rw [hpart]; intro ⟨hi, hj⟩
        have hp1 := p2e_orbitIdxUnord_pair_eq hca.symm s_ac
        have hp2 := p2e_orbitIdxUnord_pair_eq hab s_ab
        have hpeq : ({a, c} : Finset (Fin 7)) = {a, b} := by rw [← hp1, ← hp2, hi, hj]
        have hc_in : c ∈ ({a, b} : Finset (Fin 7)) := hpeq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
        rcases hc_in with h | h; exact hca h; exact hbc h.symm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hw_notP ha1_in
      · exact hw_notP ha2_in
      · exact hw1 rfl
      · rw [hbc_na1] at hwa; exact Bool.false_ne_true hwa
      · exact hw2 rfl
      · rw [hbc_na2] at hwa; exact Bool.false_ne_true hwa
    have hw_ker := (hker.2.2.2.2.2.2.2 w hw_notU).2
    have hge1 : 1 ≤ (({orbitI w, orbitJ w} : Finset (Fin 7)) ∩ ({a, b, c} : Finset (Fin 7))).card := by
      refine Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨?_, by simp⟩⟩
      rcases (orbitTouch_iff a w).mp hwa with h | h <;> simp [h]
    have hsum_le1 : ∑ u ∈ U, orbitQNat F w u ≤ 1 := by dsimp only [U]; omega
    have hsub2 : ({u₁, u₂} : Finset (Fin 42)) ⊆ U := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hu1_U; exact hu2_U
    have hle := Finset.sum_le_sum_of_subset (f := fun u => orbitQNat F w u) hsub2
    rw [Finset.sum_pair hu12] at hle
    exact hle.trans hsum_le1
  refine ⟨?_, ?_, ?_⟩
  · intro a b₀ b₁ hb0 hb1 hb01 s₀ t₀ hq₁ hq₂
    exact ⟨htwin_one hb0 hb1 hb01 s₀ t₀ hq₁ hq₂,
      htwin_one hb1 hb0 hb01.symm t₀ s₀ (isOrbitQ2_symm F hq₁) (isOrbitQ2_symm F hq₂)⟩
  · intro a b c s_ab s_ac s_bc htri
    have ⟨hab, hbc, hca, hq_a, hq_b, hq_c⟩ := htri
    have htri_b : IsTri19At F b c a s_bc (!s_ab) (!s_ac) := by
      refine ⟨hbc, hca, hab, ?_, ?_, ?_⟩
      · rw [p2e_orbitIdxUnord_comm b a (!s_ab)]; exact isOrbitQ2_symm F hq_b
      · rw [p2e_orbitIdxUnord_comm c a (!s_ac)]; exact isOrbitQ2_symm F hq_c
      · simp only [Bool.not_not, p2e_orbitIdxUnord_comm b a s_ab, p2e_orbitIdxUnord_comm c a s_ac]
        exact hq_a
    have htri_c : IsTri19At F c a b (!s_ac) (!s_bc) s_ab := by
      refine ⟨hca, hab, hbc, ?_, ?_, ?_⟩
      · rw [p2e_orbitIdxUnord_comm c a (!s_ac), p2e_orbitIdxUnord_comm c b (!s_bc)]; exact hq_c
      · simp only [Bool.not_not, p2e_orbitIdxUnord_comm c a s_ac]; exact isOrbitQ2_symm F hq_a
      · simp only [Bool.not_not, p2e_orbitIdxUnord_comm c b s_bc]; exact isOrbitQ2_symm F hq_b
    exact ⟨htri_a htri, htri_a htri_b, htri_a htri_c⟩
  · intro a hpart b hba
    obtain ⟨c, hca, hbc, s₀, t₀, hq₁, hq₂⟩ := hpart b hba
    exact htwin_one hba hca hbc s₀ t₀ hq₁ hq₂

end Theorem2Tri19AndTwinLeaf

/-! ### Section 4: Theorem 3 (`n₁ = 21` Zero-`1`-Cycle Theorem) -/

section Theorem3N1Eq21

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- **Theorem 3 (`p2_n1_21_zero_one_cycle` — `n₁ = 21` Zero-`1`-Cycle Theorem):**
For **ANY** involution frame `F : InvolutionFrame G t`:
1. `p2ShareOnePairCount F ≤ 21` unconditionally;
2. Whenever `p2ShareOnePairCount F = 21` (all `21` `q₂`-pairs have `|∩| = 1`), for **EVERY**
   distinct pair `i ≠ j : Fin 7`:
   - `orbitQNat F (orbitIdxUnord i j false) (orbitIdxUnord i j true) = 0`,
   - `orbitSame F (orbitIdxUnord i j false) (orbitIdxUnord i j true) = 0`,
   - `orbitOpp F (orbitIdxUnord i j false) (orbitIdxUnord i j true) = 0`,
   - `∀ x ∈ sameOrbit F i j, ∀ y ∈ oppOrbit F i j, ¬ G.Adj x y`,
   - `¬ (l23PairGraph F).Adj i j` (`G_{L₂(3)} = ∅`),
   - `∀ s : Bool, ¬ G.Adj (zVert F i s j false) (zVert F i s j true)` (`1`-cycle-free on `M_{i, s}`). -/
theorem p2_n1_21_zero_one_cycle (F : InvolutionFrame G t) :
    p2ShareOnePairCount F ≤ 21 ∧
    (p2ShareOnePairCount F = 21 →
      ∀ {i j : Fin 7}, i ≠ j →
        let u := orbitIdxUnord i j false
        let v := orbitIdxUnord i j true
        orbitQNat F u v = 0 ∧
        orbitSame F u v = 0 ∧
        orbitOpp F u v = 0 ∧
        (∀ x ∈ sameOrbit F i j, ∀ y ∈ oppOrbit F i j, ¬ G.Adj x y) ∧
        ¬ (l23PairGraph F).Adj i j ∧
        (∀ s : Bool, ¬ G.Adj (zVert F i s j false) (zVert F i s j true))) := by
  have hunion_card : ((Finset.univ : Finset (Fin 7)).biUnion (hubShareOneOrbits F)).card =
      2 * p2ShareOnePairCount F := by
    rw [Finset.card_biUnion (hubShareOneOrbits_pairwiseDisjoint F), p2ShareOnePairCount,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => card_hubShareOneOrbits_eq_two_mul F a
  have hn1_le21 : p2ShareOnePairCount F ≤ 21 := by
    have hle : ((Finset.univ : Finset (Fin 7)).biUnion (hubShareOneOrbits F)).card ≤ 42 :=
      (Finset.card_le_univ _).trans_eq (by simp)
    omega
  refine ⟨hn1_le21, fun hn21 i j hij => ?_⟩
  intro u v
  have hall : (Finset.univ : Finset (Fin 7)).biUnion (hubShareOneOrbits F) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [hunion_card, hn21, Finset.card_univ, Fintype.card_fin])
  have hu_mem : u ∈ (Finset.univ : Finset (Fin 7)).biUnion (hubShareOneOrbits F) :=
    hall.symm ▸ Finset.mem_univ u
  obtain ⟨a, _, hua⟩ := Finset.mem_biUnion.mp hu_mem
  obtain ⟨hta_u, hta_w, hne_ij⟩ := (Finset.mem_filter.mp hua).2
  let w := orbitQ2Partner F u
  have hq_uw : IsOrbitQ2 F u w := orbitQ2Partner_spec F u
  have hta_v : orbitTouch a v = true := by
    rcases (p2e_orbitTouch_orbitIdxUnord hij false).mp hta_u with rfl | rfl
    · exact (p2e_orbitTouch_orbitIdxUnord hij true).mpr (Or.inl rfl)
    · exact (p2e_orbitTouch_orbitIdxUnord hij true).mpr (Or.inr rfl)
  have huv : u ≠ v := fun h => Bool.false_ne_true ((p2e_orbitIdxUnord_eq_iff hij hij false true).mp h).2
  have hv_ne_w : v ≠ w := by
    intro hvw
    have hsame := p2e_same_ij_of_pair_eq
      ((p2e_orbitIdxUnord_pair_eq hij false).trans (p2e_orbitIdxUnord_pair_eq hij true).symm)
    dsimp only [v, w] at hvw
    rw [hvw] at hsame
    exact hne_ij hsame
  have hzc := (p2_indexSharing_q2_zero_other_touching F hta_u hta_w hq_uw).2 v hta_v huv.symm hv_ne_w
  have hq0 : orbitQNat F u v = 0 := orbitQNat_symm F u v ▸ hzc.1
  obtain ⟨hno_edge, hs0, ho0⟩ := p2_no_edges_of_orbitQNat_eq_zero F hq0
  have hsame_eq : orbitSet F u = sameOrbit F i j := by
    rw [orbitSet_eq_orbitSetPair]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hu' : u = orbitIdx i j false := ite_eq_left hlt
      have ht := orbitTable_orbitIdx hlt false
      dsimp only [orbitSetPair, orbitI, orbitJ, orbitSide]; rw [hu', ht]; rfl
    · have hu' : u = orbitIdx j i false := ite_eq_right (not_lt_of_gt hgt)
      have ht := orbitTable_orbitIdx hgt false
      have h1 : orbitSetPair F (orbitI u) (orbitJ u) (orbitSide u) = orbitSetPair F j i false := by
        dsimp only [orbitI, orbitJ, orbitSide]; rw [hu', ht]
      rw [h1, orbitSetPair_comm F hij.symm false]; rfl
  have hopp_eq : orbitSet F v = oppOrbit F i j := by
    rw [orbitSet_eq_orbitSetPair]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hv' : v = orbitIdx i j true := ite_eq_left hlt
      have ht := orbitTable_orbitIdx hlt true
      dsimp only [orbitSetPair, orbitI, orbitJ, orbitSide]; rw [hv', ht]; rfl
    · have hv' : v = orbitIdx j i true := ite_eq_right (not_lt_of_gt hgt)
      have ht := orbitTable_orbitIdx hgt true
      have h1 : orbitSetPair F (orbitI v) (orbitJ v) (orbitSide v) = orbitSetPair F j i true := by
        dsimp only [orbitI, orbitJ, orbitSide]; rw [hv', ht]
      rw [h1, orbitSetPair_comm F hij.symm true]; rfl
  have hno_SO : ∀ x ∈ sameOrbit F i j, ∀ y ∈ oppOrbit F i j, ¬ G.Adj x y := fun x hx y hy =>
    hno_edge x (hsame_eq.symm ▸ hx) y (hopp_eq.symm ▸ hy)
  have hno_l23 : ¬ (l23PairGraph F).Adj i j := fun hadj => by
    have hq2 := (isOrbitQ2_same_opp_iff_l23PairGraph F hij).mpr hadj
    have h2 := (isOrbitQ2_iff_orbitQNat_eq_two F u v).mp hq2
    omega
  have hno_1cyc : ∀ s : Bool, ¬ G.Adj (zVert F i s j false) (zVert F i s j true) := by
    intro s
    cases s
    · exact hno_SO (zVert F i false j false) (by simp [sameOrbit])
        (zVert F i false j true) (by simp [oppOrbit])
    · exact fun hadj => hno_SO (zVert F i true j true) (by simp [sameOrbit])
        (zVert F i true j false) (by simp [oppOrbit]) hadj.symm
  exact ⟨hq0, hs0, ho0, hno_SO, hno_l23, hno_1cyc⟩

end Theorem3N1Eq21

/-! ### Section 5: Theorem 4 (Bonus Kernel 5 — Universal Prism-Pair Must-Cross) -/

section Theorem4PrismPairMustCross

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

private lemma pairCrossVec50_0 (wE : Fin 7 → ℤ) (u₀ u₁ v₀ v₁ : Fin 42) (w₀ w₁ z₀ z₁ : ℤ) :
    pairCrossVec50 wE u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ 0 = 0 := by
  have hs : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
  simp [pairCrossVec50, hs]

private lemma pairCrossVec50_edge (wE : Fin 7 → ℤ) (u₀ u₁ v₀ v₁ : Fin 42) (w₀ w₁ z₀ z₁ : ℤ)
    (p : Fin 7) :
    pairCrossVec50 wE u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ ⟨p.val + 1, by omega⟩ = wE p := by
  have hs : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
  simp [pairCrossVec50, hs]

private lemma pairCrossVec50_orb (wE : Fin 7 → ℤ) (u₀ u₁ v₀ v₁ : Fin 42) (w₀ w₁ z₀ z₁ : ℤ)
    (u : Fin 42) :
    pairCrossVec50 wE u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ ⟨u.val + 8, by omega⟩ =
      (if u = u₀ then w₀ else 0) + (if u = u₁ then w₁ else 0) +
      (if u = v₀ then z₀ else 0) + (if u = v₁ then z₁ else 0) := by
  have hs : p2IdxEquiv.symm ⟨u.val + 8, by omega⟩ = Sum.inr (Sum.inr u) :=
    p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr u))
  simp [pairCrossVec50, hs]

/-- Exact pure-`ℤ` evaluation of `F.vPlusMMinusQuad (pairCrossVec50 wE u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁)` for
any `4` pairwise-distinct orbits with `IsOrbitQ2 F u₀ u₁` and `IsOrbitQ2 F v₀ v₁` (`0 ≤ vPlusMMinusQuad`). -/
private lemma pairCrossVec50_mminus_nonneg (F : InvolutionFrame G t)
    (wE : Fin 7 → ℤ) {u₀ u₁ v₀ v₁ : Fin 42} (w₀ w₁ z₀ z₁ : ℤ)
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ v₀) (h03 : u₀ ≠ v₁)
    (h12 : u₁ ≠ v₀) (h13 : u₁ ≠ v₁) (h23 : v₀ ≠ v₁)
    (hq1 : IsOrbitQ2 F u₀ u₁) (hq2 : IsOrbitQ2 F v₀ v₁) :
    let lin : ℤ := 2 * ((∑ p : Fin 7, wE p) + w₀ + w₁ + z₀ + z₁)
    let gram : ℤ := 2 * ((∑ p : Fin 7, wE p * wE p) + w₀ * w₀ + w₁ * w₁ + z₀ * z₀ + z₁ * z₁)
    let aquad : ℤ :=
      2 * (∑ p : Fin 7, wE p * wE p) +
      4 * (w₀ * (wE (orbitI u₀) + wE (orbitJ u₀)) + w₁ * (wE (orbitI u₁) + wE (orbitJ u₁)) +
           z₀ * (wE (orbitI v₀) + wE (orbitJ v₀)) + z₁ * (wE (orbitI v₁) + wE (orbitJ v₁))) +
      8 * (w₀ * w₁ + z₀ * z₁) +
      4 * (w₀ * z₀ * orbitQ F u₀ v₀ + w₀ * z₁ * orbitQ F u₀ v₁ +
           w₁ * z₀ * orbitQ F u₁ v₀ + w₁ * z₁ * orbitQ F u₁ v₁)
    0 ≤ 27 * gram - 9 * aquad + lin * lin := by
  intro lin gram aquad
  let y := pairCrossVec50 wE u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁
  let fO : Fin 42 → ℤ := fun u => y ⟨u.val + 8, by omega⟩
  have hfO : ∀ u : Fin 42, fO u =
      (if u = u₀ then w₀ else 0) + (if u = u₁ then w₁ else 0) +
      (if u = v₀ then z₀ else 0) + (if u = v₁ then z₁ else 0) := fun u =>
    pairCrossVec50_orb wE u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ u
  have hsum_fO_mul : ∀ g : Fin 42 → ℤ,
      ∑ u : Fin 42, fO u * g u = w₀ * g u₀ + w₁ * g u₁ + z₀ * g v₀ + z₁ * g v₁ := fun g => by
    simp only [hfO, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hsum_fO_sq : ∑ u : Fin 42, fO u * fO u = w₀ * w₀ + w₁ * w₁ + z₀ * z₀ + z₁ * z₁ := by
    rw [hsum_fO_mul fO]
    have h0 : fO u₀ = w₀ := by simp [hfO, h01, h02, h03]
    have h1 : fO u₁ = w₁ := by simp [hfO, h01.symm, h12, h13]
    have h2 : fO v₀ = z₀ := by simp [hfO, h02.symm, h12.symm, h23]
    have h3 : fO v₁ = z₁ := by simp [hfO, h03.symm, h13.symm, h23.symm]
    rw [h0, h1, h2, h3]
  have hlin : p2LinearSum y = lin := by
    rw [p2LinearSum, p2e_sum_fin50]
    have h0 : p2Weight 0 * y 0 = 0 := by simp [p2Weight, y, pairCrossVec50_0]
    have h1 : ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ =
        2 * ∑ p : Fin 7, wE p := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by simp [p2Weight, y, pairCrossVec50_edge]
    have h2 : ∑ u : Fin 42, p2Weight ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩ =
        2 * (w₀ + w₁ + z₀ + z₁) := by
      have hm := hsum_fO_mul (fun _ => (1 : ℤ))
      simp only [mul_one] at hm
      rw [← hm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by simp [p2Weight, fO]
    rw [h0, h1, h2]; dsimp only [lin]; ring
  have hgram : p2GramQuad y = gram := by
    rw [p2GramQuad, p2e_sum_fin50]
    have h0 : p2Weight 0 * (y 0 * y 0) = 0 := by simp [p2Weight, y, pairCrossVec50_0]
    have h1 : ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ * (y ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩) =
        2 * ∑ p : Fin 7, wE p * wE p := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by simp [p2Weight, y, pairCrossVec50_edge]
    have h2 : ∑ u : Fin 42, p2Weight ⟨u.val + 8, by omega⟩ * (y ⟨u.val + 8, by omega⟩ * y ⟨u.val + 8, by omega⟩) =
        2 * (w₀ * w₀ + w₁ * w₁ + z₀ * z₀ + z₁ * z₁) := by
      rw [← hsum_fO_sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by simp [p2Weight, fO]
    rw [h0, h1, h2]; dsimp only [gram]; ring
  have haquad : F.vPlusAdjQuad y = aquad := by
    rw [InvolutionFrame.vPlusAdjQuad, p2e_sum_fin50, show y 0 = 0 from pairCrossVec50_0 .., zero_mul, zero_add]
    have h1 : ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ * F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ =
        2 * (∑ p : Fin 7, wE p * wE p) +
        2 * (w₀ * (wE (orbitI u₀) + wE (orbitJ u₀)) + w₁ * (wE (orbitI u₁) + wE (orbitJ u₁)) +
             z₀ * (wE (orbitI v₀) + wE (orbitJ v₀)) + z₁ * (wE (orbitI v₁) + wE (orbitJ v₁))) := by
      have hpt : ∀ p : Fin 7, y ⟨p.val + 1, by omega⟩ * F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ =
          2 * (wE p * wE p) + 2 * ∑ u : Fin 42, if orbitTouch p u then wE p * fO u else 0 := fun p => by
        rw [p2e_vPlusAdjMul_edge, show y 0 = 0 from pairCrossVec50_0 wE u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁,
          show y ⟨p.val + 1, by omega⟩ = wE p from pairCrossVec50_edge wE u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ p,
          zero_add]
        have heq : wE p * ∑ u : Fin 42, (if orbitTouch p u then y ⟨u.val + 8, by omega⟩ else 0) =
            ∑ u : Fin 42, if orbitTouch p u then wE p * fO u else 0 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [fO]
        rw [← heq]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsw : (∑ p : Fin 7, ∑ u : Fin 42, if orbitTouch p u then wE p * fO u else 0) =
          ∑ u : Fin 42, fO u * (wE (orbitI u) + wE (orbitJ u)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hhi : ∀ p : Fin 7, (if orbitTouch p u then wE p * fO u else 0) =
            (if p = orbitI u then wE p * fO u else 0) + (if p = orbitJ u then wE p * fO u else 0) := by
          intro p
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
        simp only [hhi, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hsw, hsum_fO_mul (fun u => wE (orbitI u) + wE (orbitJ u))]
    have h2 : ∑ u : Fin 42, y ⟨u.val + 8, by omega⟩ * F.vPlusAdjMul y ⟨u.val + 8, by omega⟩ =
        2 * (w₀ * (wE (orbitI u₀) + wE (orbitJ u₀)) + w₁ * (wE (orbitI u₁) + wE (orbitJ u₁)) +
             z₀ * (wE (orbitI v₀) + wE (orbitJ v₀)) + z₁ * (wE (orbitI v₁) + wE (orbitJ v₁))) +
        8 * (w₀ * w₁ + z₀ * z₁) +
        4 * (w₀ * z₀ * orbitQ F u₀ v₀ + w₀ * z₁ * orbitQ F u₀ v₁ +
             w₁ * z₀ * orbitQ F u₁ v₀ + w₁ * z₁ * orbitQ F u₁ v₁) := by
      have hpt : ∀ u : Fin 42, y ⟨u.val + 8, by omega⟩ * F.vPlusAdjMul y ⟨u.val + 8, by omega⟩ =
          2 * (fO u * (wE (orbitI u) + wE (orbitJ u))) +
          2 * (fO u * (w₀ * orbitQ F u u₀ + w₁ * orbitQ F u u₁ + z₀ * orbitQ F u v₀ + z₁ * orbitQ F u v₁)) := by
        intro u
        rw [p2e_vPlusAdjMul_orb,
          show y ⟨(orbitI u).val + 1, by omega⟩ = wE (orbitI u) from
            pairCrossVec50_edge wE u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ _,
          show y ⟨(orbitJ u).val + 1, by omega⟩ = wE (orbitJ u) from
            pairCrossVec50_edge wE u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ _]
        have hq : ∑ v : Fin 42, orbitQ F u v * y ⟨v.val + 8, by omega⟩ =
            w₀ * orbitQ F u u₀ + w₁ * orbitQ F u u₁ + z₀ * orbitQ F u v₀ + z₁ * orbitQ F u v₁ := by
          have := hsum_fO_mul (fun v => orbitQ F u v)
          rw [← this]; exact Finset.sum_congr rfl fun v _ => mul_comm _ _
        rw [hq]; dsimp only [fO]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
        hsum_fO_mul (fun u => wE (orbitI u) + wE (orbitJ u)),
        hsum_fO_mul (fun u => w₀ * orbitQ F u u₀ + w₁ * orbitQ F u u₁ + z₀ * orbitQ F u v₀ + z₁ * orbitQ F u v₁),
        orbitQ_self_eq_zero,
        show orbitQ F u₀ u₁ = 2 from by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₀ u₁).mp hq1]; norm_num,
        show orbitQ F u₁ u₀ = 2 from by rw [orbitQ_symm, orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₀ u₁).mp hq1]; norm_num,
        show orbitQ F v₀ v₁ = 2 from by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F v₀ v₁).mp hq2]; norm_num,
        show orbitQ F v₁ v₀ = 2 from by rw [orbitQ_symm, orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F v₀ v₁).mp hq2]; norm_num,
        orbitQ_symm F v₀ u₀, orbitQ_symm F v₁ u₀, orbitQ_symm F v₀ u₁, orbitQ_symm F v₁ u₁]
      ring
    rw [h1, h2]; dsimp only [aquad]; ring
  have hpsd := (p2_vplus_mminus_psd_and_kernel_lift F y).1
  rw [InvolutionFrame.vPlusMMinusQuad, hgram, haquad, hlin] at hpsd
  exact hpsd

private lemma p2e_wE_sum_of_pair {i j : Fin 7} (hij : i ≠ j) (s : Bool) (wE : Fin 7 → ℤ) :
    wE (orbitI (orbitIdxUnord i j s)) + wE (orbitJ (orbitIdxUnord i j s)) = wE i + wE j := by
  have hp := p2e_orbitIdxUnord_pair_eq hij s
  have h1 : ∑ p ∈ ({orbitI (orbitIdxUnord i j s), orbitJ (orbitIdxUnord i j s)} : Finset (Fin 7)), wE p =
      ∑ p ∈ ({i, j} : Finset (Fin 7)), wE p := by rw [hp]
  rw [Finset.sum_pair (orbitI_ne_orbitJ _), Finset.sum_pair hij] at h1
  exact h1

/-- Asymmetric `[4, 2, 2, -4, -2, -2; 4, 5, -4, -5]` inequality for disjoint `|∩| = 1` pairs. -/
private lemma p2_prism_disjoint_asym_bound (F : InvolutionFrame G t)
    {a b₁ b₂ c d₁ d₂ : Fin 7} (s₁ s₂ t₁ t₂ : Bool)
    (hdist : ({a, b₁, b₂, c, d₁, d₂} : Finset (Fin 7)).card = 6)
    (hq1 : IsOrbitQ2 F (orbitIdxUnord a b₁ s₁) (orbitIdxUnord a b₂ s₂))
    (hq2 : IsOrbitQ2 F (orbitIdxUnord c d₁ t₁) (orbitIdxUnord c d₂ t₂)) :
    612 ≤ 576 * orbitQNat F (orbitIdxUnord a b₁ s₁) (orbitIdxUnord c d₁ t₁) +
          720 * orbitQNat F (orbitIdxUnord a b₁ s₁) (orbitIdxUnord c d₂ t₂) +
          720 * orbitQNat F (orbitIdxUnord a b₂ s₂) (orbitIdxUnord c d₁ t₁) +
          900 * orbitQNat F (orbitIdxUnord a b₂ s₂) (orbitIdxUnord c d₂ t₂) := by
  have ⟨⟨hab1, hab2, hac, had1, had2⟩, hc5⟩ := p2e_card6_step hdist
  have ⟨⟨hb1b2, hb1c, hb1d1, hb1d2⟩, hc4⟩ := p2e_card5_step hc5
  have ⟨⟨hb2c, hb2d1, hb2d2⟩, hc3⟩ := p2e_card4_step hc4
  have ⟨⟨hcd1, hcd2⟩, hc2⟩ := p2e_card3_step hc3
  have hd1d2 : d₁ ≠ d₂ := p2e_card2_ne hc2
  let u₀ := orbitIdxUnord a b₁ s₁
  let u₁ := orbitIdxUnord a b₂ s₂
  let v₀ := orbitIdxUnord c d₁ t₁
  let v₁ := orbitIdxUnord c d₂ t₂
  have horb_ne : u₀ ≠ u₁ ∧ u₀ ≠ v₀ ∧ u₀ ≠ v₁ ∧ u₁ ≠ v₀ ∧ u₁ ≠ v₁ ∧ v₀ ≠ v₁ :=
    ⟨p2e_orbitIdxUnord_ne_of_pair_ne hab1 hab2 s₁ s₂ (p2e_pair_ne_of_right hab1.symm hb1b2),
     p2e_orbitIdxUnord_ne_of_pair_ne hab1 hcd1 s₁ t₁ (p2e_pair_ne_of_left hac had1),
     p2e_orbitIdxUnord_ne_of_pair_ne hab1 hcd2 s₁ t₂ (p2e_pair_ne_of_left hac had2),
     p2e_orbitIdxUnord_ne_of_pair_ne hab2 hcd1 s₂ t₁ (p2e_pair_ne_of_left hac had1),
     p2e_orbitIdxUnord_ne_of_pair_ne hab2 hcd2 s₂ t₂ (p2e_pair_ne_of_left hac had2),
     p2e_orbitIdxUnord_ne_of_pair_ne hcd1 hcd2 t₁ t₂ (p2e_pair_ne_of_right hcd1.symm hd1d2)⟩
  let wE : Fin 7 → ℤ := fun p =>
    (if p = a then 4 else 0) + (if p = b₁ then 2 else 0) + (if p = b₂ then 2 else 0) +
    (if p = c then -4 else 0) + (if p = d₁ then -2 else 0) + (if p = d₂ then -2 else 0)
  have hwE_sum : ∑ p : Fin 7, wE p = 0 := by
    simp only [wE, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
  have hwE_vals : wE a = 4 ∧ wE b₁ = 2 ∧ wE b₂ = 2 ∧ wE c = -4 ∧ wE d₁ = -2 ∧ wE d₂ = -2 := by
    refine ⟨by simp [wE, hab1, hab2, hac, had1, had2],
      by simp [wE, hab1.symm, hb1b2, hb1c, hb1d1, hb1d2],
      by simp [wE, hab2.symm, hb1b2.symm, hb2c, hb2d1, hb2d2],
      by simp [wE, hac.symm, hb1c.symm, hb2c.symm, hcd1, hcd2],
      by simp [wE, had1.symm, hb1d1.symm, hb2d1.symm, hcd1.symm, hd1d2],
      by simp [wE, had2.symm, hb1d2.symm, hb2d2.symm, hcd2.symm, hd1d2.symm]⟩
  have hwE_sq : ∑ p : Fin 7, wE p * wE p = 48 := by
    let S : Finset (Fin 7) := {a, b₁, b₂, c, d₁, d₂}
    have hpt : ∀ p : Fin 7, p ∉ S → wE p = 0 := fun p hp => by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      simp [wE, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2]
    have hsub : ∑ p : Fin 7, wE p * wE p = ∑ p ∈ S, wE p * wE p := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro p _ hp; rw [hpt p hp]; ring
    rw [hsub]
    dsimp only [S]
    rw [Finset.sum_insert (by simp [hab1, hab2, hac, had1, had2]),
      Finset.sum_insert (by simp [hb1b2, hb1c, hb1d1, hb1d2]),
      Finset.sum_insert (by simp [hb2c, hb2d1, hb2d2]),
      Finset.sum_insert (by simp [hcd1, hcd2]),
      Finset.sum_pair hd1d2,
      hwE_vals.1, hwE_vals.2.1, hwE_vals.2.2.1, hwE_vals.2.2.2.1, hwE_vals.2.2.2.2.1, hwE_vals.2.2.2.2.2]
    norm_num
  have hpsd := pairCrossVec50_mminus_nonneg F wE 4 5 (-4) (-5)
    horb_ne.1 horb_ne.2.1 horb_ne.2.2.1 horb_ne.2.2.2.1 horb_ne.2.2.2.2.1 horb_ne.2.2.2.2.2 hq1 hq2
  dsimp only at hpsd
  rw [hwE_sum, hwE_sq,
    p2e_wE_sum_of_pair hab1 s₁ wE, p2e_wE_sum_of_pair hab2 s₂ wE,
    p2e_wE_sum_of_pair hcd1 t₁ wE, p2e_wE_sum_of_pair hcd2 t₂ wE,
    hwE_vals.1, hwE_vals.2.1, hwE_vals.2.2.1, hwE_vals.2.2.2.1, hwE_vals.2.2.2.2.1, hwE_vals.2.2.2.2.2] at hpsd
  have hz : (612 : ℤ) ≤
      576 * orbitQ F u₀ v₀ + 720 * orbitQ F u₀ v₁ + 720 * orbitQ F u₁ v₀ + 900 * orbitQ F u₁ v₁ := by
    linarith
  simp only [orbitQ] at hz
  exact_mod_cast hz

/-- **Theorem 4a (`p2_prism_pair_must_cross_disjoint` — Bonus Kernel 5: Disjoint `|∩| = 1` Pairs `∑ Q ≥ 2`):**
For **ANY** involution frame `F : InvolutionFrame G t` and **ANY** two disjoint `|∩| = 1`
`q₂`-pairs `P₁ = (orbitIdxUnord a b₁ s₁, orbitIdxUnord a b₂ s₂)` and
`P₂ = (orbitIdxUnord c d₁ t₁, orbitIdxUnord c d₂ t₂)` with `{a, b₁, b₂, c, d₁, d₂}` pairwise
distinct (`card = 6`), the cross-edge sum satisfies **`∑ Q(P₁, P₂) ≥ 2`**. -/
theorem p2_prism_pair_must_cross_disjoint (F : InvolutionFrame G t)
    {a b₁ b₂ c d₁ d₂ : Fin 7} (s₁ s₂ t₁ t₂ : Bool)
    (hdist : ({a, b₁, b₂, c, d₁, d₂} : Finset (Fin 7)).card = 6)
    (hq1 : IsOrbitQ2 F (orbitIdxUnord a b₁ s₁) (orbitIdxUnord a b₂ s₂))
    (hq2 : IsOrbitQ2 F (orbitIdxUnord c d₁ t₁) (orbitIdxUnord c d₂ t₂)) :
    2 ≤ orbitQNat F (orbitIdxUnord a b₁ s₁) (orbitIdxUnord c d₁ t₁) +
        orbitQNat F (orbitIdxUnord a b₁ s₁) (orbitIdxUnord c d₂ t₂) +
        orbitQNat F (orbitIdxUnord a b₂ s₂) (orbitIdxUnord c d₁ t₁) +
        orbitQNat F (orbitIdxUnord a b₂ s₂) (orbitIdxUnord c d₂ t₂) := by
  have hdist_sw1 : ({a, b₂, b₁, c, d₁, d₂} : Finset (Fin 7)).card = 6 := by
    have : ({a, b₂, b₁, c, d₁, d₂} : Finset (Fin 7)) = {a, b₁, b₂, c, d₁, d₂} := by
      ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
    rw [this]; exact hdist
  have hdist_sw2 : ({a, b₁, b₂, c, d₂, d₁} : Finset (Fin 7)).card = 6 := by
    have : ({a, b₁, b₂, c, d₂, d₁} : Finset (Fin 7)) = {a, b₁, b₂, c, d₁, d₂} := by
      ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
    rw [this]; exact hdist
  have hdist_sw12 : ({a, b₂, b₁, c, d₂, d₁} : Finset (Fin 7)).card = 6 := by
    have : ({a, b₂, b₁, c, d₂, d₁} : Finset (Fin 7)) = {a, b₁, b₂, c, d₁, d₂} := by
      ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
    rw [this]; exact hdist
  have h00 := p2_prism_disjoint_asym_bound F s₁ s₂ t₁ t₂ hdist hq1 hq2
  have h01 := p2_prism_disjoint_asym_bound F s₁ s₂ t₂ t₁ hdist_sw2 hq1 (isOrbitQ2_symm F hq2)
  have h10 := p2_prism_disjoint_asym_bound F s₂ s₁ t₁ t₂ hdist_sw1 (isOrbitQ2_symm F hq1) hq2
  have h11 := p2_prism_disjoint_asym_bound F s₂ s₁ t₂ t₁ hdist_sw12 (isOrbitQ2_symm F hq1) (isOrbitQ2_symm F hq2)
  set q00 := orbitQNat F (orbitIdxUnord a b₁ s₁) (orbitIdxUnord c d₁ t₁)
  set q01 := orbitQNat F (orbitIdxUnord a b₁ s₁) (orbitIdxUnord c d₂ t₂)
  set q10 := orbitQNat F (orbitIdxUnord a b₂ s₂) (orbitIdxUnord c d₁ t₁)
  set q11 := orbitQNat F (orbitIdxUnord a b₂ s₂) (orbitIdxUnord c d₂ t₂)
  by_contra hlt
  have h5 : (q00 = 0 ∧ q01 = 0 ∧ q10 = 0 ∧ q11 = 0) ∨
      (q00 = 1 ∧ q01 = 0 ∧ q10 = 0 ∧ q11 = 0) ∨
      (q00 = 0 ∧ q01 = 1 ∧ q10 = 0 ∧ q11 = 0) ∨
      (q00 = 0 ∧ q01 = 0 ∧ q10 = 1 ∧ q11 = 0) ∨
      (q00 = 0 ∧ q01 = 0 ∧ q10 = 0 ∧ q11 = 1) := by omega
  rcases h5 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> omega

/-- **Theorem 4b (`p2_prism_pair_must_cross_overlap_chain_mix` — Bonus Kernel 5: Share-1-Leaf, Chain, & Mix `∑ Q ≥ 1`):**
For **ANY** involution frame `F : InvolutionFrame G t`:
1. **Share-1-leaf:** `P₁` on `(a, b), (a, s)` and `P₂` on `(c, d), (c, s)` (`{a, b, c, d, s}` pairwise
   distinct) forces `1 ≤ ∑ Q(P₁, P₂)`;
2. **Chain:** `P₁` on `(a, b), (a, c)` and `P₂` on `(c, d₁), (c, d₂)` (`{a, b, c, d₁, d₂}` pairwise
   distinct) forces `Q((a, c), (c, d₁)) = 0 ∧ Q((a, c), (c, d₂)) = 0 ∧ 1 ≤ Q((a, b), (c, d₁)) + Q((a, b), (c, d₂))`;
3. **Mix (`|∩| = 1` + disjoint `|∩| = 0` `KG(7, 2)` pair):** `P₁` on `(a, b₁), (a, b₂)` and `P₂` on
   `(c₁, c₂), (d₁, d₂)` (all `7` indices `{a, b₁, b₂, c₁, c₂, d₁, d₂}` distinct) forces `1 ≤ ∑ Q(P₁, P₂)`. -/
theorem p2_prism_pair_must_cross_overlap_chain_mix (F : InvolutionFrame G t) :
    (∀ {a b c d s : Fin 7} (s₁ s₂ t₁ t₂ : Bool),
      ({a, b, c, d, s} : Finset (Fin 7)).card = 5 →
      IsOrbitQ2 F (orbitIdxUnord a b s₁) (orbitIdxUnord a s s₂) →
      IsOrbitQ2 F (orbitIdxUnord c d t₁) (orbitIdxUnord c s t₂) →
      1 ≤ orbitQNat F (orbitIdxUnord a b s₁) (orbitIdxUnord c d t₁) +
          orbitQNat F (orbitIdxUnord a b s₁) (orbitIdxUnord c s t₂) +
          orbitQNat F (orbitIdxUnord a s s₂) (orbitIdxUnord c d t₁) +
          orbitQNat F (orbitIdxUnord a s s₂) (orbitIdxUnord c s t₂)) ∧
    (∀ {a b c d₁ d₂ : Fin 7} (s₁ s₂ t₁ t₂ : Bool),
      ({a, b, c, d₁, d₂} : Finset (Fin 7)).card = 5 →
      IsOrbitQ2 F (orbitIdxUnord a b s₁) (orbitIdxUnord a c s₂) →
      IsOrbitQ2 F (orbitIdxUnord c d₁ t₁) (orbitIdxUnord c d₂ t₂) →
      orbitQNat F (orbitIdxUnord a c s₂) (orbitIdxUnord c d₁ t₁) = 0 ∧
      orbitQNat F (orbitIdxUnord a c s₂) (orbitIdxUnord c d₂ t₂) = 0 ∧
      1 ≤ orbitQNat F (orbitIdxUnord a b s₁) (orbitIdxUnord c d₁ t₁) +
          orbitQNat F (orbitIdxUnord a b s₁) (orbitIdxUnord c d₂ t₂)) ∧
    (∀ {a b₁ b₂ c₁ c₂ d₁ d₂ : Fin 7} (s₁ s₂ t₁ t₂ : Bool),
      ({a, b₁, b₂, c₁, c₂, d₁, d₂} : Finset (Fin 7)).card = 7 →
      IsOrbitQ2 F (orbitIdxUnord a b₁ s₁) (orbitIdxUnord a b₂ s₂) →
      IsOrbitQ2 F (orbitIdxUnord c₁ c₂ t₁) (orbitIdxUnord d₁ d₂ t₂) →
      1 ≤ orbitQNat F (orbitIdxUnord a b₁ s₁) (orbitIdxUnord c₁ c₂ t₁) +
          orbitQNat F (orbitIdxUnord a b₁ s₁) (orbitIdxUnord d₁ d₂ t₂) +
          orbitQNat F (orbitIdxUnord a b₂ s₂) (orbitIdxUnord c₁ c₂ t₁) +
          orbitQNat F (orbitIdxUnord a b₂ s₂) (orbitIdxUnord d₁ d₂ t₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Share-1-leaf: `[-2, -1, 2, 1; -2, -2, 2, 2]` (`0 ≤ 144 ∑ Q - 72`)
    intro a b c d s s₁ s₂ t₁ t₂ hdist hq1 hq2
    have ⟨⟨hab, hac, had, has⟩, hc4⟩ := p2e_card5_step hdist
    have ⟨⟨hbc, hbd, hbs⟩, hc3⟩ := p2e_card4_step hc4
    have ⟨⟨hcd, hcs⟩, hc2⟩ := p2e_card3_step hc3
    have hds : d ≠ s := p2e_card2_ne hc2
    let u₀ := orbitIdxUnord a b s₁
    let u₁ := orbitIdxUnord a s s₂
    let v₀ := orbitIdxUnord c d t₁
    let v₁ := orbitIdxUnord c s t₂
    have horb_ne : u₀ ≠ u₁ ∧ u₀ ≠ v₀ ∧ u₀ ≠ v₁ ∧ u₁ ≠ v₀ ∧ u₁ ≠ v₁ ∧ v₀ ≠ v₁ :=
      ⟨p2e_orbitIdxUnord_ne_of_pair_ne hab has s₁ s₂ (p2e_pair_ne_of_right hab.symm hbs),
       p2e_orbitIdxUnord_ne_of_pair_ne hab hcd s₁ t₁ (p2e_pair_ne_of_left hac had),
       p2e_orbitIdxUnord_ne_of_pair_ne hab hcs s₁ t₂ (p2e_pair_ne_of_left hac has),
       p2e_orbitIdxUnord_ne_of_pair_ne has hcd s₂ t₁ (p2e_pair_ne_of_left hac had),
       p2e_orbitIdxUnord_ne_of_pair_ne has hcs s₂ t₂ (p2e_pair_ne_of_left hac has),
       p2e_orbitIdxUnord_ne_of_pair_ne hcd hcs t₁ t₂ (p2e_pair_ne_of_right hcd.symm hds)⟩
    let wE : Fin 7 → ℤ := fun p =>
      (if p = a then -2 else 0) + (if p = b then -1 else 0) +
      (if p = c then 2 else 0) + (if p = d then 1 else 0)
    have hwE_sum : ∑ p : Fin 7, wE p = 0 := by
      simp only [wE, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
    have hwE_vals : wE a = -2 ∧ wE b = -1 ∧ wE c = 2 ∧ wE d = 1 ∧ wE s = 0 :=
      ⟨by simp [wE, hab, hac, had],
       by simp [wE, hab.symm, hbc, hbd],
       by simp [wE, hac.symm, hbc.symm, hcd],
       by simp [wE, had.symm, hbd.symm, hcd.symm],
       by simp [wE, has.symm, hbs.symm, hcs.symm, hds.symm]⟩
    have hwE_sq : ∑ p : Fin 7, wE p * wE p = 10 := by
      let S : Finset (Fin 7) := {a, b, c, d}
      have hsub : ∑ p : Fin 7, wE p * wE p = ∑ p ∈ S, wE p * wE p := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro p _ hp
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [wE, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
      rw [hsub]; dsimp only [S]
      rw [Finset.sum_insert (by simp [hab, hac, had]),
        Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_pair hcd,
        hwE_vals.1, hwE_vals.2.1, hwE_vals.2.2.1, hwE_vals.2.2.2.1]
      norm_num
    have hpsd := pairCrossVec50_mminus_nonneg F wE (-2) (-2) 2 2
      horb_ne.1 horb_ne.2.1 horb_ne.2.2.1 horb_ne.2.2.2.1 horb_ne.2.2.2.2.1 horb_ne.2.2.2.2.2 hq1 hq2
    dsimp only at hpsd
    rw [hwE_sum, hwE_sq,
      p2e_wE_sum_of_pair hab s₁ wE, p2e_wE_sum_of_pair has s₂ wE,
      p2e_wE_sum_of_pair hcd t₁ wE, p2e_wE_sum_of_pair hcs t₂ wE,
      hwE_vals.1, hwE_vals.2.1, hwE_vals.2.2.1, hwE_vals.2.2.2.1, hwE_vals.2.2.2.2] at hpsd
    have hz : (72 : ℤ) ≤ 144 * (orbitQ F u₀ v₀ + orbitQ F u₀ v₁ + orbitQ F u₁ v₀ + orbitQ F u₁ v₁) := by
      linarith
    have hnat : 72 ≤ 144 * (orbitQNat F u₀ v₀ + orbitQNat F u₀ v₁ + orbitQNat F u₁ v₀ + orbitQNat F u₁ v₁) := by
      simp only [orbitQ] at hz; exact_mod_cast hz
    dsimp only [u₀, u₁, v₀, v₁] at hnat
    omega
  · -- 2. Chain: Zero-Cross kills `Q(u₁, v₀) = Q(u₁, v₁) = 0`, and `[-4, -2, 2, 2, 2; -4, -3, 4, 4]` gives `0 ≤ 576(q₀₀ + q₀₁) - 14`
    intro a b c d₁ d₂ s₁ s₂ t₁ t₂ hdist hq1 hq2
    have ⟨⟨hab, hac, had1, had2⟩, hc4⟩ := p2e_card5_step hdist
    have ⟨⟨hbc, hbd1, hbd2⟩, hc3⟩ := p2e_card4_step hc4
    have ⟨⟨hcd1, hcd2⟩, hc2⟩ := p2e_card3_step hc3
    have hd1d2 : d₁ ≠ d₂ := p2e_card2_ne hc2
    let u₀ := orbitIdxUnord a b s₁
    let u₁ := orbitIdxUnord a c s₂
    let v₀ := orbitIdxUnord c d₁ t₁
    let v₁ := orbitIdxUnord c d₂ t₂
    have horb_ne : u₀ ≠ u₁ ∧ u₀ ≠ v₀ ∧ u₀ ≠ v₁ ∧ u₁ ≠ v₀ ∧ u₁ ≠ v₁ ∧ v₀ ≠ v₁ :=
      ⟨p2e_orbitIdxUnord_ne_of_pair_ne hab hac s₁ s₂ (p2e_pair_ne_of_right hab.symm hbc),
       p2e_orbitIdxUnord_ne_of_pair_ne hab hcd1 s₁ t₁ (p2e_pair_ne_of_left hac had1),
       p2e_orbitIdxUnord_ne_of_pair_ne hab hcd2 s₁ t₂ (p2e_pair_ne_of_left hac had2),
       p2e_orbitIdxUnord_ne_of_pair_ne hac hcd1 s₂ t₁ (p2e_pair_ne_of_left hac had1),
       p2e_orbitIdxUnord_ne_of_pair_ne hac hcd2 s₂ t₂ (p2e_pair_ne_of_left hac had2),
       p2e_orbitIdxUnord_ne_of_pair_ne hcd1 hcd2 t₁ t₂ (p2e_pair_ne_of_right hcd1.symm hd1d2)⟩
    have hzc := (p2_indexSharing_q2_zero_other_touching F
      ((p2e_orbitTouch_orbitIdxUnord hcd1 t₁).mpr (Or.inl rfl))
      ((p2e_orbitTouch_orbitIdxUnord hcd2 t₂).mpr (Or.inl rfl)) hq2).2
      u₁ ((p2e_orbitTouch_orbitIdxUnord hac s₂).mpr (Or.inr rfl))
      horb_ne.2.2.2.1 horb_ne.2.2.2.2.1
    have hq10 : orbitQNat F u₁ v₀ = 0 := hzc.1
    have hq11 : orbitQNat F u₁ v₁ = 0 := hzc.2.1
    let wE : Fin 7 → ℤ := fun p =>
      (if p = a then -4 else 0) + (if p = b then -2 else 0) +
      (if p = c then 2 else 0) + (if p = d₁ then 2 else 0) + (if p = d₂ then 2 else 0)
    have hwE_sum : ∑ p : Fin 7, wE p = 0 := by
      simp only [wE, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
    have hwE_vals : wE a = -4 ∧ wE b = -2 ∧ wE c = 2 ∧ wE d₁ = 2 ∧ wE d₂ = 2 :=
      ⟨by simp [wE, hab, hac, had1, had2],
       by simp [wE, hab.symm, hbc, hbd1, hbd2],
       by simp [wE, hac.symm, hbc.symm, hcd1, hcd2],
       by simp [wE, had1.symm, hbd1.symm, hcd1.symm, hd1d2],
       by simp [wE, had2.symm, hbd2.symm, hcd2.symm, hd1d2.symm]⟩
    have hwE_sq : ∑ p : Fin 7, wE p * wE p = 32 := by
      let S : Finset (Fin 7) := {a, b, c, d₁, d₂}
      have hsub : ∑ p : Fin 7, wE p * wE p = ∑ p ∈ S, wE p * wE p := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro p _ hp
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [wE, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]
      rw [hsub]; dsimp only [S]
      rw [Finset.sum_insert (by simp [hab, hac, had1, had2]),
        Finset.sum_insert (by simp [hbc, hbd1, hbd2]),
        Finset.sum_insert (by simp [hcd1, hcd2]),
        Finset.sum_pair hd1d2,
        hwE_vals.1, hwE_vals.2.1, hwE_vals.2.2.1, hwE_vals.2.2.2.1, hwE_vals.2.2.2.2]
      norm_num
    have hpsd := pairCrossVec50_mminus_nonneg F wE (-4) (-3) 4 4
      horb_ne.1 horb_ne.2.1 horb_ne.2.2.1 horb_ne.2.2.2.1 horb_ne.2.2.2.2.1 horb_ne.2.2.2.2.2 hq1 hq2
    dsimp only at hpsd
    rw [hwE_sum, hwE_sq,
      p2e_wE_sum_of_pair hab s₁ wE, p2e_wE_sum_of_pair hac s₂ wE,
      p2e_wE_sum_of_pair hcd1 t₁ wE, p2e_wE_sum_of_pair hcd2 t₂ wE,
      hwE_vals.1, hwE_vals.2.1, hwE_vals.2.2.1, hwE_vals.2.2.2.1, hwE_vals.2.2.2.2,
      show orbitQ F u₁ v₀ = 0 from by simp [orbitQ, hq10],
      show orbitQ F u₁ v₁ = 0 from by simp [orbitQ, hq11]] at hpsd
    have hz : (14 : ℤ) ≤ 576 * (orbitQ F u₀ v₀ + orbitQ F u₀ v₁) := by linarith
    have hnat : 14 ≤ 576 * (orbitQNat F u₀ v₀ + orbitQNat F u₀ v₁) := by
      simp only [orbitQ] at hz; exact_mod_cast hz
    dsimp only [u₀, u₁, v₀, v₁] at hq10 hq11 hnat
    exact ⟨hq10, hq11, by omega⟩
  · -- 3. Mix (`|∩| = 1` + disjoint `KG(7, 2)`): `[-2, -1, -1, 1, 1, 1, 1; -2, -2, 2, 2]` (`0 ≤ 144 ∑ Q - 72`)
    intro a b₁ b₂ c₁ c₂ d₁ d₂ s₁ s₂ t₁ t₂ hdist hq1 hq2
    have ⟨⟨hab1, hab2, hac1, hac2, had1, had2⟩, hc6⟩ := p2e_card7_step hdist
    have ⟨⟨hb1b2, hb1c1, hb1c2, hb1d1, hb1d2⟩, hc5⟩ := p2e_card6_step hc6
    have ⟨⟨hb2c1, hb2c2, hb2d1, hb2d2⟩, hc4⟩ := p2e_card5_step hc5
    have ⟨⟨hc1c2, hc1d1, hc1d2⟩, hc3⟩ := p2e_card4_step hc4
    have ⟨⟨hc2d1, hc2d2⟩, hc2⟩ := p2e_card3_step hc3
    have hd1d2 : d₁ ≠ d₂ := p2e_card2_ne hc2
    let u₀ := orbitIdxUnord a b₁ s₁
    let u₁ := orbitIdxUnord a b₂ s₂
    let v₀ := orbitIdxUnord c₁ c₂ t₁
    let v₁ := orbitIdxUnord d₁ d₂ t₂
    have horb_ne : u₀ ≠ u₁ ∧ u₀ ≠ v₀ ∧ u₀ ≠ v₁ ∧ u₁ ≠ v₀ ∧ u₁ ≠ v₁ ∧ v₀ ≠ v₁ :=
      ⟨p2e_orbitIdxUnord_ne_of_pair_ne hab1 hab2 s₁ s₂ (p2e_pair_ne_of_right hab1.symm hb1b2),
       p2e_orbitIdxUnord_ne_of_pair_ne hab1 hc1c2 s₁ t₁ (p2e_pair_ne_of_left hac1 hac2),
       p2e_orbitIdxUnord_ne_of_pair_ne hab1 hd1d2 s₁ t₂ (p2e_pair_ne_of_left had1 had2),
       p2e_orbitIdxUnord_ne_of_pair_ne hab2 hc1c2 s₂ t₁ (p2e_pair_ne_of_left hac1 hac2),
       p2e_orbitIdxUnord_ne_of_pair_ne hab2 hd1d2 s₂ t₂ (p2e_pair_ne_of_left had1 had2),
       p2e_orbitIdxUnord_ne_of_pair_ne hc1c2 hd1d2 t₁ t₂ (p2e_pair_ne_of_left hc1d1 hc1d2)⟩
    -- All `7` indices fill `Fin 7`: `wE p = -2` at `a`, `-1` at `b₁, b₂`, `+1` on the remaining `4`!
    let wE : Fin 7 → ℤ := fun p =>
      1 + (if p = a then -3 else 0) + (if p = b₁ then -2 else 0) + (if p = b₂ then -2 else 0)
    have hwE_vals : wE a = -2 ∧ wE b₁ = -1 ∧ wE b₂ = -1 ∧
        wE c₁ = 1 ∧ wE c₂ = 1 ∧ wE d₁ = 1 ∧ wE d₂ = 1 :=
      ⟨by simp [wE, hab1, hab2],
       by simp [wE, hab1.symm, hb1b2],
       by simp [wE, hab2.symm, hb1b2.symm],
       by simp [wE, hac1.symm, hb1c1.symm, hb2c1.symm],
       by simp [wE, hac2.symm, hb1c2.symm, hb2c2.symm],
       by simp [wE, had1.symm, hb1d1.symm, hb2d1.symm],
       by simp [wE, had2.symm, hb1d2.symm, hb2d2.symm]⟩
    have hwE_sum : ∑ p : Fin 7, wE p = 0 := by
      simp only [wE, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    have hwE_sq : ∑ p : Fin 7, wE p * wE p = 10 := by
      have hsq_pt : ∀ p : Fin 7, wE p * wE p = 1 + (if p = a then 3 else 0) := fun p => by
        by_cases ha : p = a
        · subst ha; rw [hwE_vals.1]; norm_num
        · by_cases hb1 : p = b₁
          · subst hb1; rw [hwE_vals.2.1]; simp [ha]
          · by_cases hb2 : p = b₂
            · subst hb2; rw [hwE_vals.2.2.1]; simp [ha]
            · simp [wE, ha, hb1, hb2]
      simp only [hsq_pt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    have hpsd := pairCrossVec50_mminus_nonneg F wE (-2) (-2) 2 2
      horb_ne.1 horb_ne.2.1 horb_ne.2.2.1 horb_ne.2.2.2.1 horb_ne.2.2.2.2.1 horb_ne.2.2.2.2.2 hq1 hq2
    dsimp only at hpsd
    rw [hwE_sum, hwE_sq,
      p2e_wE_sum_of_pair hab1 s₁ wE, p2e_wE_sum_of_pair hab2 s₂ wE,
      p2e_wE_sum_of_pair hc1c2 t₁ wE, p2e_wE_sum_of_pair hd1d2 t₂ wE,
      hwE_vals.1, hwE_vals.2.1, hwE_vals.2.2.1, hwE_vals.2.2.2.1, hwE_vals.2.2.2.2.1,
      hwE_vals.2.2.2.2.2.1, hwE_vals.2.2.2.2.2.2] at hpsd
    have hz : (72 : ℤ) ≤ 144 * (orbitQ F u₀ v₀ + orbitQ F u₀ v₁ + orbitQ F u₁ v₀ + orbitQ F u₁ v₁) := by
      linarith
    have hnat : 72 ≤ 144 * (orbitQNat F u₀ v₀ + orbitQNat F u₀ v₁ + orbitQNat F u₁ v₀ + orbitQNat F u₁ v₁) := by
      simp only [orbitQ] at hz; exact_mod_cast hz
    dsimp only [u₀, u₁, v₀, v₁] at hnat
    omega

end Theorem4PrismPairMustCross

end Graphs.Conway99
