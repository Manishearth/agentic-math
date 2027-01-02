import Graphs.Conway99.P2KGPairMMinus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 `p = 2` Extra `KG(7, 2)` `M_-` Cuts, Mixed Binary Clauses, `C₄`-Mate Exclusions & `3`-Pair Must-Crosses (`V5-11` Extra)

Formalizes all remaining `#1551` Mission A2 `[PROVED-ZC]` cuts backing Wave 50c in pure integer
arithmetic (**zero floating point, zero `ℝ`, zero `√2`, zero `native_decide`, zero `sorry`,
zero extra axioms, zero edits to existing proofs**), unconditionally on **EVERY** involution
frame `F : InvolutionFrame G t` (no `G_{L₂(3)} = ∅` or `n₁ = 0` assumption required):

1. **`|S₁ ∩ S₂| = 3` `KG` `2`-pair cut (`p2_kg_inter3_sumQ_le_two`):**
   Any two disjoint `KG(7, 2)` `q₂`-pairs `P₁, P₂` whose `4`-element index supports share `3`
   indices satisfy `412 - 144 ∑ Q(P₁, P₂) ≥ 0` (witness `[1, 1_{I₃}; 2, 2, 2, 2]`), forcing
   **`∑ Q(P₁, P₂) ≤ 2`** (`5 / 16` patterns dead).
2. **`|S₁ ∩ S₂| = 2`, no shared `K₇`-edge `KG` `2`-pair cut (`p2_kg_inter2_no_shared_edge_sumQ_le_two`):**
   Both symmetry classes (`Type 2A`: `(01, 23) + (04, 15)` / `(02, 45)`, and `Type 2B` balanced:
   `(01, 23) + (04, 25)`) satisfy **`∑ Q(P₁, P₂) ≤ 2`** (`5 / 16` patterns dead).
3. **`|S₁ ∩ S₂| = 2` shared `K₇`-edge & `|S₁ ∩ S₂| = 1` cuts (`p2_kg_inter2_shared_edge_and_inter1_cuts`):**
   - Shared `K₇`-edge (`pair(u₁) = pair(u₂)`): `w = [4, 3,3,1,1,1,1,0; 3,2,3,2]` kills all `3`
     `wt = 3` patterns with `Q(u₁, u₂) = 1` (`-80 / -8`), forcing
     `Q(u₁, u₂) = 1 ⇒ Q(u₁, v₂) + Q(v₁, u₂) + Q(v₁, v₂) ≤ 1` (`4 / 16` dead with `K_{2,2}` ban);
   - `|S₁ ∩ S₂| = 1`: `∑ Q(P₁, P₂) ≤ 3` (`1 / 16` dead via `p2_universal_k22_ban`).
4. **Mixed `(|∩| = 1) + (|∩| = 0)` `2`-pair binary clauses (`p2_mixed_share1_kg_binary_cuts`):**
   For `P₁ = (01, 02)` and any `P₂ ∈ {(O01, 23), (O01, 34), (03, 12), (03, 14)}`, proves
   **`orbitQNat F u₁ v₂ + orbitQNat F v₁ v₂ ≤ 1`** via exact integer `M_-` witnesses (NO `ZeroCross`).
5. **Single `KG`-pair `C₄`-triangle-mate exclusions (`p2_single_kg_c4_mate_exclusions`):**
   For ANY `KG(7, 2)` `q₂`-pair `P = (u, v)` on `T = S(P)` (`|T| = 4`) and ANY two distinct common
   `Q = 1` neighbor orbits `w₁ ≠ w₂`:
   - `pair(w₁) = pair(w₂)` meeting `T` once is impossible (`-20`);
   - `pair(w₁) ⊆ T` and `|pair(w₂) ∩ T| ≥ 1` is impossible (all `10` subcases unified by `3`
     exact witnesses: `-20`, `-56`, `-14`), forcing **`pair(w₁) ⊆ T ⇒ Disjoint pair(w₂) T`**
     (`pair(w₂) ⊆ Fin 7 \ T`, leaving only `6` orbits!).
6. **Pure-`KG` `3`-pair must-crosses (`p2_kg_three_pair_must_cross`):**
   - Any `2` `KG`-pairs on `T₁` (`|T₁| = 4`) + `1` `KG`-pair on `T₂` (`|T₂| = 4, |T₁ ∩ T₂| = 1`)
     satisfy **`1 ≤ Q(P₁ ∪ P₂, P₃)`** (`[0; 0,2,2,2,-2,-2,-2; 2,2,2,2,-3,-3]`, `-20`);
   - `{(01, 23), (O01, 24), (34, 56)}` satisfies **`1 ≤ Q(P₁ ∪ P₂, P₃)`**
     (`[0; 7,7,5,-3,-3,-6,-6; 8,5,8,5,-10,-11]`, `-18`).
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section P2KGExtraDefs

/-- Generic `50`-coordinate `V_+` vector supported on `v₀` (`w0`), `G₁` (`g : Fin 7 → ℤ`), and
`m` orbits `o : Fin m → Fin 42` with weights `c : Fin m → ℤ`. -/
def vPlusSupportVec50 {m : ℕ} (w0 : ℤ) (g : Fin 7 → ℤ) (o : Fin m → Fin 42)
    (c : Fin m → ℤ) (x : Fin 50) : ℤ :=
  match p2IdxEquiv.symm x with
  | Sum.inl () => w0
  | Sum.inr (Sum.inl p) => g p
  | Sum.inr (Sum.inr w) => ∑ i : Fin m, if w = o i then c i else 0

/-- Support `S(u, v) = {orbitI u, orbitJ u} ∪ {orbitI v, orbitJ v} ⊆ Fin 7` of a `q₂`-pair. -/
def orbitPairSupp (u v : Fin 42) : Finset (Fin 7) :=
  ({orbitI u, orbitJ u} : Finset (Fin 7)) ∪ {orbitI v, orbitJ v}

/-- Edge-pair `{orbitI u, orbitJ u} ⊆ Fin 7` of an orbit `u : Fin 42`. -/
def orbitEdgePair (u : Fin 42) : Finset (Fin 7) :=
  {orbitI u, orbitJ u}

private lemma kge_sum_fin50 (f : Fin 50 → ℤ) :
    ∑ x : Fin 50, f x =
      f 0 + (∑ p : Fin 7, f ⟨p.val + 1, by omega⟩) +
        (∑ u : Fin 42, f ⟨u.val + 8, by omega⟩) := by
  rw [← Fintype.sum_equiv p2IdxEquiv (fun c => f (p2IdxEquiv c)) f (fun _ => rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]
  rfl

private lemma kge_g_sum_of_edgePair {g : Fin 7 → ℤ} {u : Fin 42} {p q : Fin 7} (hpq : p ≠ q)
    (h : orbitEdgePair u = {p, q}) :
    g (orbitI u) + g (orbitJ u) = g p + g q := by
  have h1 := Finset.sum_pair (f := g) (orbitI_ne_orbitJ u)
  have h2 := Finset.sum_pair (f := g) hpq
  change ∑ x ∈ orbitEdgePair u, g x = g (orbitI u) + g (orbitJ u) at h1
  rw [← h1, h, h2]

private lemma kge_g_sum_of_pairSupp {g : Fin 7 → ℤ} {u v : Fin 42} {T : Finset (Fin 7)}
    (hT : T.card = 4) (h : orbitPairSupp u v = T) :
    (g (orbitI u) + g (orbitJ u)) + (g (orbitI v) + g (orbitJ v)) = ∑ p ∈ T, g p := by
  have hu2 : (orbitEdgePair u).card = 2 := Finset.card_pair (orbitI_ne_orbitJ u)
  have hv2 : (orbitEdgePair v).card = 2 := Finset.card_pair (orbitI_ne_orbitJ v)
  have hcard := Finset.card_union_add_card_inter (orbitEdgePair u) (orbitEdgePair v)
  have hun : orbitEdgePair u ∪ orbitEdgePair v = T := h
  rw [hun, hT, hu2, hv2] at hcard
  have hdisj : Disjoint (orbitEdgePair u) (orbitEdgePair v) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
  rw [← hun, Finset.sum_union hdisj, orbitEdgePair, orbitEdgePair,
    Finset.sum_pair (orbitI_ne_orbitJ u), Finset.sum_pair (orbitI_ne_orbitJ v)]

private lemma kge_fin4_inj {u₀ u₁ u₂ u₃ : Fin 42}
    (h4 : ({u₀, u₁, u₂, u₃} : Finset (Fin 42)).card = 4) :
    Function.Injective (![u₀, u₁, u₂, u₃] : Fin 4 → Fin 42) := by
  have h1 : u₀ ∉ ({u₁, u₂, u₃} : Finset (Fin 42)) ∧ ({u₁, u₂, u₃} : Finset (Fin 42)).card = 3 := by
    by_cases hm : u₀ ∈ ({u₁, u₂, u₃} : Finset (Fin 42))
    · rw [Finset.insert_eq_of_mem hm] at h4
      have hle : ({u₁, u₂, u₃} : Finset (Fin 42)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      omega
    · rw [Finset.card_insert_of_notMem hm] at h4; exact ⟨hm, by omega⟩
  have h2 : u₁ ∉ ({u₂, u₃} : Finset (Fin 42)) ∧ ({u₂, u₃} : Finset (Fin 42)).card = 2 := by
    by_cases hm : u₁ ∈ ({u₂, u₃} : Finset (Fin 42))
    · rw [Finset.insert_eq_of_mem hm] at h1
      have hle : ({u₂, u₃} : Finset (Fin 42)).card ≤ 2 := Finset.card_le_two
      omega
    · rw [Finset.card_insert_of_notMem hm] at h1; exact ⟨hm, by omega⟩
  have h3 : u₂ ≠ u₃ := fun heq => by subst heq; simp at h2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · exact (h1.1.1 hij).elim
  · exact (h1.1.2.1 hij).elim
  · exact (h1.1.2.2 hij).elim
  · exact (h1.1.1 hij.symm).elim
  · exact (h2.1.1 hij).elim
  · exact (h2.1.2 hij).elim
  · exact (h1.1.2.1 hij.symm).elim
  · exact (h2.1.1 hij.symm).elim
  · exact (h3 hij).elim
  · exact (h1.1.2.2 hij.symm).elim
  · exact (h2.1.2 hij.symm).elim
  · exact (h3 hij.symm).elim

section FrameEvaluator

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

private lemma kge_vPlusAdjMul_0 (F : InvolutionFrame G t) (y : Fin 50 → ℤ) :
    F.vPlusAdjMul y 0 = 2 * ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ := by
  rw [InvolutionFrame.vPlusAdjMul, kge_sum_fin50, Finset.mul_sum]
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

private lemma kge_vPlusAdjMul_edge (F : InvolutionFrame G t) (y : Fin 50 → ℤ) (p : Fin 7) :
    F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ =
      2 * (y 0 + y ⟨p.val + 1, by omega⟩ +
        ∑ u : Fin 42, if orbitTouch p u then y ⟨u.val + 8, by omega⟩ else 0) := by
  rw [InvolutionFrame.vPlusAdjMul, kge_sum_fin50]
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

private lemma kge_vPlusAdjMul_orb (F : InvolutionFrame G t) (y : Fin 50 → ℤ) (w : Fin 42) :
    F.vPlusAdjMul y ⟨w.val + 8, by omega⟩ =
      2 * (y ⟨(orbitI w).val + 1, by omega⟩ + y ⟨(orbitJ w).val + 1, by omega⟩ +
        ∑ u : Fin 42, orbitQ F w u * y ⟨u.val + 8, by omega⟩) := by
  rw [InvolutionFrame.vPlusAdjMul, kge_sum_fin50]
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

/-- **Master Pure-`ℤ` `V_+` `M_-` Quadratic Evaluator** for any `m` distinct orbits `o : Fin m → Fin 42`. -/
private lemma vPlusMMinusQuad_supportVec_nonneg (F : InvolutionFrame G t) {m : ℕ}
    (w0 : ℤ) (g : Fin 7 → ℤ) {o : Fin m → Fin 42} (ho : Function.Injective o) (c : Fin m → ℤ) :
    0 ≤
      27 * (w0 * w0 + 2 * (∑ p : Fin 7, g p * g p) + 2 * (∑ i : Fin m, c i * c i)) -
      9 * (4 * w0 * (∑ p : Fin 7, g p) + 2 * (∑ p : Fin 7, g p * g p) +
           4 * (∑ i : Fin m, c i * (g (orbitI (o i)) + g (orbitJ (o i)))) +
           2 * (∑ i : Fin m, ∑ j : Fin m, orbitQ F (o i) (o j) * c i * c j)) +
      (w0 + 2 * (∑ p : Fin 7, g p) + 2 * (∑ i : Fin m, c i)) *
      (w0 + 2 * (∑ p : Fin 7, g p) + 2 * (∑ i : Fin m, c i)) := by
  let y := vPlusSupportVec50 w0 g o c
  have hy0 : y 0 = w0 := by
    have hs : p2IdxEquiv.symm 0 = Sum.inl () := p2IdxEquiv.symm_apply_apply (Sum.inl ())
    simp [y, vPlusSupportVec50, hs]
  have hy_e : ∀ p : Fin 7, y ⟨p.val + 1, by omega⟩ = g p := fun p => by
    have hs : p2IdxEquiv.symm ⟨p.val + 1, by omega⟩ = Sum.inr (Sum.inl p) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inl p))
    simp [y, vPlusSupportVec50, hs]
  have hy_o : ∀ w : Fin 42, y ⟨w.val + 8, by omega⟩ = ∑ i : Fin m, if w = o i then c i else 0 := fun w => by
    have hs : p2IdxEquiv.symm ⟨w.val + 8, by omega⟩ = Sum.inr (Sum.inr w) :=
      p2IdxEquiv.symm_apply_apply (Sum.inr (Sum.inr w))
    simp [y, vPlusSupportVec50, hs]
  have hy_oi : ∀ i : Fin m, y ⟨(o i).val + 8, by omega⟩ = c i := fun i => by
    rw [hy_o (o i), Finset.sum_eq_single i]
    · simp
    · intro j _ hji; exact ite_eq_right (fun h => hji (ho h).symm)
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have hsum_orb : ∀ f : Fin 42 → ℤ,
      ∑ w : Fin 42, f w * y ⟨w.val + 8, by omega⟩ = ∑ i : Fin m, f (o i) * c i := fun f => by
    simp_rw [hy_o, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpt : ∀ w : Fin 42, f w * (if w = o i then c i else 0) =
        if w = o i then f (o i) * c i else 0 := fun w => by
      by_cases h : w = o i
      · subst h; simp
      · simp [h]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hlin : p2LinearSum y = w0 + 2 * (∑ p : Fin 7, g p) + 2 * (∑ i : Fin m, c i) := by
    rw [p2LinearSum, kge_sum_fin50, hy0]
    have h0 : p2Weight 0 * w0 = w0 := by simp [p2Weight]
    have h1 : ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩ =
        2 * ∑ p : Fin 7, g p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [hy_e p]; simp [p2Weight]
    have h2 : ∑ w : Fin 42, p2Weight ⟨w.val + 8, by omega⟩ * y ⟨w.val + 8, by omega⟩ =
        2 * ∑ i : Fin m, c i := by
      have hrew : ∀ w : Fin 42, p2Weight ⟨w.val + 8, by omega⟩ * y ⟨w.val + 8, by omega⟩ =
          (2 : ℤ) * y ⟨w.val + 8, by omega⟩ := fun w => by simp [p2Weight]
      simp_rw [hrew, hsum_orb (fun _ => (2 : ℤ)), Finset.mul_sum]
    rw [h0, h1, h2]
  have hgram : p2GramQuad y =
      w0 * w0 + 2 * (∑ p : Fin 7, g p * g p) + 2 * (∑ i : Fin m, c i * c i) := by
    rw [p2GramQuad, kge_sum_fin50, hy0]
    have h0 : p2Weight 0 * (w0 * w0) = w0 * w0 := by simp [p2Weight]
    have h1 : ∑ p : Fin 7, p2Weight ⟨p.val + 1, by omega⟩ *
        (y ⟨p.val + 1, by omega⟩ * y ⟨p.val + 1, by omega⟩) = 2 * ∑ p : Fin 7, g p * g p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [hy_e p]; simp [p2Weight]
    have h2 : ∑ w : Fin 42, p2Weight ⟨w.val + 8, by omega⟩ *
        (y ⟨w.val + 8, by omega⟩ * y ⟨w.val + 8, by omega⟩) = 2 * ∑ i : Fin m, c i * c i := by
      have hrew : ∀ w : Fin 42, p2Weight ⟨w.val + 8, by omega⟩ *
          (y ⟨w.val + 8, by omega⟩ * y ⟨w.val + 8, by omega⟩) =
          (2 * y ⟨w.val + 8, by omega⟩) * y ⟨w.val + 8, by omega⟩ := fun w => by
        simp only [p2Weight, show w.val + 8 ≠ 0 by omega, ↓reduceIte]; ring
      simp_rw [hrew, hsum_orb (fun w => 2 * y ⟨w.val + 8, by omega⟩), hy_oi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h0, h1, h2]
  have hquad : F.vPlusAdjQuad y =
      4 * w0 * (∑ p : Fin 7, g p) + 2 * (∑ p : Fin 7, g p * g p) +
      4 * (∑ i : Fin m, c i * (g (orbitI (o i)) + g (orbitJ (o i)))) +
      2 * (∑ i : Fin m, ∑ j : Fin m, orbitQ F (o i) (o j) * c i * c j) := by
    rw [InvolutionFrame.vPlusAdjQuad, kge_sum_fin50, hy0, kge_vPlusAdjMul_0]
    have h0 : w0 * (2 * ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩) = 2 * w0 * ∑ p : Fin 7, g p := by
      simp_rw [hy_e]; ring
    have h1 : ∑ p : Fin 7, y ⟨p.val + 1, by omega⟩ * F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ =
        2 * w0 * (∑ p : Fin 7, g p) + 2 * (∑ p : Fin 7, g p * g p) +
        2 * (∑ i : Fin m, c i * (g (orbitI (o i)) + g (orbitJ (o i)))) := by
      have hpt : ∀ p : Fin 7, y ⟨p.val + 1, by omega⟩ * F.vPlusAdjMul y ⟨p.val + 1, by omega⟩ =
          2 * w0 * g p + 2 * (g p * g p) +
          2 * (g p * ∑ i : Fin m, (if orbitTouch p (o i) then (1 : ℤ) else 0) * c i) := fun p => by
        rw [kge_vPlusAdjMul_edge, hy0, hy_e p]
        have ht : ∑ w : Fin 42, (if orbitTouch p w then y ⟨w.val + 8, by omega⟩ else 0) =
            ∑ i : Fin m, (if orbitTouch p (o i) then (1 : ℤ) else 0) * c i := by
          have hr : ∀ w : Fin 42, (if orbitTouch p w then y ⟨w.val + 8, by omega⟩ else 0) =
              (if orbitTouch p w then (1 : ℤ) else 0) * y ⟨w.val + 8, by omega⟩ := fun w => by
            split_ifs <;> ring
          simp_rw [hr, hsum_orb (fun w => if orbitTouch p w then (1 : ℤ) else 0)]
        rw [ht]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      have hcross : ∑ p : Fin 7, g p * ∑ i : Fin m, (if orbitTouch p (o i) then (1 : ℤ) else 0) * c i =
          ∑ i : Fin m, c i * (g (orbitI (o i)) + g (orbitJ (o i))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hinner : ∀ p : Fin 7, g p * ((if orbitTouch p (o i) then (1 : ℤ) else 0) * c i) =
            if p ∈ ({orbitI (o i), orbitJ (o i)} : Finset (Fin 7)) then c i * g p else 0 := fun p => by
          have hiff : orbitTouch p (o i) = true ↔
              p ∈ ({orbitI (o i), orbitJ (o i)} : Finset (Fin 7)) := by
            rw [orbitTouch_iff]; simp [eq_comm]
          by_cases hm : p ∈ ({orbitI (o i), orbitJ (o i)} : Finset (Fin 7))
          · rw [ite_eq_left (hiff.mpr hm), ite_eq_left hm]; ring
          · have hnf : ¬ orbitTouch p (o i) = true := fun h => hm (hiff.mp h)
            rw [ite_eq_right hnf, ite_eq_right hm]; ring
        simp_rw [hinner, ← Finset.sum_filter]
        have hflt : (Finset.univ : Finset (Fin 7)).filter
            (fun p => p ∈ ({orbitI (o i), orbitJ (o i)} : Finset (Fin 7))) =
            {orbitI (o i), orbitJ (o i)} := by ext p; simp
        rw [hflt, Finset.sum_pair (orbitI_ne_orbitJ (o i))]; ring
      rw [hcross]
    have h2 : ∑ w : Fin 42, y ⟨w.val + 8, by omega⟩ * F.vPlusAdjMul y ⟨w.val + 8, by omega⟩ =
        2 * (∑ i : Fin m, c i * (g (orbitI (o i)) + g (orbitJ (o i)))) +
        2 * (∑ i : Fin m, ∑ j : Fin m, orbitQ F (o i) (o j) * c i * c j) := by
      have hcomm : ∀ w : Fin 42, y ⟨w.val + 8, by omega⟩ * F.vPlusAdjMul y ⟨w.val + 8, by omega⟩ =
          F.vPlusAdjMul y ⟨w.val + 8, by omega⟩ * y ⟨w.val + 8, by omega⟩ := fun w => mul_comm _ _
      simp_rw [hcomm, hsum_orb (fun w => F.vPlusAdjMul y ⟨w.val + 8, by omega⟩)]
      have hpt : ∀ i : Fin m, F.vPlusAdjMul y ⟨(o i).val + 8, by omega⟩ * c i =
          2 * (c i * (g (orbitI (o i)) + g (orbitJ (o i)))) +
          2 * ∑ j : Fin m, orbitQ F (o i) (o j) * c i * c j := fun i => by
        rw [kge_vPlusAdjMul_orb, hy_e, hy_e, hsum_orb (fun x => orbitQ F (o i) x)]
        have hmul : 2 * (∑ j : Fin m, orbitQ F (o i) (o j) * c j) * c i =
            2 * ∑ j : Fin m, orbitQ F (o i) (o j) * c i * c j := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        linarith
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h0, h1, h2]; ring
  have hpsd := (p2_vplus_mminus_psd_and_kernel_lift F y).1
  rw [InvolutionFrame.vPlusMMinusQuad, hgram, hquad, hlin] at hpsd
  exact hpsd

/-- Specialized `m = 4` helper: given `4` distinct orbits `u₀, u₁, u₂, u₃` with `o = ![u₀, u₁, u₂, u₃]`,
expands the `4 × 4` `orbitQ` sum into the `6` symmetric pairs (no `let` binders so `rw` works cleanly). -/
private lemma kge_eval4_nonneg (F : InvolutionFrame G t)
    (w0 : ℤ) (g : Fin 7 → ℤ) {u₀ u₁ u₂ u₃ : Fin 42}
    (h4 : ({u₀, u₁, u₂, u₃} : Finset (Fin 42)).card = 4)
    (c₀ c₁ c₂ c₃ : ℤ) :
    0 ≤ 27 * (w0 * w0 + 2 * (∑ p : Fin 7, g p * g p) + 2 * (c₀ * c₀ + c₁ * c₁ + c₂ * c₂ + c₃ * c₃)) -
        9 * (4 * w0 * (∑ p : Fin 7, g p) + 2 * (∑ p : Fin 7, g p * g p) +
             4 * (c₀ * (g (orbitI u₀) + g (orbitJ u₀)) + c₁ * (g (orbitI u₁) + g (orbitJ u₁)) +
                  c₂ * (g (orbitI u₂) + g (orbitJ u₂)) + c₃ * (g (orbitI u₃) + g (orbitJ u₃))) +
             4 * (c₀ * c₁ * orbitQ F u₀ u₁ + c₀ * c₂ * orbitQ F u₀ u₂ +
                  c₀ * c₃ * orbitQ F u₀ u₃ + c₁ * c₂ * orbitQ F u₁ u₂ +
                  c₁ * c₃ * orbitQ F u₁ u₃ + c₂ * c₃ * orbitQ F u₂ u₃)) +
        (w0 + 2 * (∑ p : Fin 7, g p) + 2 * (c₀ + c₁ + c₂ + c₃)) *
        (w0 + 2 * (∑ p : Fin 7, g p) + 2 * (c₀ + c₁ + c₂ + c₃)) := by
  have h := vPlusMMinusQuad_supportVec_nonneg F w0 g (kge_fin4_inj h4) ![c₀, c₁, c₂, c₃]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    orbitQ_self_eq_zero, orbitQ_symm F u₁ u₀, orbitQ_symm F u₂ u₀, orbitQ_symm F u₃ u₀,
    orbitQ_symm F u₂ u₁, orbitQ_symm F u₃ u₁, orbitQ_symm F u₃ u₂] at h
  linarith

private lemma kge_sum_g_on_set {T : Finset (Fin 7)} (a : ℤ) :
    (∑ p : Fin 7, if p ∈ T then a else 0) = (T.card : ℤ) * a := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hflt : (Finset.univ : Finset (Fin 7)).filter (fun p => p ∈ T) = T := by ext p; simp
  rw [hflt]

private def kgeExplicitG {d : ℕ} (a : Fin d → Fin 7) (v : Fin d → ℤ) (p : Fin 7) : ℤ :=
  ∑ k : Fin d, if p = a k then v k else 0

private lemma kge_sum_g_explicit {d : ℕ} {a : Fin d → Fin 7} (ha : Function.Injective a)
    (v : Fin d → ℤ) :
    (∀ k : Fin d, kgeExplicitG a v (a k) = v k) ∧
    (∑ p : Fin 7, kgeExplicitG a v p = ∑ k : Fin d, v k) ∧
    (∑ p : Fin 7, kgeExplicitG a v p * kgeExplicitG a v p = ∑ k : Fin d, v k * v k) := by
  have hga : ∀ k : Fin d, kgeExplicitG a v (a k) = v k := fun k => by
    unfold kgeExplicitG; rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; exact ite_eq_right (fun h => hjk (ha h).symm)
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  have hsum1 : ∑ p : Fin 7, kgeExplicitG a v p = ∑ k : Fin d, v k := by
    unfold kgeExplicitG; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => by simp
  have hsum2 : ∑ p : Fin 7, kgeExplicitG a v p * kgeExplicitG a v p = ∑ k : Fin d, v k * v k := by
    have hrew : ∀ p : Fin 7, kgeExplicitG a v p * kgeExplicitG a v p =
        ∑ k : Fin d, if p = a k then v k * v k else 0 := fun p => by
      by_cases hp : ∃ k : Fin d, p = a k
      · obtain ⟨k, rfl⟩ := hp
        rw [hga k, Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; exact ite_eq_right (fun h => hjk (ha h).symm)
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      · push Not at hp
        have hg0 : kgeExplicitG a v p = 0 := Finset.sum_eq_zero fun k _ => ite_eq_right (hp k)
        rw [hg0, mul_zero]
        exact (Finset.sum_eq_zero fun k _ => ite_eq_right (hp k)).symm
    simp_rw [hrew]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => by simp
  exact ⟨hga, hsum1, hsum2⟩

/-! ### Section 2: Headline Public Theorems -/

/-- **Theorem 1 (`p2_kg_inter3_sumQ_le_two` — `|S₁ ∩ S₂| = 3` `KG` `2`-Pair Cut):**
On **ANY** `InvolutionFrame G t`, for ANY two disjoint `KG(7, 2)` `q₂`-pairs `P₁ = (u₁, v₁)` and
`P₂ = (u₂, v₂)` whose `4`-element index supports `S₁, S₂` satisfy `|S₁ ∩ S₂| = 3`,
the witness `[1, 1_{S₁ ∩ S₂}; 2, 2, 2, 2]` yields `0 ≤ 412 - 144 ∑ Q(P₁, P₂)`, forcing
**`orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 2`**
(`5 / 16` cross-`Q` patterns dead). -/
theorem p2_kg_inter3_sumQ_le_two (F : InvolutionFrame G t)
    {u₁ v₁ u₂ v₂ : Fin 42}
    (h4 : ({u₁, v₁, u₂, v₂} : Finset (Fin 42)).card = 4)
    (hq₁ : IsOrbitQ2 F u₁ v₁) (hq₂ : IsOrbitQ2 F u₂ v₂)
    (hS₁ : (orbitPairSupp u₁ v₁).card = 4) (hS₂ : (orbitPairSupp u₂ v₂).card = 4)
    (hI3 : (orbitPairSupp u₁ v₁ ∩ orbitPairSupp u₂ v₂).card = 3) :
    orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 2 := by
  let I3 := orbitPairSupp u₁ v₁ ∩ orbitPairSupp u₂ v₂
  let g : Fin 7 → ℤ := fun p => if p ∈ I3 then 1 else 0
  have hQ1 : orbitQ F u₁ v₁ = 2 := by
    rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₁ v₁).mp hq₁]; norm_num
  have hQ2 : orbitQ F u₂ v₂ = 2 := by
    rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₂ v₂).mp hq₂]; norm_num
  have hsg : ∑ p : Fin 7, g p = 3 := by
    dsimp only [g]; rw [kge_sum_g_on_set, hI3]; norm_num
  have hsg2 : ∑ p : Fin 7, g p * g p = 3 := by
    have hpt : ∀ p : Fin 7, g p * g p = g p := fun p => by dsimp only [g]; split_ifs <;> norm_num
    simp_rw [hpt]; exact hsg
  have hsum_on : ∀ {u v : Fin 42}, (orbitPairSupp u v).card = 4 →
      I3 ⊆ orbitPairSupp u v →
      (g (orbitI u) + g (orbitJ u)) + (g (orbitI v) + g (orbitJ v)) = 3 := by
    intro u v hcard hsub
    rw [kge_g_sum_of_pairSupp hcard rfl]
    dsimp only [g]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hflt : (orbitPairSupp u v).filter (fun p => p ∈ I3) = I3 := by
      ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h
    rw [hflt, hI3]; norm_num
  have htg1 := hsum_on hS₁ Finset.inter_subset_left
  have htg2 := hsum_on hS₂ Finset.inter_subset_right
  have hpsd := kge_eval4_nonneg F 1 g h4 2 2 2 2
  rw [hsg, hsg2, hQ1, hQ2] at hpsd
  have htg : 2 * (g (orbitI u₁) + g (orbitJ u₁)) + 2 * (g (orbitI v₁) + g (orbitJ v₁)) +
      2 * (g (orbitI u₂) + g (orbitJ u₂)) + 2 * (g (orbitI v₂) + g (orbitJ v₂)) = 12 := by linarith
  rw [htg] at hpsd
  have hz : ((orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ : ℕ) : ℤ) ≤ 2 := by
    simp only [Nat.cast_add]; unfold orbitQ at hpsd; linarith
  exact_mod_cast hz

private lemma kge_type2A_core (F : InvolutionFrame G t)
    {a : Fin 6 → Fin 7} (ha : Function.Injective a)
    {u₁ v₁ u₂ v₂ : Fin 42} (h4 : ({u₁, v₁, u₂, v₂} : Finset (Fin 42)).card = 4)
    (hq₁ : IsOrbitQ2 F u₁ v₁) (hq₂ : IsOrbitQ2 F u₂ v₂)
    (hp0 : orbitEdgePair u₁ = {a 0, a 1}) (hp1 : orbitEdgePair v₁ = {a 2, a 3})
    (hp2 : orbitEdgePair u₂ = {a 0, a 4}) (hp3 : orbitEdgePair v₂ = {a 1, a 5}) :
    ¬ (orbitQNat F u₁ u₂ = 1 ∧ orbitQNat F u₁ v₂ = 1 ∧ orbitQNat F v₁ u₂ = 1) ∧
    ¬ (orbitQNat F u₁ u₂ = 1 ∧ orbitQNat F v₁ u₂ = 1 ∧ orbitQNat F v₁ v₂ = 1) := by
  have hQ_ge0 : ∀ x y : Fin 42, 0 ≤ orbitQ F x y := fun x y => Nat.cast_nonneg _
  have hQ1 : orbitQ F u₁ v₁ = 2 := by
    rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₁ v₁).mp hq₁]; norm_num
  have hQ2 : orbitQ F u₂ v₂ = 2 := by
    rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₂ v₂).mp hq₂]; norm_num
  have hne : ∀ i j : Fin 6, i ≠ j → a i ≠ a j := fun i j hij h => hij (ha h)
  constructor
  · -- Witness `[4; 2,2,1,1,1,1; 2,1,2,2]` ⇒ `-14`
    rintro ⟨hq02, hq03, hq12⟩
    obtain ⟨hga, hsg, hsg2⟩ := kge_sum_g_explicit ha ![2, 2, 1, 1, 1, 1]
    have hpsd := kge_eval4_nonneg F 4 (kgeExplicitG a ![2, 2, 1, 1, 1, 1]) h4 2 1 2 2
    have hsg' : ∑ p : Fin 7, kgeExplicitG a ![2, 2, 1, 1, 1, 1] p = 8 := by rw [hsg]; decide
    have hsg2' : ∑ p : Fin 7, kgeExplicitG a ![2, 2, 1, 1, 1, 1] p * kgeExplicitG a ![2, 2, 1, 1, 1, 1] p = 12 := by rw [hsg2]; decide
    have ht0 : kgeExplicitG a ![2, 2, 1, 1, 1, 1] (orbitI u₁) + kgeExplicitG a ![2, 2, 1, 1, 1, 1] (orbitJ u₁) = 4 := by
      rw [kge_g_sum_of_edgePair (hne 0 1 (by decide)) hp0, hga 0, hga 1]; decide
    have ht1 : kgeExplicitG a ![2, 2, 1, 1, 1, 1] (orbitI v₁) + kgeExplicitG a ![2, 2, 1, 1, 1, 1] (orbitJ v₁) = 2 := by
      rw [kge_g_sum_of_edgePair (hne 2 3 (by decide)) hp1, hga 2, hga 3]; decide
    have ht2 : kgeExplicitG a ![2, 2, 1, 1, 1, 1] (orbitI u₂) + kgeExplicitG a ![2, 2, 1, 1, 1, 1] (orbitJ u₂) = 3 := by
      rw [kge_g_sum_of_edgePair (hne 0 4 (by decide)) hp2, hga 0, hga 4]; decide
    have ht3 : kgeExplicitG a ![2, 2, 1, 1, 1, 1] (orbitI v₂) + kgeExplicitG a ![2, 2, 1, 1, 1, 1] (orbitJ v₂) = 3 := by
      rw [kge_g_sum_of_edgePair (hne 1 5 (by decide)) hp3, hga 1, hga 5]; decide
    rw [hsg', hsg2', ht0, ht1, ht2, ht3, hQ1, hQ2,
      show orbitQ F u₁ u₂ = 1 from by simp [orbitQ, hq02],
      show orbitQ F u₁ v₂ = 1 from by simp [orbitQ, hq03],
      show orbitQ F v₁ u₂ = 1 from by simp [orbitQ, hq12]] at hpsd
    linarith [hQ_ge0 v₁ v₂]
  · -- Witness `[8; 4,3,2,2,2,2; 4,4,4,3]` ⇒ `-2`
    rintro ⟨hq02, hq12, hq13⟩
    obtain ⟨hga, hsg, hsg2⟩ := kge_sum_g_explicit ha ![4, 3, 2, 2, 2, 2]
    have hpsd := kge_eval4_nonneg F 8 (kgeExplicitG a ![4, 3, 2, 2, 2, 2]) h4 4 4 4 3
    have hsg' : ∑ p : Fin 7, kgeExplicitG a ![4, 3, 2, 2, 2, 2] p = 15 := by rw [hsg]; decide
    have hsg2' : ∑ p : Fin 7, kgeExplicitG a ![4, 3, 2, 2, 2, 2] p * kgeExplicitG a ![4, 3, 2, 2, 2, 2] p = 41 := by rw [hsg2]; decide
    have ht0 : kgeExplicitG a ![4, 3, 2, 2, 2, 2] (orbitI u₁) + kgeExplicitG a ![4, 3, 2, 2, 2, 2] (orbitJ u₁) = 7 := by
      rw [kge_g_sum_of_edgePair (hne 0 1 (by decide)) hp0, hga 0, hga 1]; decide
    have ht1 : kgeExplicitG a ![4, 3, 2, 2, 2, 2] (orbitI v₁) + kgeExplicitG a ![4, 3, 2, 2, 2, 2] (orbitJ v₁) = 4 := by
      rw [kge_g_sum_of_edgePair (hne 2 3 (by decide)) hp1, hga 2, hga 3]; decide
    have ht2 : kgeExplicitG a ![4, 3, 2, 2, 2, 2] (orbitI u₂) + kgeExplicitG a ![4, 3, 2, 2, 2, 2] (orbitJ u₂) = 6 := by
      rw [kge_g_sum_of_edgePair (hne 0 4 (by decide)) hp2, hga 0, hga 4]; decide
    have ht3 : kgeExplicitG a ![4, 3, 2, 2, 2, 2] (orbitI v₂) + kgeExplicitG a ![4, 3, 2, 2, 2, 2] (orbitJ v₂) = 5 := by
      rw [kge_g_sum_of_edgePair (hne 1 5 (by decide)) hp3, hga 1, hga 5]; decide
    rw [hsg', hsg2', ht0, ht1, ht2, ht3, hQ1, hQ2,
      show orbitQ F u₁ u₂ = 1 from by simp [orbitQ, hq02],
      show orbitQ F v₁ u₂ = 1 from by simp [orbitQ, hq12],
      show orbitQ F v₁ v₂ = 1 from by simp [orbitQ, hq13]] at hpsd
    linarith [hQ_ge0 u₁ v₂]

private lemma kge_type2B_core (F : InvolutionFrame G t)
    {a : Fin 6 → Fin 7} (ha : Function.Injective a)
    {u₁ v₁ u₂ v₂ : Fin 42} (h4 : ({u₁, v₁, u₂, v₂} : Finset (Fin 42)).card = 4)
    (hq₁ : IsOrbitQ2 F u₁ v₁) (hq₂ : IsOrbitQ2 F u₂ v₂)
    (hp0 : orbitEdgePair u₁ = {a 0, a 1}) (hp1 : orbitEdgePair v₁ = {a 2, a 3})
    (hp2 : orbitEdgePair u₂ = {a 0, a 4}) (hp3 : orbitEdgePair v₂ = {a 2, a 5}) :
    ¬ (orbitQNat F u₁ u₂ = 1 ∧ orbitQNat F u₁ v₂ = 1 ∧ orbitQNat F v₁ u₂ = 1) := by
  rintro ⟨hq02, hq03, hq12⟩
  have hQ_ge0 : ∀ x y : Fin 42, 0 ≤ orbitQ F x y := fun x y => Nat.cast_nonneg _
  have hQ1 : orbitQ F u₁ v₁ = 2 := by
    rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₁ v₁).mp hq₁]; norm_num
  have hQ2 : orbitQ F u₂ v₂ = 2 := by
    rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₂ v₂).mp hq₂]; norm_num
  have hne : ∀ i j : Fin 6, i ≠ j → a i ≠ a j := fun i j hij h => hij (ha h)
  obtain ⟨hga, hsg, hsg2⟩ := kge_sum_g_explicit ha ![4, 2, 3, 2, 2, 2]
  have hpsd := kge_eval4_nonneg F 8 (kgeExplicitG a ![4, 2, 3, 2, 2, 2]) h4 4 3 4 3
  have hsg' : ∑ p : Fin 7, kgeExplicitG a ![4, 2, 3, 2, 2, 2] p = 15 := by rw [hsg]; decide
  have hsg2' : ∑ p : Fin 7, kgeExplicitG a ![4, 2, 3, 2, 2, 2] p * kgeExplicitG a ![4, 2, 3, 2, 2, 2] p = 41 := by rw [hsg2]; decide
  have ht0 : kgeExplicitG a ![4, 2, 3, 2, 2, 2] (orbitI u₁) + kgeExplicitG a ![4, 2, 3, 2, 2, 2] (orbitJ u₁) = 6 := by
    rw [kge_g_sum_of_edgePair (hne 0 1 (by decide)) hp0, hga 0, hga 1]; decide
  have ht1 : kgeExplicitG a ![4, 2, 3, 2, 2, 2] (orbitI v₁) + kgeExplicitG a ![4, 2, 3, 2, 2, 2] (orbitJ v₁) = 5 := by
    rw [kge_g_sum_of_edgePair (hne 2 3 (by decide)) hp1, hga 2, hga 3]; decide
  have ht2 : kgeExplicitG a ![4, 2, 3, 2, 2, 2] (orbitI u₂) + kgeExplicitG a ![4, 2, 3, 2, 2, 2] (orbitJ u₂) = 6 := by
    rw [kge_g_sum_of_edgePair (hne 0 4 (by decide)) hp2, hga 0, hga 4]; decide
  have ht3 : kgeExplicitG a ![4, 2, 3, 2, 2, 2] (orbitI v₂) + kgeExplicitG a ![4, 2, 3, 2, 2, 2] (orbitJ v₂) = 5 := by
    rw [kge_g_sum_of_edgePair (hne 2 5 (by decide)) hp3, hga 2, hga 5]; decide
  rw [hsg', hsg2', ht0, ht1, ht2, ht3, hQ1, hQ2,
    show orbitQ F u₁ u₂ = 1 from by simp [orbitQ, hq02],
    show orbitQ F u₁ v₂ = 1 from by simp [orbitQ, hq03],
    show orbitQ F v₁ u₂ = 1 from by simp [orbitQ, hq12]] at hpsd
  linarith [hQ_ge0 v₁ v₂]

private lemma kge_type2B_core2 (F : InvolutionFrame G t)
    {a : Fin 6 → Fin 7} (ha : Function.Injective a)
    {u₁ v₁ u₂ v₂ : Fin 42} (h4 : ({u₁, v₁, u₂, v₂} : Finset (Fin 42)).card = 4)
    (hq₁ : IsOrbitQ2 F u₁ v₁) (hq₂ : IsOrbitQ2 F u₂ v₂)
    (hp0 : orbitEdgePair u₁ = {a 0, a 1}) (hp1 : orbitEdgePair v₁ = {a 2, a 3})
    (hp2 : orbitEdgePair u₂ = {a 0, a 4}) (hp3 : orbitEdgePair v₂ = {a 2, a 5}) :
    ¬ (orbitQNat F u₁ u₂ = 1 ∧ orbitQNat F u₁ v₂ = 1 ∧ orbitQNat F v₁ v₂ = 1) := by
  rintro ⟨hq02, hq03, hq13⟩
  have hQ_ge0 : ∀ x y : Fin 42, 0 ≤ orbitQ F x y := fun x y => Nat.cast_nonneg _
  have hQ1 : orbitQ F u₁ v₁ = 2 := by
    rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₁ v₁).mp hq₁]; norm_num
  have hQ2 : orbitQ F u₂ v₂ = 2 := by
    rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₂ v₂).mp hq₂]; norm_num
  have hne : ∀ i j : Fin 6, i ≠ j → a i ≠ a j := fun i j hij h => hij (ha h)
  obtain ⟨hga, hsg, hsg2⟩ := kge_sum_g_explicit ha ![3, 1, 3, 1, 1, 1]
  have hpsd := kge_eval4_nonneg F 5 (kgeExplicitG a ![3, 1, 3, 1, 1, 1]) h4 4 3 3 4
  have hsg' : ∑ p : Fin 7, kgeExplicitG a ![3, 1, 3, 1, 1, 1] p = 10 := by rw [hsg]; decide
  have hsg2' : ∑ p : Fin 7, kgeExplicitG a ![3, 1, 3, 1, 1, 1] p * kgeExplicitG a ![3, 1, 3, 1, 1, 1] p = 22 := by rw [hsg2]; decide
  have ht0 : kgeExplicitG a ![3, 1, 3, 1, 1, 1] (orbitI u₁) + kgeExplicitG a ![3, 1, 3, 1, 1, 1] (orbitJ u₁) = 4 := by
    rw [kge_g_sum_of_edgePair (hne 0 1 (by decide)) hp0, hga 0, hga 1]; decide
  have ht1 : kgeExplicitG a ![3, 1, 3, 1, 1, 1] (orbitI v₁) + kgeExplicitG a ![3, 1, 3, 1, 1, 1] (orbitJ v₁) = 4 := by
    rw [kge_g_sum_of_edgePair (hne 2 3 (by decide)) hp1, hga 2, hga 3]; decide
  have ht2 : kgeExplicitG a ![3, 1, 3, 1, 1, 1] (orbitI u₂) + kgeExplicitG a ![3, 1, 3, 1, 1, 1] (orbitJ u₂) = 4 := by
    rw [kge_g_sum_of_edgePair (hne 0 4 (by decide)) hp2, hga 0, hga 4]; decide
  have ht3 : kgeExplicitG a ![3, 1, 3, 1, 1, 1] (orbitI v₂) + kgeExplicitG a ![3, 1, 3, 1, 1, 1] (orbitJ v₂) = 4 := by
    rw [kge_g_sum_of_edgePair (hne 2 5 (by decide)) hp3, hga 2, hga 5]; decide
  rw [hsg', hsg2', ht0, ht1, ht2, ht3, hQ1, hQ2,
    show orbitQ F u₁ u₂ = 1 from by simp [orbitQ, hq02],
    show orbitQ F u₁ v₂ = 1 from by simp [orbitQ, hq03],
    show orbitQ F v₁ v₂ = 1 from by simp [orbitQ, hq13]] at hpsd
  linarith [hQ_ge0 v₁ u₂]

private lemma kge_orbitQNat_le_one_of_q2 (F : InvolutionFrame G t)
    {x y z : Fin 42} (hq : IsOrbitQ2 F x y) (hzy : z ≠ y) : orbitQNat F x z ≤ 1 := by
  by_contra hgt
  have h2 : orbitQNat F x z = 2 := by have := orbitQNat_le_two F x z; omega
  have hqz : IsOrbitQ2 F x z := (isOrbitQ2_iff_orbitQNat_eq_two F x z).mpr h2
  have heq : orbitSet F y = orbitSet F z := hq.symm.trans hqz
  have hdisj := orbitSet_pairwiseDisjoint F (Finset.mem_coe.mpr (Finset.mem_univ y))
    (Finset.mem_coe.mpr (Finset.mem_univ z)) hzy.symm
  have hmem : orbitRep F y ∈ orbitSet F y := by simp [orbitSet]
  exact Finset.disjoint_left.mp hdisj hmem (heq ▸ hmem)

private lemma kge_inter2_type2A (F : InvolutionFrame G t)
    {a : Fin 6 → Fin 7} (ha : Function.Injective a)
    {u₁ v₁ u₂ v₂ : Fin 42} (h4 : ({u₁, v₁, u₂, v₂} : Finset (Fin 42)).card = 4)
    (hq₁ : IsOrbitQ2 F u₁ v₁) (hq₂ : IsOrbitQ2 F u₂ v₂)
    (hp0 : orbitEdgePair u₁ = {a 0, a 1}) (hp1 : orbitEdgePair v₁ = {a 2, a 3})
    (hp2 : orbitEdgePair u₂ = {a 0, a 4}) (hp3 : orbitEdgePair v₂ = {a 1, a 5}) :
    orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 2 := by
  have hinj4 := kge_fin4_inj h4
  have hl02 : orbitQNat F u₁ u₂ ≤ 1 := kge_orbitQNat_le_one_of_q2 F hq₁ (fun h =>
    absurd (hinj4 (show (![u₁, v₁, u₂, v₂] : Fin 4 → Fin 42) 2 = ![u₁, v₁, u₂, v₂] 1 from h)) (by decide))
  have hl03 : orbitQNat F u₁ v₂ ≤ 1 := kge_orbitQNat_le_one_of_q2 F hq₁ (fun h =>
    absurd (hinj4 (show (![u₁, v₁, u₂, v₂] : Fin 4 → Fin 42) 3 = ![u₁, v₁, u₂, v₂] 1 from h)) (by decide))
  have hl12 : orbitQNat F v₁ u₂ ≤ 1 := kge_orbitQNat_le_one_of_q2 F (isOrbitQ2_symm F hq₁) (fun h =>
    absurd (hinj4 (show (![u₁, v₁, u₂, v₂] : Fin 4 → Fin 42) 2 = ![u₁, v₁, u₂, v₂] 0 from h)) (by decide))
  have hl13 : orbitQNat F v₁ v₂ ≤ 1 := kge_orbitQNat_le_one_of_q2 F (isOrbitQ2_symm F hq₁) (fun h =>
    absurd (hinj4 (show (![u₁, v₁, u₂, v₂] : Fin 4 → Fin 42) 3 = ![u₁, v₁, u₂, v₂] 0 from h)) (by decide))
  have hkill := kge_type2A_core F ha h4 hq₁ hq₂ hp0 hp1 hp2 hp3
  let pA : Fin 6 → Fin 6 := fun
    | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 4
  have ha' : Function.Injective (a ∘ pA) :=
    ha.comp (Function.LeftInverse.injective (g := pA) fun i => by fin_cases i <;> rfl)
  have h4' : ({u₁, v₁, v₂, u₂} : Finset (Fin 42)).card = 4 := by
    have heq : ({u₁, v₁, v₂, u₂} : Finset (Fin 42)) = {u₁, v₁, u₂, v₂} := by ext x; simp; tauto
    rw [heq, h4]
  have hkill' := kge_type2A_core F ha' h4' hq₁ (isOrbitQ2_symm F hq₂)
    (by rw [hp0, Finset.pair_comm]; rfl) hp1 hp3 hp2
  by_contra hgt
  by_cases c02 : orbitQNat F u₁ u₂ = 1
  · by_cases c03 : orbitQNat F u₁ v₂ = 1
    · by_cases c12 : orbitQNat F v₁ u₂ = 1
      · exact hkill.1 ⟨c02, c03, c12⟩
      · exact hkill'.1 ⟨c03, c02, by omega⟩
    · exact hkill.2 ⟨c02, by omega, by omega⟩
  · exact hkill'.2 ⟨by omega, by omega, by omega⟩

private lemma kge_inter2_type2B (F : InvolutionFrame G t)
    {a : Fin 6 → Fin 7} (ha : Function.Injective a)
    {u₁ v₁ u₂ v₂ : Fin 42} (h4 : ({u₁, v₁, u₂, v₂} : Finset (Fin 42)).card = 4)
    (hq₁ : IsOrbitQ2 F u₁ v₁) (hq₂ : IsOrbitQ2 F u₂ v₂)
    (hp0 : orbitEdgePair u₁ = {a 0, a 1}) (hp1 : orbitEdgePair v₁ = {a 2, a 3})
    (hp2 : orbitEdgePair u₂ = {a 0, a 4}) (hp3 : orbitEdgePair v₂ = {a 2, a 5}) :
    orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 2 := by
  have hinj4 := kge_fin4_inj h4
  have hl02 : orbitQNat F u₁ u₂ ≤ 1 := kge_orbitQNat_le_one_of_q2 F hq₁ (fun h =>
    absurd (hinj4 (show (![u₁, v₁, u₂, v₂] : Fin 4 → Fin 42) 2 = ![u₁, v₁, u₂, v₂] 1 from h)) (by decide))
  have hl03 : orbitQNat F u₁ v₂ ≤ 1 := kge_orbitQNat_le_one_of_q2 F hq₁ (fun h =>
    absurd (hinj4 (show (![u₁, v₁, u₂, v₂] : Fin 4 → Fin 42) 3 = ![u₁, v₁, u₂, v₂] 1 from h)) (by decide))
  have hl12 : orbitQNat F v₁ u₂ ≤ 1 := kge_orbitQNat_le_one_of_q2 F (isOrbitQ2_symm F hq₁) (fun h =>
    absurd (hinj4 (show (![u₁, v₁, u₂, v₂] : Fin 4 → Fin 42) 2 = ![u₁, v₁, u₂, v₂] 0 from h)) (by decide))
  have hl13 : orbitQNat F v₁ v₂ ≤ 1 := kge_orbitQNat_le_one_of_q2 F (isOrbitQ2_symm F hq₁) (fun h =>
    absurd (hinj4 (show (![u₁, v₁, u₂, v₂] : Fin 4 → Fin 42) 3 = ![u₁, v₁, u₂, v₂] 0 from h)) (by decide))
  have h4_02 : ({v₁, u₁, v₂, u₂} : Finset (Fin 42)).card = 4 := by
    have heq : ({v₁, u₁, v₂, u₂} : Finset (Fin 42)) = {u₁, v₁, u₂, v₂} := by ext x; simp; tauto
    rw [heq, h4]
  have h4_03 : ({u₂, v₂, u₁, v₁} : Finset (Fin 42)).card = 4 := by
    have heq : ({u₂, v₂, u₁, v₁} : Finset (Fin 42)) = {u₁, v₁, u₂, v₂} := by ext x; simp; tauto
    rw [heq, h4]
  have k_no13 := kge_type2B_core F ha h4 hq₁ hq₂ hp0 hp1 hp2 hp3
  let p2 : Fin 6 → Fin 6 := fun
    | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 5 | 5 => 4
  have ha_sw2 : Function.Injective (a ∘ p2) :=
    ha.comp (Function.LeftInverse.injective (g := p2) fun i => by fin_cases i <;> rfl)
  have k_no02 := kge_type2B_core F ha_sw2 h4_02
    (isOrbitQ2_symm F hq₁) (isOrbitQ2_symm F hq₂) hp1 hp0 hp3 hp2
  have k_no12 := kge_type2B_core2 F ha h4 hq₁ hq₂ hp0 hp1 hp2 hp3
  let p1 : Fin 6 → Fin 6 := fun
    | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 5 | 4 => 1 | 5 => 3
  have ha_sw1 : Function.Injective (a ∘ p1) :=
    ha.comp (Function.LeftInverse.injective (g := p1) fun i => by fin_cases i <;> rfl)
  have k_no03 := kge_type2B_core2 F ha_sw1 h4_03 hq₂ hq₁ hp2 hp3 hp0 hp1
  by_contra hgt
  by_cases c02 : orbitQNat F u₁ u₂ = 1
  · by_cases c03 : orbitQNat F u₁ v₂ = 1
    · by_cases c12 : orbitQNat F v₁ u₂ = 1
      · exact k_no13 ⟨c02, c03, c12⟩
      · have h13 : orbitQNat F v₁ v₂ = 1 := by omega
        exact k_no12 ⟨c02, c03, h13⟩
    · have h12 : orbitQNat F v₁ u₂ = 1 := by omega
      have h13 : orbitQNat F v₁ v₂ = 1 := by omega
      exact k_no03 ⟨(orbitQNat_symm F u₂ u₁).trans c02,
        (orbitQNat_symm F u₂ v₁).trans h12,
        (orbitQNat_symm F v₂ v₁).trans h13⟩
  · have h03 : orbitQNat F u₁ v₂ = 1 := by omega
    have h12 : orbitQNat F v₁ u₂ = 1 := by omega
    have h13 : orbitQNat F v₁ v₂ = 1 := by omega
    exact k_no02 ⟨h13, h12, h03⟩

/-- **Theorem 2 (`p2_kg_inter2_no_shared_edge_sumQ_le_two` — `|S₁ ∩ S₂| = 2`, No Shared `K₇`-Edge Cut):**
On **ANY** `InvolutionFrame G t`, for ANY two disjoint `KG(7, 2)` `q₂`-pairs `P₁ = (u₁, v₁)` and
`P₂ = (u₂, v₂)` with `|S₁ ∩ S₂| = 2` and NO shared `K₇`-edge (covering both symmetry classes:
1. **Type 2A**: `pair(u₁) = {a₀, a₁}, pair(v₁) = {a₂, a₃}, pair(u₂) = {a₀, a₄}, pair(v₂) = {a₁, a₅}`;
2. **Type 2B** (balanced): `pair(u₁) = {a₀, a₁}, pair(v₁) = {a₂, a₃}, pair(u₂) = {a₀, a₄}, pair(v₂) = {a₂, a₅}`),
**`orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 2`**
(`5 / 16` patterns dead). -/
theorem p2_kg_inter2_no_shared_edge_sumQ_le_two (F : InvolutionFrame G t) :
    (∀ {a : Fin 6 → Fin 7}, Function.Injective a →
      ∀ {u₁ v₁ u₂ v₂ : Fin 42}, ({u₁, v₁, u₂, v₂} : Finset (Fin 42)).card = 4 →
        IsOrbitQ2 F u₁ v₁ → IsOrbitQ2 F u₂ v₂ →
        orbitEdgePair u₁ = {a 0, a 1} → orbitEdgePair v₁ = {a 2, a 3} →
        orbitEdgePair u₂ = {a 0, a 4} → orbitEdgePair v₂ = {a 1, a 5} →
        orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 2) ∧
    (∀ {a : Fin 6 → Fin 7}, Function.Injective a →
      ∀ {u₁ v₁ u₂ v₂ : Fin 42}, ({u₁, v₁, u₂, v₂} : Finset (Fin 42)).card = 4 →
        IsOrbitQ2 F u₁ v₁ → IsOrbitQ2 F u₂ v₂ →
        orbitEdgePair u₁ = {a 0, a 1} → orbitEdgePair v₁ = {a 2, a 3} →
        orbitEdgePair u₂ = {a 0, a 4} → orbitEdgePair v₂ = {a 2, a 5} →
        orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 2) :=
  ⟨fun {_} ha {_ _ _ _} h4 hq₁ hq₂ hp0 hp1 hp2 hp3 => kge_inter2_type2A F ha h4 hq₁ hq₂ hp0 hp1 hp2 hp3,
   fun {_} ha {_ _ _ _} h4 hq₁ hq₂ hp0 hp1 hp2 hp3 => kge_inter2_type2B F ha h4 hq₁ hq₂ hp0 hp1 hp2 hp3⟩

/-- **Theorem 3 (`p2_kg_inter2_shared_edge_and_inter1_cuts` — `|S₁ ∩ S₂| = 2` Shared-Edge & `|S₁ ∩ S₂| = 1` Cuts):**
On **ANY** `InvolutionFrame G t`:
1. For any `|S₁ ∩ S₂| = 2` `KG` `2`-pair sharing a `K₇`-edge (`pair(u₁) = pair(u₂) = {a₀, a₁}`,
   `pair(v₁) = {a₂, a₃}`, `pair(v₂) = {a₄, a₅}`), the single witness `[4; 3,3,1,1,1,1; 3,2,3,2]`
   kills all `3` `wt = 3` patterns with `Q(u₁, u₂) = 1` (`-80 / -8`), proving
   **`orbitQNat F u₁ u₂ = 1 → orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 1`**;
2. For any `|S₁ ∩ S₂| = 1` `KG` `2`-pair (and indeed any two disjoint `q₂`-pairs),
   **`orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 3`**. -/
theorem p2_kg_inter2_shared_edge_and_inter1_cuts (F : InvolutionFrame G t) :
    (∀ {a : Fin 6 → Fin 7}, Function.Injective a →
      ∀ {u₁ v₁ u₂ v₂ : Fin 42}, ({u₁, v₁, u₂, v₂} : Finset (Fin 42)).card = 4 →
        IsOrbitQ2 F u₁ v₁ → IsOrbitQ2 F u₂ v₂ →
        orbitEdgePair u₁ = {a 0, a 1} → orbitEdgePair v₁ = {a 2, a 3} →
        orbitEdgePair u₂ = {a 0, a 1} → orbitEdgePair v₂ = {a 4, a 5} →
        orbitQNat F u₁ u₂ = 1 →
        orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 1) ∧
    (∀ {u₁ v₁ u₂ v₂ : Fin 42}, ({u₁, v₁, u₂, v₂} : Finset (Fin 42)).card = 4 →
      IsOrbitQ2 F u₁ v₁ → IsOrbitQ2 F u₂ v₂ →
      orbitQNat F u₁ u₂ + orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ ≤ 3) := by
  refine ⟨?_, fun h4 hq₁ hq₂ => (p2_universal_k22_ban F h4 hq₁ hq₂).2.2.1⟩
  intro a ha u₁ v₁ u₂ v₂ h4 hq₁ hq₂ hp0 hp1 hp2 hp3 hq02
  have hQ1 : orbitQ F u₁ v₁ = 2 := by
    rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₁ v₁).mp hq₁]; norm_num
  have hQ2 : orbitQ F u₂ v₂ = 2 := by
    rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₂ v₂).mp hq₂]; norm_num
  have hne : ∀ i j : Fin 6, i ≠ j → a i ≠ a j := fun i j hij h => hij (ha h)
  obtain ⟨hga, hsg, hsg2⟩ := kge_sum_g_explicit ha ![3, 3, 1, 1, 1, 1]
  have hpsd := kge_eval4_nonneg F 4 (kgeExplicitG a ![3, 3, 1, 1, 1, 1]) h4 3 2 3 2
  have hsg' : ∑ p : Fin 7, kgeExplicitG a ![3, 3, 1, 1, 1, 1] p = 10 := by rw [hsg]; decide
  have hsg2' : ∑ p : Fin 7, kgeExplicitG a ![3, 3, 1, 1, 1, 1] p * kgeExplicitG a ![3, 3, 1, 1, 1, 1] p = 22 := by rw [hsg2]; decide
  have ht0 : kgeExplicitG a ![3, 3, 1, 1, 1, 1] (orbitI u₁) + kgeExplicitG a ![3, 3, 1, 1, 1, 1] (orbitJ u₁) = 6 := by
    rw [kge_g_sum_of_edgePair (hne 0 1 (by decide)) hp0, hga 0, hga 1]; decide
  have ht1 : kgeExplicitG a ![3, 3, 1, 1, 1, 1] (orbitI v₁) + kgeExplicitG a ![3, 3, 1, 1, 1, 1] (orbitJ v₁) = 2 := by
    rw [kge_g_sum_of_edgePair (hne 2 3 (by decide)) hp1, hga 2, hga 3]; decide
  have ht2 : kgeExplicitG a ![3, 3, 1, 1, 1, 1] (orbitI u₂) + kgeExplicitG a ![3, 3, 1, 1, 1, 1] (orbitJ u₂) = 6 := by
    rw [kge_g_sum_of_edgePair (hne 0 1 (by decide)) hp2, hga 0, hga 1]; decide
  have ht3 : kgeExplicitG a ![3, 3, 1, 1, 1, 1] (orbitI v₂) + kgeExplicitG a ![3, 3, 1, 1, 1, 1] (orbitJ v₂) = 2 := by
    rw [kge_g_sum_of_edgePair (hne 4 5 (by decide)) hp3, hga 4, hga 5]; decide
  rw [hsg', hsg2', ht0, ht1, ht2, ht3, hQ1, hQ2,
    show orbitQ F u₁ u₂ = 1 from by simp [orbitQ, hq02]] at hpsd
  -- `hpsd : 0 ≤ 352 - 216 * Q(u₁, v₂) - 216 * Q(v₁, u₂) - 144 * Q(v₁, v₂)`
  -- Note `352 - 216*0 - 216*1 - 144*1 = -8 < 0` and `352 - 216*2 = -80 < 0`!
  -- Also `Q(v₁, v₂) ≤ 1` (since `u₂` is the unique `q₂`-partner of `v₂`)!
  have hvv_le1 : orbitQNat F v₁ v₂ ≤ 1 := by
    by_contra hgt
    have h2 : orbitQNat F v₁ v₂ = 2 := by have := orbitQNat_le_two F v₁ v₂; omega
    have hqv : IsOrbitQ2 F v₁ v₂ := (isOrbitQ2_iff_orbitQNat_eq_two F v₁ v₂).mpr h2
    have heq : orbitSet F u₁ = orbitSet F v₂ := (isOrbitQ2_symm F hq₁).symm.trans hqv
    have hinj4 := kge_fin4_inj h4
    have hne03 : u₁ ≠ v₂ := fun h =>
      absurd (hinj4 (show (![u₁, v₁, u₂, v₂] : Fin 4 → Fin 42) 0 = ![u₁, v₁, u₂, v₂] 3 from h)) (by decide)
    have hdisj := orbitSet_pairwiseDisjoint F (Finset.mem_coe.mpr (Finset.mem_univ u₁))
      (Finset.mem_coe.mpr (Finset.mem_univ v₂)) hne03
    have hmem : orbitRep F u₁ ∈ orbitSet F u₁ := by simp [orbitSet]
    exact Finset.disjoint_left.mp hdisj hmem (heq ▸ hmem)
  have hvv_z : orbitQ F v₁ v₂ ≤ 1 := by unfold orbitQ; exact_mod_cast hvv_le1
  have hz : ((orbitQNat F u₁ v₂ + orbitQNat F v₁ u₂ + orbitQNat F v₁ v₂ : ℕ) : ℤ) ≤ 1 := by
    simp only [Nat.cast_add]; unfold orbitQ at hpsd hvv_z; linarith
  exact_mod_cast hz

/-- **Theorem 4 (`p2_mixed_share1_kg_binary_cuts` — Mixed `(|∩| = 1) + (|∩| = 0)` Binary Clauses):**
On **ANY** `InvolutionFrame G t` (WITHOUT `ZeroCross`!), for a `|∩| = 1` `q₂`-pair `P₁ = (u₁, v₁)`
on `({a₀, a₁}, {a₀, a₂})` and ANY of the `4` `KG(7, 2)` `q₂`-pairs `P₂ = (u₂, v₂)` in
`{(O01, 23), (O01, 34), (03, 12), (03, 14)}`:
**`orbitQNat F u₁ v₂ + orbitQNat F v₁ v₂ ≤ 1`** (pure binary clause once `P₁, P₂` are pinned!). -/
theorem p2_mixed_share1_kg_binary_cuts (F : InvolutionFrame G t) :
    -- Case 1: `(01, 02)` vs `(O01, 23)` (`w = [4; 3,2,2,1; 2,2,1,2]`, `-50`)
    (∀ {a : Fin 4 → Fin 7}, Function.Injective a →
      ∀ {u₁ v₁ u₂ v₂ : Fin 42}, ({u₁, v₁, u₂, v₂} : Finset (Fin 42)).card = 4 →
        IsOrbitQ2 F u₁ v₁ → IsOrbitQ2 F u₂ v₂ →
        orbitEdgePair u₁ = {a 0, a 1} → orbitEdgePair v₁ = {a 0, a 2} →
        orbitEdgePair u₂ = {a 0, a 1} → orbitEdgePair v₂ = {a 2, a 3} →
        orbitQNat F u₁ v₂ + orbitQNat F v₁ v₂ ≤ 1) ∧
    -- Case 2: `(01, 02)` vs `(O01, 34)` (`w = [8; 6,4,2,2,2; 5,5,3,4]`, `-50`)
    (∀ {a : Fin 5 → Fin 7}, Function.Injective a →
      ∀ {u₁ v₁ u₂ v₂ : Fin 42}, ({u₁, v₁, u₂, v₂} : Finset (Fin 42)).card = 4 →
        IsOrbitQ2 F u₁ v₁ → IsOrbitQ2 F u₂ v₂ →
        orbitEdgePair u₁ = {a 0, a 1} → orbitEdgePair v₁ = {a 0, a 2} →
        orbitEdgePair u₂ = {a 0, a 1} → orbitEdgePair v₂ = {a 3, a 4} →
        orbitQNat F u₁ v₂ + orbitQNat F v₁ v₂ ≤ 1) ∧
    -- Case 3: `(01, 02)` vs `(03, 12)` (`w = [1; 1,1,1,0; 1,1,0,1]`, `-2`)
    (∀ {a : Fin 4 → Fin 7}, Function.Injective a →
      ∀ {u₁ v₁ u₂ v₂ : Fin 42}, ({u₁, v₁, u₂, v₂} : Finset (Fin 42)).card = 4 →
        IsOrbitQ2 F u₁ v₁ → IsOrbitQ2 F u₂ v₂ →
        orbitEdgePair u₁ = {a 0, a 1} → orbitEdgePair v₁ = {a 0, a 2} →
        orbitEdgePair u₂ = {a 0, a 3} → orbitEdgePair v₂ = {a 1, a 2} →
        orbitQNat F u₁ v₂ + orbitQNat F v₁ v₂ ≤ 1) ∧
    -- Case 4: `(01, 02)` vs `(03, 14)` (`w = [3; 2,2,1,0,1; 2,2,1,2]`, `-14`)
    (∀ {a : Fin 5 → Fin 7}, Function.Injective a →
      ∀ {u₁ v₁ u₂ v₂ : Fin 42}, ({u₁, v₁, u₂, v₂} : Finset (Fin 42)).card = 4 →
        IsOrbitQ2 F u₁ v₁ → IsOrbitQ2 F u₂ v₂ →
        orbitEdgePair u₁ = {a 0, a 1} → orbitEdgePair v₁ = {a 0, a 2} →
        orbitEdgePair u₂ = {a 0, a 3} → orbitEdgePair v₂ = {a 1, a 4} →
        orbitQNat F u₁ v₂ + orbitQNat F v₁ v₂ ≤ 1) := by
  have hnn : ∀ x y : Fin 42, 0 ≤ orbitQ F x y := fun x y => Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Case 1: `(O01, 23)`
    intro a ha u₁ v₁ u₂ v₂ h4 hq₁ hq₂ hp0 hp1 hp2 hp3
    have hQ1 : orbitQ F u₁ v₁ = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₁ v₁).mp hq₁]; norm_num
    have hQ2 : orbitQ F u₂ v₂ = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₂ v₂).mp hq₂]; norm_num
    have hne : ∀ i j : Fin 4, i ≠ j → a i ≠ a j := fun i j hij h => hij (ha h)
    obtain ⟨hga, hsg, hsg2⟩ := kge_sum_g_explicit ha ![3, 2, 2, 1]
    have hpsd := kge_eval4_nonneg F 4 (kgeExplicitG a ![3, 2, 2, 1]) h4 2 2 1 2
    have hsg' : ∑ p : Fin 7, kgeExplicitG a ![3, 2, 2, 1] p = 8 := by rw [hsg]; decide
    have hsg2' : ∑ p : Fin 7, kgeExplicitG a ![3, 2, 2, 1] p * kgeExplicitG a ![3, 2, 2, 1] p = 18 := by rw [hsg2]; decide
    have ht0 : kgeExplicitG a ![3, 2, 2, 1] (orbitI u₁) + kgeExplicitG a ![3, 2, 2, 1] (orbitJ u₁) = 5 := by rw [kge_g_sum_of_edgePair (hne 0 1 (by decide)) hp0, hga 0, hga 1]; decide
    have ht1 : kgeExplicitG a ![3, 2, 2, 1] (orbitI v₁) + kgeExplicitG a ![3, 2, 2, 1] (orbitJ v₁) = 5 := by rw [kge_g_sum_of_edgePair (hne 0 2 (by decide)) hp1, hga 0, hga 2]; decide
    have ht2 : kgeExplicitG a ![3, 2, 2, 1] (orbitI u₂) + kgeExplicitG a ![3, 2, 2, 1] (orbitJ u₂) = 5 := by rw [kge_g_sum_of_edgePair (hne 0 1 (by decide)) hp2, hga 0, hga 1]; decide
    have ht3 : kgeExplicitG a ![3, 2, 2, 1] (orbitI v₂) + kgeExplicitG a ![3, 2, 2, 1] (orbitJ v₂) = 3 := by rw [kge_g_sum_of_edgePair (hne 2 3 (by decide)) hp3, hga 2, hga 3]; decide
    rw [hsg', hsg2', ht0, ht1, ht2, ht3, hQ1, hQ2] at hpsd
    have hz : ((orbitQNat F u₁ v₂ + orbitQNat F v₁ v₂ : ℕ) : ℤ) ≤ 1 := by
      simp only [Nat.cast_add]; unfold orbitQ at hpsd; linarith [hnn u₁ u₂, hnn v₁ u₂]
    exact_mod_cast hz
  · -- Case 2: `(O01, 34)`
    intro a ha u₁ v₁ u₂ v₂ h4 hq₁ hq₂ hp0 hp1 hp2 hp3
    have hQ1 : orbitQ F u₁ v₁ = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₁ v₁).mp hq₁]; norm_num
    have hQ2 : orbitQ F u₂ v₂ = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₂ v₂).mp hq₂]; norm_num
    have hne : ∀ i j : Fin 5, i ≠ j → a i ≠ a j := fun i j hij h => hij (ha h)
    obtain ⟨hga, hsg, hsg2⟩ := kge_sum_g_explicit ha ![6, 4, 2, 2, 2]
    have hpsd := kge_eval4_nonneg F 8 (kgeExplicitG a ![6, 4, 2, 2, 2]) h4 5 5 3 4
    have hsg' : ∑ p : Fin 7, kgeExplicitG a ![6, 4, 2, 2, 2] p = 16 := by rw [hsg]; decide
    have hsg2' : ∑ p : Fin 7, kgeExplicitG a ![6, 4, 2, 2, 2] p * kgeExplicitG a ![6, 4, 2, 2, 2] p = 64 := by rw [hsg2]; decide
    have ht0 : kgeExplicitG a ![6, 4, 2, 2, 2] (orbitI u₁) + kgeExplicitG a ![6, 4, 2, 2, 2] (orbitJ u₁) = 10 := by rw [kge_g_sum_of_edgePair (hne 0 1 (by decide)) hp0, hga 0, hga 1]; decide
    have ht1 : kgeExplicitG a ![6, 4, 2, 2, 2] (orbitI v₁) + kgeExplicitG a ![6, 4, 2, 2, 2] (orbitJ v₁) = 8 := by rw [kge_g_sum_of_edgePair (hne 0 2 (by decide)) hp1, hga 0, hga 2]; decide
    have ht2 : kgeExplicitG a ![6, 4, 2, 2, 2] (orbitI u₂) + kgeExplicitG a ![6, 4, 2, 2, 2] (orbitJ u₂) = 10 := by rw [kge_g_sum_of_edgePair (hne 0 1 (by decide)) hp2, hga 0, hga 1]; decide
    have ht3 : kgeExplicitG a ![6, 4, 2, 2, 2] (orbitI v₂) + kgeExplicitG a ![6, 4, 2, 2, 2] (orbitJ v₂) = 4 := by rw [kge_g_sum_of_edgePair (hne 3 4 (by decide)) hp3, hga 3, hga 4]; decide
    rw [hsg', hsg2', ht0, ht1, ht2, ht3, hQ1, hQ2] at hpsd
    have hz : ((orbitQNat F u₁ v₂ + orbitQNat F v₁ v₂ : ℕ) : ℤ) ≤ 1 := by
      simp only [Nat.cast_add]; unfold orbitQ at hpsd; linarith [hnn u₁ u₂, hnn v₁ u₂]
    exact_mod_cast hz
  · -- Case 3: `(03, 12)`
    intro a ha u₁ v₁ u₂ v₂ h4 hq₁ hq₂ hp0 hp1 hp2 hp3
    have hQ1 : orbitQ F u₁ v₁ = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₁ v₁).mp hq₁]; norm_num
    have hQ2 : orbitQ F u₂ v₂ = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₂ v₂).mp hq₂]; norm_num
    have hne : ∀ i j : Fin 4, i ≠ j → a i ≠ a j := fun i j hij h => hij (ha h)
    obtain ⟨hga, hsg, hsg2⟩ := kge_sum_g_explicit ha ![1, 1, 1, 0]
    have hpsd := kge_eval4_nonneg F 1 (kgeExplicitG a ![1, 1, 1, 0]) h4 1 1 0 1
    have hsg' : ∑ p : Fin 7, kgeExplicitG a ![1, 1, 1, 0] p = 3 := by rw [hsg]; decide
    have hsg2' : ∑ p : Fin 7, kgeExplicitG a ![1, 1, 1, 0] p * kgeExplicitG a ![1, 1, 1, 0] p = 3 := by rw [hsg2]; decide
    have ht0 : kgeExplicitG a ![1, 1, 1, 0] (orbitI u₁) + kgeExplicitG a ![1, 1, 1, 0] (orbitJ u₁) = 2 := by rw [kge_g_sum_of_edgePair (hne 0 1 (by decide)) hp0, hga 0, hga 1]; decide
    have ht1 : kgeExplicitG a ![1, 1, 1, 0] (orbitI v₁) + kgeExplicitG a ![1, 1, 1, 0] (orbitJ v₁) = 2 := by rw [kge_g_sum_of_edgePair (hne 0 2 (by decide)) hp1, hga 0, hga 2]; decide
    have ht2 : kgeExplicitG a ![1, 1, 1, 0] (orbitI u₂) + kgeExplicitG a ![1, 1, 1, 0] (orbitJ u₂) = 1 := by rw [kge_g_sum_of_edgePair (hne 0 3 (by decide)) hp2, hga 0, hga 3]; decide
    have ht3 : kgeExplicitG a ![1, 1, 1, 0] (orbitI v₂) + kgeExplicitG a ![1, 1, 1, 0] (orbitJ v₂) = 2 := by rw [kge_g_sum_of_edgePair (hne 1 2 (by decide)) hp3, hga 1, hga 2]; decide
    rw [hsg', hsg2', ht0, ht1, ht2, ht3, hQ1, hQ2] at hpsd
    have hz : ((orbitQNat F u₁ v₂ + orbitQNat F v₁ v₂ : ℕ) : ℤ) ≤ 1 := by
      simp only [Nat.cast_add]; unfold orbitQ at hpsd; linarith
    exact_mod_cast hz
  · -- Case 4: `(03, 14)`
    intro a ha u₁ v₁ u₂ v₂ h4 hq₁ hq₂ hp0 hp1 hp2 hp3
    have hQ1 : orbitQ F u₁ v₁ = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₁ v₁).mp hq₁]; norm_num
    have hQ2 : orbitQ F u₂ v₂ = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u₂ v₂).mp hq₂]; norm_num
    have hne : ∀ i j : Fin 5, i ≠ j → a i ≠ a j := fun i j hij h => hij (ha h)
    obtain ⟨hga, hsg, hsg2⟩ := kge_sum_g_explicit ha ![2, 2, 1, 0, 1]
    have hpsd := kge_eval4_nonneg F 3 (kgeExplicitG a ![2, 2, 1, 0, 1]) h4 2 2 1 2
    have hsg' : ∑ p : Fin 7, kgeExplicitG a ![2, 2, 1, 0, 1] p = 6 := by rw [hsg]; decide
    have hsg2' : ∑ p : Fin 7, kgeExplicitG a ![2, 2, 1, 0, 1] p * kgeExplicitG a ![2, 2, 1, 0, 1] p = 10 := by rw [hsg2]; decide
    have ht0 : kgeExplicitG a ![2, 2, 1, 0, 1] (orbitI u₁) + kgeExplicitG a ![2, 2, 1, 0, 1] (orbitJ u₁) = 4 := by rw [kge_g_sum_of_edgePair (hne 0 1 (by decide)) hp0, hga 0, hga 1]; decide
    have ht1 : kgeExplicitG a ![2, 2, 1, 0, 1] (orbitI v₁) + kgeExplicitG a ![2, 2, 1, 0, 1] (orbitJ v₁) = 3 := by rw [kge_g_sum_of_edgePair (hne 0 2 (by decide)) hp1, hga 0, hga 2]; decide
    have ht2 : kgeExplicitG a ![2, 2, 1, 0, 1] (orbitI u₂) + kgeExplicitG a ![2, 2, 1, 0, 1] (orbitJ u₂) = 2 := by rw [kge_g_sum_of_edgePair (hne 0 3 (by decide)) hp2, hga 0, hga 3]; decide
    have ht3 : kgeExplicitG a ![2, 2, 1, 0, 1] (orbitI v₂) + kgeExplicitG a ![2, 2, 1, 0, 1] (orbitJ v₂) = 3 := by rw [kge_g_sum_of_edgePair (hne 1 4 (by decide)) hp3, hga 1, hga 4]; decide
    rw [hsg', hsg2', ht0, ht1, ht2, ht3, hQ1, hQ2] at hpsd
    have hz : ((orbitQNat F u₁ v₂ + orbitQNat F v₁ v₂ : ℕ) : ℤ) ≤ 1 := by
      simp only [Nat.cast_add]; unfold orbitQ at hpsd; linarith [hnn u₁ u₂, hnn v₁ u₂]
    exact_mod_cast hz

/-- **Theorem 5 (`p2_single_kg_c4_mate_exclusions` — Single `KG`-Pair `C₄`-Triangle-Mate Exclusions):**
On **ANY** `InvolutionFrame G t`, let `P = (u, v)` be ANY `KG(7, 2)` `q₂`-pair (`|T| = 4` where
`T := orbitPairSupp u v`), and let `w₁, w₂` be ANY two distinct common `Q = 1` neighbor orbits
(`({u, v, w₁, w₂} : Finset (Fin 42)).card = 4`, `Q(u, w₁) = Q(v, w₁) = Q(u, w₂) = Q(v, w₂) = 1`).
Then:
1. **`pair(w₁) = pair(w₂)` meeting `T` once is impossible** (`(orbitEdgePair w₁ ∩ T).card = 1 →
   orbitEdgePair w₁ ≠ orbitEdgePair w₂`, via `[4; 3e_p + 1_{T\{p}} + 2e_q; 3,3,2,2]`, `-20`);
2. **If `orbitEdgePair w₁ ⊆ T`, then `Disjoint (orbitEdgePair w₂) T`** (forcing `w₂` strictly
   inside `Fin 7 \ T`, only `6` orbits! Proved across all `10` subcases via `3` unified exact
   `M_-` witnesses: `-20`, `-56`, `-14`). -/
theorem p2_single_kg_c4_mate_exclusions (F : InvolutionFrame G t)
    {u v w₁ w₂ : Fin 42}
    (h4 : ({u, v, w₁, w₂} : Finset (Fin 42)).card = 4)
    (hq : IsOrbitQ2 F u v)
    (hT : (orbitPairSupp u v).card = 4)
    (hq1u : orbitQNat F u w₁ = 1) (hq1v : orbitQNat F v w₁ = 1)
    (hq2u : orbitQNat F u w₂ = 1) (hq2v : orbitQNat F v w₂ = 1) :
    let T := orbitPairSupp u v
    ((orbitEdgePair w₁ ∩ T).card = 1 → orbitEdgePair w₁ ≠ orbitEdgePair w₂) ∧
    (orbitEdgePair w₁ ⊆ T → Disjoint (orbitEdgePair w₂) T) := by
  let T := orbitPairSupp u v
  have hT' : T.card = 4 := hT
  have hQ : orbitQ F u v = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F u v).mp hq]; norm_num
  have hQ1u : orbitQ F u w₁ = 1 := by simp [orbitQ, hq1u]
  have hQ1v : orbitQ F v w₁ = 1 := by simp [orbitQ, hq1v]
  have hQ2u : orbitQ F u w₂ = 1 := by simp [orbitQ, hq2u]
  have hQ2v : orbitQ F v w₂ = 1 := by simp [orbitQ, hq2v]
  have hnn : 0 ≤ orbitQ F w₁ w₂ := Nat.cast_nonneg _
  have hw_card2 : ∀ x : Fin 42, (orbitEdgePair x).card = 2 := fun x =>
    Finset.card_pair (orbitI_ne_orbitJ x)
  have h_extract_pq : ∀ x : Fin 42, (orbitEdgePair x ∩ T).card = 1 →
      ∃ p q : Fin 7, p ∈ T ∧ q ∉ T ∧ p ≠ q ∧ orbitEdgePair x = {p, q} := by
    intro x h1
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hp_in : p ∈ orbitEdgePair x ∩ T := by rw [hp]; simp
    have hp_x : p ∈ orbitEdgePair x := (Finset.mem_inter.mp hp_in).1
    have hp_T : p ∈ T := (Finset.mem_inter.mp hp_in).2
    have her : ((orbitEdgePair x).erase p).card = 1 := by
      rw [Finset.card_erase_of_mem hp_x, hw_card2 x]
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp her
    have hq_in : q ∈ (orbitEdgePair x).erase p := by rw [hq_eq]; simp
    have hqp : q ≠ p := (Finset.mem_erase.mp hq_in).1
    have hq_x : q ∈ orbitEdgePair x := (Finset.mem_erase.mp hq_in).2
    have hq_notT : q ∉ T := fun hqT => by
      have hm : q ∈ orbitEdgePair x ∩ T := Finset.mem_inter.mpr ⟨hq_x, hqT⟩
      rw [hp, Finset.mem_singleton] at hm; exact hqp hm
    have heq : orbitEdgePair x = {p, q} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz; by_cases hzp : z = p
        · exact Or.inl hzp
        · right; have hm : z ∈ (orbitEdgePair x).erase p := Finset.mem_erase.mpr ⟨hzp, hz⟩
          rw [hq_eq, Finset.mem_singleton] at hm; exact hm
      · rintro (rfl | rfl); exact hp_x; exact hq_x
    exact ⟨p, q, hp_T, hq_notT, hqp.symm, heq⟩
  constructor
  · -- Part 1: `pair(w₁) = pair(w₂) = {p, q}` (`p ∈ T, q ∉ T`) ⇒ `-20`
    intro h1 heq12
    obtain ⟨p, q, hpT, hqT, hpq, hpw1⟩ := h_extract_pq w₁ h1
    have hpw2 : orbitEdgePair w₂ = {p, q} := heq12.symm.trans hpw1
    let g : Fin 7 → ℤ := fun x => if x = p then 3 else if x = q then 2 else if x ∈ T then 1 else 0
    have hsum_g : ∀ (a b c : ℤ),
        (∑ x : Fin 7, if x = p then a else if x = q then b else if x ∈ T then c else 0) =
          a + b + 3 * c := by
      intro a b c
      have hpt : ∀ x : Fin 7,
          (if x = p then a else if x = q then b else if x ∈ T then c else 0) =
          (if x = p then a else 0) + (if x = q then b else 0) + (if x ∈ T.erase p then c else 0) := fun x => by
        by_cases hxp : x = p
        · subst hxp; simp [hpq]
        · by_cases hxq : x = q
          · subst hxq; simp [hpq.symm, hqT]
          · simp [hxp, hxq]
      simp_rw [hpt]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        kge_sum_g_on_set, Finset.card_erase_of_mem hpT, hT']; norm_num
    have hsg : ∑ x : Fin 7, g x = 8 := by simpa [g] using hsum_g 3 2 1
    have hsg2 : ∑ x : Fin 7, g x * g x = 16 := by
      have hpt : ∀ x : Fin 7, g x * g x =
          if x = p then 9 else if x = q then 4 else if x ∈ T then 1 else 0 := fun x => by
        dsimp only [g]; split_ifs <;> norm_num
      simp_rw [hpt]; simpa using hsum_g 9 4 1
    have hTsum : (g (orbitI u) + g (orbitJ u)) + (g (orbitI v) + g (orbitJ v)) = 6 := by
      rw [kge_g_sum_of_pairSupp hT rfl]
      rw [← Finset.add_sum_erase _ _ hpT]
      have hgp : g p = 3 := by simp [g]
      have hrest : ∑ x ∈ T.erase p, g x = 3 := by
        have h1 : ∀ x ∈ T.erase p, g x = 1 := fun x hx => by
          have hxp := (Finset.mem_erase.mp hx).1
          have hxT := (Finset.mem_erase.mp hx).2
          have hxq : x ≠ q := fun h => hqT (h ▸ hxT)
          simp [g, hxp, hxq, hxT]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hpT, hT]; norm_num
      rw [hgp, hrest]; norm_num
    have hw1s : g (orbitI w₁) + g (orbitJ w₁) = 5 := by
      rw [kge_g_sum_of_edgePair hpq hpw1]; simp [g, hpq.symm]
    have hw2s : g (orbitI w₂) + g (orbitJ w₂) = 5 := by
      rw [kge_g_sum_of_edgePair hpq hpw2]; simp [g, hpq.symm]
    have hpsd := kge_eval4_nonneg F 4 g h4 3 3 2 2
    rw [hsg, hsg2, hw1s, hw2s, hQ, hQ1u, hQ1v, hQ2u, hQ2v] at hpsd
    linarith
  · -- Part 2: `pair(w₁) ⊆ T` ⇒ `Disjoint (pair(w₂)) T`
    intro hw1_sub
    by_contra hndisj
    have hpos : 0 < (orbitEdgePair w₂ ∩ T).card :=
      Finset.card_pos.mpr (Finset.not_disjoint_iff.mp hndisj |> fun ⟨x, hx1, hx2⟩ =>
        ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩)
    have hle2 : (orbitEdgePair w₂ ∩ T).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (hw_card2 w₂).le
    have h1or2 : (orbitEdgePair w₂ ∩ T).card = 2 ∨ (orbitEdgePair w₂ ∩ T).card = 1 := by omega
    rcases h1or2 with hc2 | hc1
    · -- Subcase 2.1: `pair(w₂) ⊆ T` too! Single witness `[4; 2·1_T; 2, 2, 1, 1]` ⇒ `-20`!
      have hw2_sub : orbitEdgePair w₂ ⊆ T := by
        have heq : orbitEdgePair w₂ ∩ T = orbitEdgePair w₂ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc2, hw_card2 w₂])
        exact Finset.inter_eq_left.mp heq
      let g : Fin 7 → ℤ := fun x => if x ∈ T then 2 else 0
      have hsg : ∑ x : Fin 7, g x = 8 := by dsimp only [g]; rw [kge_sum_g_on_set, hT']; norm_num
      have hsg2 : ∑ x : Fin 7, g x * g x = 16 := by
        have hpt : ∀ x : Fin 7, g x * g x = if x ∈ T then 4 else 0 := fun x => by
          dsimp only [g]; split_ifs <;> norm_num
        simp_rw [hpt, kge_sum_g_on_set, hT']; norm_num
      have hTsum : (g (orbitI u) + g (orbitJ u)) + (g (orbitI v) + g (orbitJ v)) = 8 := by
        rw [kge_g_sum_of_pairSupp hT' rfl]
        have h1 : ∀ x ∈ T, g x = 2 := fun x hx => by simp [g, hx]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, hT']; norm_num
      have hw1s : g (orbitI w₁) + g (orbitJ w₁) = 4 := by
        have hi : orbitI w₁ ∈ T := hw1_sub (by simp [orbitEdgePair])
        have hj : orbitJ w₁ ∈ T := hw1_sub (by simp [orbitEdgePair])
        simp [g, hi, hj]
      have hw2s : g (orbitI w₂) + g (orbitJ w₂) = 4 := by
        have hi : orbitI w₂ ∈ T := hw2_sub (by simp [orbitEdgePair])
        have hj : orbitJ w₂ ∈ T := hw2_sub (by simp [orbitEdgePair])
        simp [g, hi, hj]
      have hpsd := kge_eval4_nonneg F 4 g h4 2 2 1 1
      rw [hsg, hsg2, hw1s, hw2s, hQ, hQ1u, hQ1v, hQ2u, hQ2v] at hpsd
      linarith
    · -- Subcase 2.2: `pair(w₂) = {p, q}` with `p ∈ T, q ∉ T`
      obtain ⟨p, q, hpT, hqT, hpq, hpw2⟩ := h_extract_pq w₂ hc1
      by_cases hp_in : p ∈ orbitEdgePair w₁
      · -- Subcase 2.2a (`p ∈ pair(w₁)`): `pair(w₁) = {p, r} ⊆ T`, witness `[4; 3e_p + 2e_r + 1_{T\{p,r}} + e_q; 3,3,2,2]` ⇒ `-56`
        have her : ((orbitEdgePair w₁).erase p).card = 1 := by
          rw [Finset.card_erase_of_mem hp_in, hw_card2 w₁]
        obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp her
        have hr_in : r ∈ (orbitEdgePair w₁).erase p := by rw [hr_eq]; simp
        have hrp : r ≠ p := (Finset.mem_erase.mp hr_in).1
        have hr_w1 : r ∈ orbitEdgePair w₁ := (Finset.mem_erase.mp hr_in).2
        have hrT : r ∈ T := hw1_sub hr_w1
        have hrq : r ≠ q := fun h => hqT (h ▸ hrT)
        have hpw1 : orbitEdgePair w₁ = {p, r} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz; by_cases hzp : z = p
            · exact Or.inl hzp
            · right; have hm : z ∈ (orbitEdgePair w₁).erase p := Finset.mem_erase.mpr ⟨hzp, hz⟩
              rw [hr_eq, Finset.mem_singleton] at hm; exact hm
          · rintro (rfl | rfl); exact hp_in; exact hr_w1
        let g : Fin 7 → ℤ := fun x =>
          if x = p then 3 else if x = r then 2 else if x = q then 1 else if x ∈ T then 1 else 0
        have hTer2 : ((T.erase p).erase r).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hrp, hrT⟩),
            Finset.card_erase_of_mem hpT, hT]
        have hsum_g : ∀ (a b c d : ℤ),
            (∑ x : Fin 7, if x = p then a else if x = r then b else if x = q then c else if x ∈ T then d else 0) =
              a + b + c + 2 * d := by
          intro a b c d
          have hpt : ∀ x : Fin 7,
              (if x = p then a else if x = r then b else if x = q then c else if x ∈ T then d else 0) =
              (if x = p then a else 0) + (if x = r then b else 0) +
              (if x = q then c else 0) + (if x ∈ (T.erase p).erase r then d else 0) := fun x => by
            by_cases hxp : x = p
            · subst hxp; simp [hrp.symm, hpq]
            · by_cases hxr : x = r
              · subst hxr; simp [hrp, hrq]
              · by_cases hxq : x = q
                · subst hxq; simp [hpq.symm, hrq.symm, hqT]
                · simp [hxp, hxr, hxq]
          simp_rw [hpt]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            kge_sum_g_on_set, hTer2]; norm_num
        have hsg : ∑ x : Fin 7, g x = 8 := by simpa [g] using hsum_g 3 2 1 1
        have hsg2 : ∑ x : Fin 7, g x * g x = 16 := by
          have hpt : ∀ x : Fin 7, g x * g x =
              if x = p then 9 else if x = r then 4 else if x = q then 1 else if x ∈ T then 1 else 0 := fun x => by
            dsimp only [g]; split_ifs <;> norm_num
          simp_rw [hpt]; simpa using hsum_g 9 4 1 1
        have hTsum : (g (orbitI u) + g (orbitJ u)) + (g (orbitI v) + g (orbitJ v)) = 7 := by
          rw [kge_g_sum_of_pairSupp hT rfl, ← Finset.add_sum_erase _ _ hpT,
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrp, hrT⟩)]
          have hgp : g p = 3 := by simp [g]
          have hgr : g r = 2 := by simp [g, hrp]
          have hrest : ∑ x ∈ (T.erase p).erase r, g x = 2 := by
            have h1 : ∀ x ∈ (T.erase p).erase r, g x = 1 := fun x hx => by
              have hxr := (Finset.mem_erase.mp hx).1
              have hxp := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              have hxT := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
              have hxq : x ≠ q := fun h => hqT (h ▸ hxT)
              simp [g, hxp, hxr, hxq, hxT]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, hTer2]; norm_num
          rw [hgp, hgr, hrest]; norm_num
        have hw1s : g (orbitI w₁) + g (orbitJ w₁) = 5 := by
          rw [kge_g_sum_of_edgePair hrp.symm hpw1]; simp [g, hrp]
        have hw2s : g (orbitI w₂) + g (orbitJ w₂) = 4 := by
          rw [kge_g_sum_of_edgePair hpq hpw2]; simp [g, hpq.symm, hrq.symm]
        have hpsd := kge_eval4_nonneg F 4 g h4 3 3 2 2
        rw [hsg, hsg2, hw1s, hw2s, hQ, hQ1u, hQ1v, hQ2u, hQ2v] at hpsd
        linarith
      · -- Subcase 2.2b (`p ∉ pair(w₁)`): `s` = unique 4th vertex of `T \ (pair(w₁) ∪ {p})`, witness `[6; 3·1_{T\{s}} + 2e_s + e_q; 4,4,3,2]` ⇒ `-14`
        let S3 : Finset (Fin 7) := insert p (orbitEdgePair w₁)
        have hS3_sub : S3 ⊆ T := Finset.insert_subset hpT hw1_sub
        have hS3_card : S3.card = 3 := by
          rw [Finset.card_insert_of_notMem hp_in, hw_card2 w₁]
        have hTs_card : (T \ S3).card = 1 := by
          rw [Finset.card_sdiff_of_subset hS3_sub, hT, hS3_card]
        obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hTs_card
        have hs_in : s ∈ T \ S3 := by rw [hs_eq]; simp
        have hsT : s ∈ T := (Finset.mem_sdiff.mp hs_in).1
        have hs_notS3 : s ∉ S3 := (Finset.mem_sdiff.mp hs_in).2
        have hsq : s ≠ q := fun h => hqT (h ▸ hsT)
        have hps : p ≠ s := fun h => hs_notS3 (h ▸ Finset.mem_insert_self p _)
        have hsw1 : s ∉ orbitEdgePair w₁ := fun h => hs_notS3 (Finset.mem_insert_of_mem h)
        let g : Fin 7 → ℤ := fun x =>
          if x = s then 2 else if x = q then 1 else if x ∈ T then 3 else 0
        have hsum_g : ∀ (a b c : ℤ),
            (∑ x : Fin 7, if x = s then a else if x = q then b else if x ∈ T then c else 0) =
              a + b + 3 * c := by
          intro a b c
          have hpt : ∀ x : Fin 7,
              (if x = s then a else if x = q then b else if x ∈ T then c else 0) =
              (if x = s then a else 0) + (if x = q then b else 0) + (if x ∈ T.erase s then c else 0) := fun x => by
            by_cases hxs : x = s
            · subst hxs; simp [hsq]
            · by_cases hxq : x = q
              · subst hxq; simp [hsq.symm, hqT]
              · simp [hxs, hxq]
          simp_rw [hpt]
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            kge_sum_g_on_set, Finset.card_erase_of_mem hsT, hT']; norm_num
        have hsg : ∑ x : Fin 7, g x = 12 := by simpa [g] using hsum_g 2 1 3
        have hsg2 : ∑ x : Fin 7, g x * g x = 32 := by
          have hpt : ∀ x : Fin 7, g x * g x =
              if x = s then 4 else if x = q then 1 else if x ∈ T then 9 else 0 := fun x => by
            dsimp only [g]; split_ifs <;> norm_num
          simp_rw [hpt]; simpa using hsum_g 4 1 9
        have hTsum : (g (orbitI u) + g (orbitJ u)) + (g (orbitI v) + g (orbitJ v)) = 11 := by
          rw [kge_g_sum_of_pairSupp hT rfl, ← Finset.add_sum_erase _ _ hsT]
          have hgs : g s = 2 := by simp [g]
          have hrest : ∑ x ∈ T.erase s, g x = 9 := by
            have h1 : ∀ x ∈ T.erase s, g x = 3 := fun x hx => by
              have hxs := (Finset.mem_erase.mp hx).1
              have hxT := (Finset.mem_erase.mp hx).2
              have hxq : x ≠ q := fun h => hqT (h ▸ hxT)
              simp [g, hxs, hxq, hxT]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hsT, hT]; norm_num
          rw [hgs, hrest]; norm_num
        have hw1s : g (orbitI w₁) + g (orbitJ w₁) = 6 := by
          have hiT : orbitI w₁ ∈ T := hw1_sub (by simp [orbitEdgePair])
          have hjT : orbitJ w₁ ∈ T := hw1_sub (by simp [orbitEdgePair])
          have his : orbitI w₁ ≠ s := fun h => hsw1 (h ▸ by simp [orbitEdgePair])
          have hjs : orbitJ w₁ ≠ s := fun h => hsw1 (h ▸ by simp [orbitEdgePair])
          have hiq : orbitI w₁ ≠ q := fun h => hqT (h ▸ hiT)
          have hjq : orbitJ w₁ ≠ q := fun h => hqT (h ▸ hjT)
          simp [g, hiT, hjT, his, hjs, hiq, hjq]
        have hw2s : g (orbitI w₂) + g (orbitJ w₂) = 4 := by
          rw [kge_g_sum_of_edgePair hpq hpw2]
          simp [g, hps, hpq, hpT, hsq.symm]
        have hpsd := kge_eval4_nonneg F 6 g h4 4 4 3 2
        rw [hsg, hsg2, hw1s, hw2s, hQ, hQ1u, hQ1v, hQ2u, hQ2v] at hpsd
        linarith

/-- **Theorem 6 (`p2_kg_three_pair_must_cross` — Pure-`KG` `3`-Pair Must-Crosses):**
On **ANY** `InvolutionFrame G t`, for `3` pairwise-disjoint `KG(7, 2)` `q₂`-pairs
`P₁ = (u₁, v₁), P₂ = (u₂, v₂), P₃ = (u₃, v₃)` (`o = ![u₁, v₁, u₂, v₂, u₃, v₃]` injective):
1. **Family 1 (`2` pairs on `T₁` + `1` pair on `T₂` with `|T₁| = |T₂| = 4, |T₁ ∩ T₂| = 1`):**
   `[0; 0, 2, 2, 2, -2, -2, -2; 2, 2, 2, 2, -3, -3]` yields `-20` at zero cross, forcing
   **`1 ≤ ∑_{x ∈ P₁ ∪ P₂} ∑_{y ∈ P₃} orbitQNat F x y`** (independent of `Q(P₁, P₂)`);
2. **Family 2 (`{(01, 23), (O01, 24), (34, 56)}`):**
   `[0; 7, 7, 5, -3, -3, -6, -6; 8, 5, 8, 5, -10, -11]` yields `-18` at zero cross, forcing
   **`1 ≤ ∑_{x ∈ P₁ ∪ P₂} ∑_{y ∈ P₃} orbitQNat F x y`** (independent of `Q(P₁, P₂)`). -/
theorem p2_kg_three_pair_must_cross (F : InvolutionFrame G t) :
    (∀ {T₁ T₂ : Finset (Fin 7)}, T₁.card = 4 → T₂.card = 4 → (T₁ ∩ T₂).card = 1 →
      ∀ {o : Fin 6 → Fin 42}, Function.Injective o →
        IsOrbitQ2 F (o 0) (o 1) → IsOrbitQ2 F (o 2) (o 3) → IsOrbitQ2 F (o 4) (o 5) →
        orbitPairSupp (o 0) (o 1) = T₁ → orbitPairSupp (o 2) (o 3) = T₁ →
        orbitPairSupp (o 4) (o 5) = T₂ →
        1 ≤ (orbitQNat F (o 0) (o 4) + orbitQNat F (o 0) (o 5) +
             orbitQNat F (o 1) (o 4) + orbitQNat F (o 1) (o 5) +
             orbitQNat F (o 2) (o 4) + orbitQNat F (o 2) (o 5) +
             orbitQNat F (o 3) (o 4) + orbitQNat F (o 3) (o 5))) ∧
    (∀ {a : Fin 7 → Fin 7}, Function.Injective a →
      ∀ {o : Fin 6 → Fin 42}, Function.Injective o →
        IsOrbitQ2 F (o 0) (o 1) → IsOrbitQ2 F (o 2) (o 3) → IsOrbitQ2 F (o 4) (o 5) →
        orbitEdgePair (o 0) = {a 0, a 1} → orbitEdgePair (o 1) = {a 2, a 3} →
        orbitEdgePair (o 2) = {a 0, a 1} → orbitEdgePair (o 3) = {a 2, a 4} →
        orbitEdgePair (o 4) = {a 3, a 4} → orbitEdgePair (o 5) = {a 5, a 6} →
        1 ≤ (orbitQNat F (o 0) (o 4) + orbitQNat F (o 0) (o 5) +
             orbitQNat F (o 1) (o 4) + orbitQNat F (o 1) (o 5) +
             orbitQNat F (o 2) (o 4) + orbitQNat F (o 2) (o 5) +
             orbitQNat F (o 3) (o 4) + orbitQNat F (o 3) (o 5))) := by
  have hnn : ∀ x y : Fin 42, 0 ≤ orbitQ F x y := fun x y => Nat.cast_nonneg _
  constructor
  · -- Family 1: `g(p) = 2*(1_{T₁} - 1_{T₂})`, `c = ![2, 2, 2, 2, -3, -3]`
    intro T₁ T₂ hT1 hT2 hinter o ho hq0 hq2 hq4 hS0 hS2 hS4
    let g : Fin 7 → ℤ := fun p => 2 * ((if p ∈ T₁ then (1 : ℤ) else 0) - (if p ∈ T₂ then (1 : ℤ) else 0))
    have hsg : ∑ p : Fin 7, g p = 0 := by
      dsimp only [g]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, kge_sum_g_on_set, kge_sum_g_on_set, hT1, hT2]
      norm_num
    have hsg2 : ∑ p : Fin 7, g p * g p = 24 := by
      have hpt : ∀ p : Fin 7, g p * g p =
          4 * (if p ∈ T₁ then (1 : ℤ) else 0) + 4 * (if p ∈ T₂ then (1 : ℤ) else 0) -
          8 * (if p ∈ T₁ ∩ T₂ then (1 : ℤ) else 0) := fun p => by
        dsimp only [g]; by_cases h1 : p ∈ T₁ <;> by_cases h2 : p ∈ T₂ <;> simp [h1, h2]
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        kge_sum_g_on_set, hT1, hT2, hinter]
      norm_num
    have hT1_sum : ∑ p ∈ T₁, g p = 6 := by
      dsimp only [g]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      have h1 : ∑ p ∈ T₁, (if p ∈ T₁ then (1 : ℤ) else 0) = 4 := by
        rw [Finset.sum_congr rfl (fun p hp => ite_eq_left hp), Finset.sum_const, hT1]; norm_num
      have h2 : ∑ p ∈ T₁, (if p ∈ T₂ then (1 : ℤ) else 0) = 1 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hf : T₁.filter (fun p => p ∈ T₂) = T₁ ∩ T₂ := by ext p; simp
        rw [hf, hinter]; norm_num
      rw [h1, h2]; norm_num
    have hT2_sum : ∑ p ∈ T₂, g p = -6 := by
      dsimp only [g]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      have h1 : ∑ p ∈ T₂, (if p ∈ T₁ then (1 : ℤ) else 0) = 1 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hf : T₂.filter (fun p => p ∈ T₁) = T₁ ∩ T₂ := by ext p; simp [and_comm]
        rw [hf, hinter]; norm_num
      have h2 : ∑ p ∈ T₂, (if p ∈ T₂ then (1 : ℤ) else 0) = 4 := by
        rw [Finset.sum_congr rfl (fun p hp => ite_eq_left hp), Finset.sum_const, hT2]; norm_num
      rw [h1, h2]; norm_num
    have hP0 := kge_g_sum_of_pairSupp (g := g) hT1 hS0
    have hP2 := kge_g_sum_of_pairSupp (g := g) hT1 hS2
    have hP4 := kge_g_sum_of_pairSupp (g := g) hT2 hS4
    rw [hT1_sum] at hP0 hP2
    rw [hT2_sum] at hP4
    have hQ0 : orbitQ F (o 0) (o 1) = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F _ _).mp hq0]; norm_num
    have hQ2 : orbitQ F (o 2) (o 3) = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F _ _).mp hq2]; norm_num
    have hQ4 : orbitQ F (o 4) (o 5) = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F _ _).mp hq4]; norm_num
    have hpsd := vPlusMMinusQuad_supportVec_nonneg F 0 g ho ![2, 2, 2, 2, -3, -3]
    simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      orbitQ_self_eq_zero,
      orbitQ_symm F (o 1) (o 0), orbitQ_symm F (o 2) (o 0), orbitQ_symm F (o 3) (o 0),
      orbitQ_symm F (o 4) (o 0), orbitQ_symm F (o 5) (o 0),
      orbitQ_symm F (o 2) (o 1), orbitQ_symm F (o 3) (o 1), orbitQ_symm F (o 4) (o 1),
      orbitQ_symm F (o 5) (o 1),
      orbitQ_symm F (o 3) (o 2), orbitQ_symm F (o 4) (o 2), orbitQ_symm F (o 5) (o 2),
      orbitQ_symm F (o 4) (o 3), orbitQ_symm F (o 5) (o 3),
      orbitQ_symm F (o 5) (o 4),
      hsg, hsg2, hQ0, hQ2, hQ4] at hpsd
    by_contra hlt
    have h0_nat : orbitQNat F (o 0) (o 4) + orbitQNat F (o 0) (o 5) +
        orbitQNat F (o 1) (o 4) + orbitQNat F (o 1) (o 5) +
        orbitQNat F (o 2) (o 4) + orbitQNat F (o 2) (o 5) +
        orbitQNat F (o 3) (o 4) + orbitQNat F (o 3) (o 5) = 0 := by omega
    have h0_z : orbitQ F (o 0) (o 4) + orbitQ F (o 0) (o 5) +
        orbitQ F (o 1) (o 4) + orbitQ F (o 1) (o 5) +
        orbitQ F (o 2) (o 4) + orbitQ F (o 2) (o 5) +
        orbitQ F (o 3) (o 4) + orbitQ F (o 3) (o 5) = 0 := by
      unfold orbitQ; exact_mod_cast h0_nat
    linarith [hP0, hP2, hP4, h0_z, hnn (o 0) (o 2), hnn (o 0) (o 3), hnn (o 1) (o 2), hnn (o 1) (o 3)]
  · -- Family 2: `{(01, 23), (O01, 24), (34, 56)}`, witness `[0; 7,7,5,-3,-3,-6,-6; 8,5,8,5,-10,-11]` ⇒ `-18`
    intro a ha o ho hq0 hq2 hq4 hp0 hp1 hp2 hp3 hp4 hp5
    have hne : ∀ i j : Fin 7, i ≠ j → a i ≠ a j := fun i j hij h => hij (ha h)
    obtain ⟨hga, hsg, hsg2⟩ := kge_sum_g_explicit ha ![7, 7, 5, -3, -3, -6, -6]
    have hsg' : ∑ p : Fin 7, kgeExplicitG a ![7, 7, 5, -3, -3, -6, -6] p = 1 := by rw [hsg]; decide
    have hsg2' : ∑ p : Fin 7, kgeExplicitG a ![7, 7, 5, -3, -3, -6, -6] p * kgeExplicitG a ![7, 7, 5, -3, -3, -6, -6] p = 213 := by rw [hsg2]; decide
    have ht0 : kgeExplicitG a ![7, 7, 5, -3, -3, -6, -6] (orbitI (o 0)) + kgeExplicitG a ![7, 7, 5, -3, -3, -6, -6] (orbitJ (o 0)) = 14 := by rw [kge_g_sum_of_edgePair (hne 0 1 (by decide)) hp0, hga 0, hga 1]; decide
    have ht1 : kgeExplicitG a ![7, 7, 5, -3, -3, -6, -6] (orbitI (o 1)) + kgeExplicitG a ![7, 7, 5, -3, -3, -6, -6] (orbitJ (o 1)) = 2 := by rw [kge_g_sum_of_edgePair (hne 2 3 (by decide)) hp1, hga 2, hga 3]; decide
    have ht2 : kgeExplicitG a ![7, 7, 5, -3, -3, -6, -6] (orbitI (o 2)) + kgeExplicitG a ![7, 7, 5, -3, -3, -6, -6] (orbitJ (o 2)) = 14 := by rw [kge_g_sum_of_edgePair (hne 0 1 (by decide)) hp2, hga 0, hga 1]; decide
    have ht3 : kgeExplicitG a ![7, 7, 5, -3, -3, -6, -6] (orbitI (o 3)) + kgeExplicitG a ![7, 7, 5, -3, -3, -6, -6] (orbitJ (o 3)) = 2 := by rw [kge_g_sum_of_edgePair (hne 2 4 (by decide)) hp3, hga 2, hga 4]; decide
    have ht4 : kgeExplicitG a ![7, 7, 5, -3, -3, -6, -6] (orbitI (o 4)) + kgeExplicitG a ![7, 7, 5, -3, -3, -6, -6] (orbitJ (o 4)) = -6 := by rw [kge_g_sum_of_edgePair (hne 3 4 (by decide)) hp4, hga 3, hga 4]; decide
    have ht5 : kgeExplicitG a ![7, 7, 5, -3, -3, -6, -6] (orbitI (o 5)) + kgeExplicitG a ![7, 7, 5, -3, -3, -6, -6] (orbitJ (o 5)) = -12 := by rw [kge_g_sum_of_edgePair (hne 5 6 (by decide)) hp5, hga 5, hga 6]; decide
    have hQ0 : orbitQ F (o 0) (o 1) = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F _ _).mp hq0]; norm_num
    have hQ2 : orbitQ F (o 2) (o 3) = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F _ _).mp hq2]; norm_num
    have hQ4 : orbitQ F (o 4) (o 5) = 2 := by rw [orbitQ, (isOrbitQ2_iff_orbitQNat_eq_two F _ _).mp hq4]; norm_num
    have hpsd := vPlusMMinusQuad_supportVec_nonneg F 0 (kgeExplicitG a ![7, 7, 5, -3, -3, -6, -6]) ho ![8, 5, 8, 5, -10, -11]
    simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      orbitQ_self_eq_zero,
      orbitQ_symm F (o 1) (o 0), orbitQ_symm F (o 2) (o 0), orbitQ_symm F (o 3) (o 0),
      orbitQ_symm F (o 4) (o 0), orbitQ_symm F (o 5) (o 0),
      orbitQ_symm F (o 2) (o 1), orbitQ_symm F (o 3) (o 1), orbitQ_symm F (o 4) (o 1),
      orbitQ_symm F (o 5) (o 1),
      orbitQ_symm F (o 3) (o 2), orbitQ_symm F (o 4) (o 2), orbitQ_symm F (o 5) (o 2),
      orbitQ_symm F (o 4) (o 3), orbitQ_symm F (o 5) (o 3),
      orbitQ_symm F (o 5) (o 4),
      hsg', hsg2', ht0, ht1, ht2, ht3, ht4, ht5, hQ0, hQ2, hQ4] at hpsd
    by_contra hlt
    have h0_nat : orbitQNat F (o 0) (o 4) + orbitQNat F (o 0) (o 5) +
        orbitQNat F (o 1) (o 4) + orbitQNat F (o 1) (o 5) +
        orbitQNat F (o 2) (o 4) + orbitQNat F (o 2) (o 5) +
        orbitQNat F (o 3) (o 4) + orbitQNat F (o 3) (o 5) = 0 := by omega
    have hq04 : orbitQ F (o 0) (o 4) = 0 := by simp [orbitQ, show orbitQNat F (o 0) (o 4) = 0 by omega]
    have hq05 : orbitQ F (o 0) (o 5) = 0 := by simp [orbitQ, show orbitQNat F (o 0) (o 5) = 0 by omega]
    have hq14 : orbitQ F (o 1) (o 4) = 0 := by simp [orbitQ, show orbitQNat F (o 1) (o 4) = 0 by omega]
    have hq15 : orbitQ F (o 1) (o 5) = 0 := by simp [orbitQ, show orbitQNat F (o 1) (o 5) = 0 by omega]
    have hq24 : orbitQ F (o 2) (o 4) = 0 := by simp [orbitQ, show orbitQNat F (o 2) (o 4) = 0 by omega]
    have hq25 : orbitQ F (o 2) (o 5) = 0 := by simp [orbitQ, show orbitQNat F (o 2) (o 5) = 0 by omega]
    have hq34 : orbitQ F (o 3) (o 4) = 0 := by simp [orbitQ, show orbitQNat F (o 3) (o 4) = 0 by omega]
    have hq35 : orbitQ F (o 3) (o 5) = 0 := by simp [orbitQ, show orbitQNat F (o 3) (o 5) = 0 by omega]
    rw [hq04, hq05, hq14, hq15, hq24, hq25, hq34, hq35] at hpsd
    linarith [hnn (o 0) (o 2), hnn (o 0) (o 3), hnn (o 1) (o 2), hnn (o 1) (o 3)]

end FrameEvaluator

end P2KGExtraDefs

end Graphs.Conway99
