import Graphs.Conway99.SubsetEdgeBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 Shifting-Binomial `K_m` Identity, `e(K₁₁) = 22 ⟹ α = 22`, and Sharp `e(K_m)` Bounds

Formalizes the zero-computer shifting-binomial identity and all corollaries for **ANY** Conway-99
graph `G = srg(99, 14, 1, 2)` and **ANY** vertex subset `K : Finset V` (**zero symmetry, zero
`#L₂(3) = 0`, zero floating point, zero `ℝ`, zero `native_decide`, zero `sorry`, strictly standard
axioms**):

1. **Master Shifting-Binomial Identity (`conway99_shifting_binomial_identity`):**
   Setting `t = 1` in `srg_outer_deg_shifted_quad_eq` (`Graphs.Conway99.SubsetEdgeBounds`) and
   completing the square around degree `4` inside `K` (`m = |K|`, `e = |E(K)|`, `d_u = |N(u) ∩ K|`,
   `n_j = |{w ∉ K : |N(w) ∩ K| = j}|`) gives:
   `2 * (n₀ + ∑_{j = 3}^{m} C(j - 1, 2) * n_j) + ∑_{u ∈ K} (d_u - 4)² = 2 (m - 9)(m - 11) + 12 (2 m - e)`.
2. **Hoffman Coclique Bound (`conway99_hoffman_coclique_bound`):**
   Every independent set `I : Finset V` satisfies `|I| ≤ 22` (direct `M₊` PSD on `1_I`).
3. **`e(K₁₁) ≤ 22` & `e(K₁₁) = 22 ⟹` Equitable Hoffman `22`-Coclique
   (`conway99_k11_e22_hoffman_coclique`):**
   For any `11`-vertex subset `K`:
   - `|E(K)| ≤ 22`;
   - If `|E(K)| = 22`, then `K` is **`4`-regular** (unconditionally eliminating all non-`4`-regular
     `e = 22` `K₁₁`s), `n₀ = n_{≥ 3} = 0`, `P := {w ∉ K : |N(w) ∩ K| = 2}` has size `22`,
     `S := {w ∉ K : |N(w) ∩ K| = 1}` has size `66`, `P` is an **independent `22`-coclique**
     (`e(P, P) = 0`), and `{K, P, S}` is equitable with quotient matrix `[[4, 4, 6], [2, 0, 12], [1, 4, 9]]`;
   - Consequently, if every independent set of `G` has size `≤ 21` (`α(G) ≤ 21`), then `|E(K)| ≤ 21`.
4. **`e(K₁₀) ≤ 19` & `e(K₁₀) = 19` Rigidity (`conway99_k10_e19_outer_deg_le_two`):**
   For any `10`-vertex subset `K`, `|E(K)| ≤ 19`; if `|E(K)| = 19`, then every outer vertex
   `w ∉ K` satisfies `|N(w) ∩ K| ≤ 2` (since `|N(w) ∩ K| ≥ 3` would make `insert w K` an
   `11`-vertex subgraph with `≥ 22` edges and degree `3` at `w` when `|E| = 22`).
5. **Sharp Integer-Variance `e(K_m)` Bounds for `m ∈ {12..20}` (`conway99_subset_edge_bounds_12_to_20`):**
   Combining `conway99_outer_deg_shifted_quad_bound` at `t ∈ {1, 2}` with the integer variance
   lower bound `∑_{u ∈ K} (d_u - q)(d_u - q - 1) ≥ 0` (`q ∈ {4, 5}`) yields:
   `e(K₁₂) ≤ 24`, `e(K₁₃) ≤ 27`, `e(K₁₄) ≤ 30`, `e(K₁₅) ≤ 33`, `e(K₁₆) ≤ 37`,
   `e(K₁₇) ≤ 40` (strictly beating real Cauchy-Schwarz `41`), `e(K₁₈) ≤ 45`,
   `e(K₁₉) ≤ 47`, and `e(K₂₀) ≤ 51`.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section ShiftingBinomial

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Count `n_j = |{w ∉ K : |N(w) ∩ K| = j}|` of outer vertices with `j` neighbors in `K`. -/
def outerDegCount (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) (j : ℕ) : ℕ :=
  ((Finset.univ \ K).filter fun w => (G.neighborFinset w ∩ K).card = j).card

private lemma dirEdgeCount_self_eq_two_mul (K : Finset V) :
    dirEdgeCount G K K = 2 * inducedEdgeCard G K := by
  have h1 : dirEdgeCount G K K = ∑ u : (K : Set V), (G.induce (K : Set V)).degree u := by
    dsimp only [dirEdgeCount]
    rw [← Finset.sum_attach K (fun x => (G.neighborFinset x ∩ K).card)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_inter.mp hx).2⟩)
      (fun x hx => (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hx).1))
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun y hy => ⟨y.1, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
          ((SimpleGraph.mem_neighborFinset (G.induce (K : Set V)) _ _).mp hy), y.2⟩, rfl⟩)
  rw [h1, SimpleGraph.sum_degrees_eq_twice_card_edges]
  rfl

private lemma dirEdgeCount_comm (A B : Finset V) :
    dirEdgeCount G A B = dirEdgeCount G B A := by
  have h : ∀ X Y : Finset V,
      dirEdgeCount G X Y = ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then 1 else 0 := fun X Y => by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.sum_boole, Nat.cast_id]
    congr 1; ext y; simp [SimpleGraph.mem_neighborFinset, and_comm]
  rw [h A B, h B A, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by simp [G.adj_comm]

private lemma inducedEdgeCard_insert {K : Finset V} {w : V} (hw : w ∉ K) :
    inducedEdgeCard G (insert w K) = inducedEdgeCard G K + (G.neighborFinset w ∩ K).card := by
  have h2 : 2 * inducedEdgeCard G (insert w K) =
      2 * inducedEdgeCard G K + 2 * (G.neighborFinset w ∩ K).card := by
    rw [← dirEdgeCount_self_eq_two_mul (insert w K), ← dirEdgeCount_self_eq_two_mul K]
    dsimp only [dirEdgeCount]
    rw [Finset.sum_insert hw]
    have hw_self : (G.neighborFinset w ∩ insert w K).card = (G.neighborFinset w ∩ K).card := by
      congr 1; ext x
      simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hwx, hx | hxK⟩
        · exact (G.loopless.irrefl w (hx ▸ hwx)).elim
        · exact ⟨hwx, hxK⟩
      · rintro ⟨hwx, hxK⟩; exact ⟨hwx, Or.inr hxK⟩
    have hu : ∀ u ∈ K, (G.neighborFinset u ∩ insert w K).card =
        (G.neighborFinset u ∩ K).card + if G.Adj w u then 1 else 0 := fun u _ => by
      by_cases hadj : G.Adj w u
      · rw [ite_eq_left hadj]
        have heq : G.neighborFinset u ∩ insert w K = insert w (G.neighborFinset u ∩ K) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨hux, rfl | hxK⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hux, hxK⟩
          · rintro (rfl | ⟨hux, hxK⟩)
            · exact ⟨hadj.symm, Or.inl rfl⟩
            · exact ⟨hux, Or.inr hxK⟩
        rw [heq, Finset.card_insert_of_notMem (fun hm => hw (Finset.mem_inter.mp hm).2)]
      · rw [ite_eq_right hadj, add_zero]
        congr 1; ext x
        simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hux, rfl | hxK⟩
          · exact (hadj hux.symm).elim
          · exact ⟨hux, hxK⟩
        · rintro ⟨hux, hxK⟩; exact ⟨hux, Or.inr hxK⟩
    rw [hw_self, Finset.sum_congr rfl hu, Finset.sum_add_distrib]
    have hflt : ∑ u ∈ K, (if G.Adj w u then 1 else 0) = (G.neighborFinset w ∩ K).card := by
      simp only [Finset.sum_boole, Nat.cast_id]
      congr 1; ext u; simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [hflt]; omega
  omega

private lemma shifted_binom_nat (d : ℕ) :
    ((d : ℤ) - 1) * ((d : ℤ) - 2) =
      if d = 0 then 2 else if d ≤ 2 then 0 else 2 * ((Nat.choose (d - 1) 2 : ℕ) : ℤ) := by
  cases d with
  | zero => norm_num
  | succ k =>
    cases k with
    | zero => norm_num
    | succ r =>
      cases r with
      | zero => norm_num
      | succ s =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show ¬ s + 1 + 1 + 1 ≤ 2 by omega, Nat.add_sub_cancel, Nat.choose_two_right]
        have hmul : (s + 1 + 1) * (s + 1) / 2 * 2 = (s + 1 + 1) * (s + 1) := by
          apply Nat.div_mul_cancel
          rcases Nat.even_or_odd (s + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact ⟨(s + 1 + 1) * t, by rw [ht]; ring⟩
          · exact ⟨(t + 1) * (s + 1), by rw [ht]; ring⟩
        have hcast : (((s + 1 + 1) * (s + 1 + 1 - 1) / 2 : ℕ) : ℤ) * 2 =
            ((s + 1 + 1 : ℕ) : ℤ) * ((s + 1 : ℕ) : ℤ) := by
          exact_mod_cast (by simpa [Nat.add_sub_cancel] using hmul)
        push_cast at hcast ⊢
        linarith

/-- **Master Shifting-Binomial Identity (`conway99_shifting_binomial_identity`):**
For **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)` and **ANY** subset `K : Finset V`
(`m = K.card`, `e = inducedEdgeCard G K`, `d_u = |N(u) ∩ K|`, `n_j = outerDegCount G K j`):
`2 * (n₀ + ∑_{j = 3}^{m} C(j - 1, 2) * n_j) + ∑_{u ∈ K} (d_u - 4)² = 2 (m - 9)(m - 11) + 12 (2 m - e)`. -/
theorem conway99_shifting_binomial_identity (hG : IsConway99 G) (K : Finset V) :
    ((∑ w ∈ Finset.univ \ K,
        (((G.neighborFinset w ∩ K).card : ℤ) - 1) *
        (((G.neighborFinset w ∩ K).card : ℤ) - 2)) +
      ∑ u ∈ K, (((G.neighborFinset u ∩ K).card : ℤ) - 4) ^ 2 =
      2 * ((K.card : ℤ) - 9) * ((K.card : ℤ) - 11) +
        12 * (2 * (K.card : ℤ) - (inducedEdgeCard G K : ℤ))) ∧
    (2 * ((outerDegCount G K 0 : ℤ) +
        ∑ j ∈ Finset.Icc 3 K.card,
          ((Nat.choose (j - 1) 2 : ℕ) : ℤ) * (outerDegCount G K j : ℤ)) +
      ∑ u ∈ K, (((G.neighborFinset u ∩ K).card : ℤ) - 4) ^ 2 =
      2 * ((K.card : ℤ) - 9) * ((K.card : ℤ) - 11) +
        12 * (2 * (K.card : ℤ) - (inducedEdgeCard G K : ℤ))) := by
  have heq := (srg_outer_deg_shifted_quad_eq hG.toIsStronglyRegular K 1).2
  rw [hG.card_eq] at heq
  have hsum_d : ∑ u ∈ K, ((G.neighborFinset u ∩ K).card : ℤ) =
      2 * (inducedEdgeCard G K : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (dirEdgeCount_self_eq_two_mul (G := G) K)
    dsimp only [dirEdgeCount] at h
    push_cast at h
    exact h
  have hsq : ∑ u ∈ K, (((G.neighborFinset u ∩ K).card : ℤ) - 4) ^ 2 =
      (∑ u ∈ K, ((G.neighborFinset u ∩ K).card : ℤ) ^ 2) -
        16 * (inducedEdgeCard G K : ℤ) + 16 * (K.card : ℤ) := by
    have hpt : ∀ u ∈ K, (((G.neighborFinset u ∩ K).card : ℤ) - 4) ^ 2 =
        ((G.neighborFinset u ∩ K).card : ℤ) ^ 2 -
          8 * ((G.neighborFinset u ∩ K).card : ℤ) + 16 := fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsum_d]
    ring
  have h1 : (∑ w ∈ Finset.univ \ K,
        (((G.neighborFinset w ∩ K).card : ℤ) - 1) *
        (((G.neighborFinset w ∩ K).card : ℤ) - 2)) +
      ∑ u ∈ K, (((G.neighborFinset u ∩ K).card : ℤ) - 4) ^ 2 =
      2 * ((K.card : ℤ) - 9) * ((K.card : ℤ) - 11) +
        12 * (2 * (K.card : ℤ) - (inducedEdgeCard G K : ℤ)) := by
    have hsub : ∀ w : V, ((G.neighborFinset w ∩ K).card : ℤ) - 1 - 1 =
        ((G.neighborFinset w ∩ K).card : ℤ) - 2 := fun _ => by ring
    simp_rw [hsub] at heq
    simp only [Nat.cast_ofNat, Nat.cast_one] at heq
    rw [hsq]
    linarith
  refine ⟨h1, ?_⟩
  have hgroup : ∑ w ∈ Finset.univ \ K,
      (((G.neighborFinset w ∩ K).card : ℤ) - 1) *
      (((G.neighborFinset w ∩ K).card : ℤ) - 2) =
      2 * ((outerDegCount G K 0 : ℤ) +
        ∑ j ∈ Finset.Icc 3 K.card,
          ((Nat.choose (j - 1) 2 : ℕ) : ℤ) * (outerDegCount G K j : ℤ)) := by
    let g : ℕ → ℤ := fun d => ((d : ℤ) - 1) * ((d : ℤ) - 2)
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ \ K) (t := Finset.range (K.card + 1))
      (g := fun w => (G.neighborFinset w ∩ K).card)
      (f := fun w => g (G.neighborFinset w ∩ K).card)
      (fun w _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)))
    rw [← hfib]
    have hterm : ∀ j : ℕ,
        ∑ w ∈ (Finset.univ \ K).filter (fun w => (G.neighborFinset w ∩ K).card = j),
          g (G.neighborFinset w ∩ K).card = g j * (outerDegCount G K j : ℤ) := fun j => by
      rw [Finset.sum_congr rfl fun w hw => congrArg g (Finset.mem_filter.mp hw).2,
        Finset.sum_const, nsmul_eq_mul, mul_comm, outerDegCount]
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos K.card))]
    have hg0 : g 0 = 2 := by simp [g]
    rw [hg0]
    have hrem : ∑ j ∈ (Finset.range (K.card + 1)).erase 0, g j * (outerDegCount G K j : ℤ) =
        ∑ j ∈ Finset.Icc 3 K.card,
          2 * (((Nat.choose (j - 1) 2 : ℕ) : ℤ) * (outerDegCount G K j : ℤ)) := by
      have hsub : Finset.Icc 3 K.card ⊆ (Finset.range (K.card + 1)).erase 0 := by
        intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨h3, hm⟩
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have h3 := (Finset.mem_Icc.mp hj).1
        have hsb := shifted_binom_nat j
        simp only [show j ≠ 0 by omega, show ¬ j ≤ 2 by omega, ↓reduceIte] at hsb
        dsimp only [g]; rw [hsb]; ring
      · intro j hj hnot
        have hne0 := (Finset.mem_erase.mp hj).1
        have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
        have hle2 : j ≤ 2 := by
          by_contra hgt; exact hnot (Finset.mem_Icc.mpr ⟨by omega, hle⟩)
        have hsb := shifted_binom_nat j
        simp only [hne0, hle2, ↓reduceIte] at hsb
        dsimp only [g]; rw [hsb, zero_mul]
    rw [hrem, ← Finset.mul_sum]; ring
  rw [← hgroup]
  exact h1

/-- **Hoffman Coclique Bound (`conway99_hoffman_coclique_bound`):**
Every independent set `I : Finset V` in a Conway-99 graph satisfies `|I| ≤ 22`
(attained by `99 · (-(-4)) / (14 - (-4)) = 22`). -/
theorem conway99_hoffman_coclique_bound (hG : IsConway99 G) (I : Finset V)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) : I.card ≤ 22 := by
  let f : V → ℤ := fun v => if v ∈ I then 1 else 0
  have hpsd := (conway99_mplus_psd_and_kernel_lift_int hG f).1
  have hsum : ∑ v : V, f v = (I.card : ℤ) := by
    dsimp only [f]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; congr 1; ext v; simp
  have hsq : ∑ v : V, f v * f v = (I.card : ℤ) := by
    have hpt : ∀ v : V, f v * f v = f v := fun v => by dsimp only [f]; split_ifs <;> norm_num
    simp_rw [hpt]; exact hsum
  have hquad : ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u = 0 := by
    refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u hu => ?_
    dsimp only [f]
    by_cases hv : v ∈ I
    · by_cases hiu : u ∈ I
      · exact (hind v hv u hiu ((SimpleGraph.mem_neighborFinset G _ _).mp hu)).elim
      · simp [hiu]
    · simp [hv]
  rw [hsum, hsq, hquad] at hpsd
  have hle : (I.card : ℤ) ≤ 22 := by nlinarith
  exact_mod_cast hle

/-- **`e(K₁₁) ≤ 22` & `e(K₁₁) = 22 ⟹` Equitable Hoffman `22`-Coclique (`α = 22`):**
For ANY `11`-vertex subset `K` of ANY Conway-99 graph `G`:
1. `inducedEdgeCard G K ≤ 22`;
2. If `inducedEdgeCard G K = 22`, then letting
   `P := {w ∉ K : |N(w) ∩ K| = 2}` and `S := {w ∉ K : |N(w) ∩ K| = 1}`:
   - `K` is `4`-regular (`|N(u) ∩ K| = 4` ∀ `u ∈ K`);
   - Every `w ∉ K` lies in `P` or `S`, with `|P| = 22` and `|S| = 66`;
   - `P` is an independent `22`-coclique (`∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y`);
   - `{K, P, S}` is equitable with quotient matrix `[[4, 4, 6], [2, 0, 12], [1, 4, 9]]`;
3. Consequently, if `α(G) ≤ 21` (every independent set has size `≤ 21`), then
   `inducedEdgeCard G K ≤ 21`. -/
theorem conway99_k11_e22_hoffman_coclique (hG : IsConway99 G) (K : Finset V) (hK : K.card = 11) :
    inducedEdgeCard G K ≤ 22 ∧
    (inducedEdgeCard G K = 22 →
      let P : Finset V := (Finset.univ \ K).filter fun w => (G.neighborFinset w ∩ K).card = 2
      let S : Finset V := (Finset.univ \ K).filter fun w => (G.neighborFinset w ∩ K).card = 1
      P.card = 22 ∧ S.card = 66 ∧
      (∀ w ∈ Finset.univ \ K, w ∈ P ∨ w ∈ S) ∧
      (∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) ∧
      (∀ u ∈ K, (G.neighborFinset u ∩ K).card = 4 ∧
                (G.neighborFinset u ∩ P).card = 4 ∧
                (G.neighborFinset u ∩ S).card = 6) ∧
      (∀ p ∈ P, (G.neighborFinset p ∩ K).card = 2 ∧
                (G.neighborFinset p ∩ P).card = 0 ∧
                (G.neighborFinset p ∩ S).card = 12) ∧
      (∀ s ∈ S, (G.neighborFinset s ∩ K).card = 1 ∧
                (G.neighborFinset s ∩ P).card = 4 ∧
                (G.neighborFinset s ∩ S).card = 9)) ∧
    ((∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 21) →
      inducedEdgeCard G K ≤ 21) := by
  have hid := (conway99_shifting_binomial_identity hG K).1
  rw [hK] at hid
  simp only [Nat.cast_ofNat] at hid
  have houter_nn : ∀ w ∈ Finset.univ \ K,
      (0 : ℤ) ≤ (((G.neighborFinset w ∩ K).card : ℤ) - 1) *
        (((G.neighborFinset w ∩ K).card : ℤ) - 2) := fun w _ => by
    set d : ℤ := ((G.neighborFinset w ∩ K).card : ℤ)
    have : d ≤ 1 ∨ 2 ≤ d := by omega
    rcases this with h | h <;> nlinarith
  have hinner_nn : ∀ u ∈ K, (0 : ℤ) ≤ (((G.neighborFinset u ∩ K).card : ℤ) - 4) ^ 2 :=
    fun _ _ => sq_nonneg _
  have hsum_out_nn : 0 ≤ ∑ w ∈ Finset.univ \ K,
      (((G.neighborFinset w ∩ K).card : ℤ) - 1) * (((G.neighborFinset w ∩ K).card : ℤ) - 2) :=
    Finset.sum_nonneg houter_nn
  have hsum_in_nn : 0 ≤ ∑ u ∈ K, (((G.neighborFinset u ∩ K).card : ℤ) - 4) ^ 2 :=
    Finset.sum_nonneg hinner_nn
  have hle22 : inducedEdgeCard G K ≤ 22 := by
    have hz : (inducedEdgeCard G K : ℤ) ≤ 22 := by linarith
    exact_mod_cast hz
  have he22 : inducedEdgeCard G K = 22 →
      let P : Finset V := (Finset.univ \ K).filter fun w => (G.neighborFinset w ∩ K).card = 2
      let S : Finset V := (Finset.univ \ K).filter fun w => (G.neighborFinset w ∩ K).card = 1
      P.card = 22 ∧ S.card = 66 ∧
      (∀ w ∈ Finset.univ \ K, w ∈ P ∨ w ∈ S) ∧
      (∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) ∧
      (∀ u ∈ K, (G.neighborFinset u ∩ K).card = 4 ∧
                (G.neighborFinset u ∩ P).card = 4 ∧
                (G.neighborFinset u ∩ S).card = 6) ∧
      (∀ p ∈ P, (G.neighborFinset p ∩ K).card = 2 ∧
                (G.neighborFinset p ∩ P).card = 0 ∧
                (G.neighborFinset p ∩ S).card = 12) ∧
      (∀ s ∈ S, (G.neighborFinset s ∩ K).card = 1 ∧
                (G.neighborFinset s ∩ P).card = 4 ∧
                (G.neighborFinset s ∩ S).card = 9) := by
    intro he P S
    rw [he] at hid
    simp only [Nat.cast_ofNat] at hid
    have hso0 : ∑ w ∈ Finset.univ \ K,
        (((G.neighborFinset w ∩ K).card : ℤ) - 1) * (((G.neighborFinset w ∩ K).card : ℤ) - 2) = 0 := by
      linarith
    have hsi0 : ∑ u ∈ K, (((G.neighborFinset u ∩ K).card : ℤ) - 4) ^ 2 = 0 := by linarith
    have hdegK : ∀ u ∈ K, (G.neighborFinset u ∩ K).card = 4 := by
      intro u hu
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hinner_nn).mp hsi0 u hu
      have hz : ((G.neighborFinset u ∩ K).card : ℤ) = 4 := by nlinarith
      exact_mod_cast hz
    have hcov : ∀ w ∈ Finset.univ \ K, w ∈ P ∨ w ∈ S := by
      intro w hw
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg houter_nn).mp hso0 w hw
      rcases mul_eq_zero.mp h0 with h1 | h2
      · right; exact Finset.mem_filter.mpr ⟨hw, by omega⟩
      · left; exact Finset.mem_filter.mpr ⟨hw, by omega⟩
    have hdisjPS : Disjoint P S := Finset.disjoint_left.mpr fun w hp hs => by
      have h1 := (Finset.mem_filter.mp hp).2
      have h2 := (Finset.mem_filter.mp hs).2
      omega
    have hdisjKP : Disjoint K P := Finset.disjoint_left.mpr fun w hk hp =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2 hk
    have hdisjKS : Disjoint K S := Finset.disjoint_left.mpr fun w hk hs =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs).1).2 hk
    have hunion_out : Finset.univ \ K = P ∪ S := by
      ext w
      simp only [Finset.mem_union]
      exact ⟨hcov w, fun h => h.elim (fun hp => (Finset.mem_filter.mp hp).1)
        (fun hs => (Finset.mem_filter.mp hs).1)⟩
    have hPS_sum : P.card + S.card = 88 := by
      rw [← Finset.card_union_of_disjoint hdisjPS, ← hunion_out,
        Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, hG.card_eq, hK]
    have hPS_edges : 2 * P.card + S.card = 110 := by
      have hdir : dirEdgeCount G (Finset.univ \ K) K = 110 := by
        rw [dirEdgeCount_comm]
        have htot : dirEdgeCount G K (Finset.univ \ K) + dirEdgeCount G K K = 154 := by
          dsimp only [dirEdgeCount]
          rw [← Finset.sum_add_distrib]
          have hpt : ∀ u ∈ K, (G.neighborFinset u ∩ (Finset.univ \ K)).card +
              (G.neighborFinset u ∩ K).card = 14 := fun u _ => by
            rw [← Finset.card_union_of_disjoint
              (Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right).symm,
              ← Finset.inter_union_distrib_left,
              Finset.sdiff_union_of_subset (Finset.subset_univ K), Finset.inter_univ, hG.srg.deg u]
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hK]
        rw [dirEdgeCount_self_eq_two_mul K, he] at htot; omega
      dsimp only [dirEdgeCount] at hdir
      rw [hunion_out, Finset.sum_union hdisjPS,
        Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2,
        Finset.sum_congr rfl fun s hs => (Finset.mem_filter.mp hs).2,
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one] at hdir
      change P.card * 2 + S.card = 110 at hdir
      omega
    have hP22 : P.card = 22 := by omega
    have hS66 : S.card = 66 := by omega
    -- Degree split `|N(x) ∩ K| + |N(x) ∩ P| + |N(x) ∩ S| = 14` for any `x : V`
    have hsplit : ∀ x : V,
        (G.neighborFinset x ∩ K).card + (G.neighborFinset x ∩ P).card +
          (G.neighborFinset x ∩ S).card = 14 := fun x => by
      have huniv : K ∪ (P ∪ S) = Finset.univ := by
        rw [← hunion_out, Finset.union_sdiff_of_subset (Finset.subset_univ K)]
      have htot := hG.srg.deg x
      rw [← Finset.inter_univ (G.neighborFinset x), ← huniv,
        Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
        Finset.card_union_of_disjoint
          (Finset.disjoint_union_right.mpr
            ⟨hdisjKP.mono Finset.inter_subset_right Finset.inter_subset_right,
             hdisjKS.mono Finset.inter_subset_right Finset.inter_subset_right⟩),
        Finset.card_union_of_disjoint
          (hdisjPS.mono Finset.inter_subset_right Finset.inter_subset_right)] at htot
      omega
    -- 2-path sum `∑_{v ∈ K} |N(x) ∩ N(v)| = 4 |N(x) ∩ K| + 2 |N(x) ∩ P| + |N(x) ∩ S|`
    have h2path : ∀ x : V,
        ∑ v ∈ K, (G.neighborFinset x ∩ G.neighborFinset v).card =
          4 * (G.neighborFinset x ∩ K).card + 2 * (G.neighborFinset x ∩ P).card +
            (G.neighborFinset x ∩ S).card := by
      intro x
      have hl : ∑ v ∈ K, (G.neighborFinset x ∩ G.neighborFinset v).card =
          ∑ z ∈ G.neighborFinset x, (G.neighborFinset z ∩ K).card := by
        have h1 : ∀ v ∈ K, (G.neighborFinset x ∩ G.neighborFinset v).card =
            ∑ z ∈ G.neighborFinset x, if G.Adj z v then 1 else 0 := fun v _ => by
          simp only [Finset.sum_boole, Nat.cast_id]
          congr 1; ext z; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
        have h2 : ∀ z ∈ G.neighborFinset x, (G.neighborFinset z ∩ K).card =
            ∑ v ∈ K, if G.Adj z v then 1 else 0 := fun z _ => by
          simp only [Finset.sum_boole, Nat.cast_id]
          congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, and_comm]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
      rw [hl]
      have huniv : G.neighborFinset x =
          (G.neighborFinset x ∩ K) ∪ ((G.neighborFinset x ∩ P) ∪ (G.neighborFinset x ∩ S)) := by
        rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left,
          ← hunion_out, Finset.union_sdiff_of_subset (Finset.subset_univ K), Finset.inter_univ]
      conv_lhs => rw [huniv]
      rw [Finset.sum_union
          (Finset.disjoint_union_right.mpr
            ⟨hdisjKP.mono Finset.inter_subset_right Finset.inter_subset_right,
             hdisjKS.mono Finset.inter_subset_right Finset.inter_subset_right⟩),
        Finset.sum_union
          (hdisjPS.mono Finset.inter_subset_right Finset.inter_subset_right),
        Finset.sum_congr rfl fun z hz => hdegK z (Finset.mem_inter.mp hz).2,
        Finset.sum_congr rfl fun z hz => (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2,
        Finset.sum_congr rfl fun z hz => (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2,
        Finset.sum_const, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, mul_one]
      dsimp only [P, S]
      omega
    have hK_row : ∀ u ∈ K, (G.neighborFinset u ∩ K).card = 4 ∧
        (G.neighborFinset u ∩ P).card = 4 ∧ (G.neighborFinset u ∩ S).card = 6 := by
      intro u hu
      have h2p := h2path u
      rw [← Finset.add_sum_erase _ _ hu, Finset.inter_self, hG.srg.deg u] at h2p
      have her : ∑ v ∈ K.erase u, (G.neighborFinset u ∩ G.neighborFinset v).card = 16 := by
        have hpt : ∀ v ∈ K.erase u, (G.neighborFinset u ∩ G.neighborFinset v).card +
            (if G.Adj u v then 1 else 0) = 2 := fun v hv => by
          have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
          by_cases ha : G.Adj u v
          · rw [ite_eq_left ha, hG.srg.adj_common ha]
          · rw [ite_eq_right ha, hG.srg.nonadj_common hne ha]
        have hs := Finset.sum_congr rfl hpt
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu,
          hK] at hs
        have hflt : ∑ v ∈ K.erase u, (if G.Adj u v then 1 else 0) = 4 := by
          simp only [Finset.sum_boole, Nat.cast_id]
          rw [← hdegK u hu]; congr 1; ext v
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter,
            SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨⟨_, hvK⟩, huv⟩ => ⟨huv, hvK⟩,
            fun ⟨huv, hvK⟩ => ⟨⟨(G.ne_of_adj huv).symm, hvK⟩, huv⟩⟩
        rw [hflt] at hs; omega
      have hsp := hsplit u
      have hdk := hdegK u hu
      omega
    have hS_row : ∀ s ∈ S, (G.neighborFinset s ∩ K).card = 1 ∧
        (G.neighborFinset s ∩ P).card = 4 ∧ (G.neighborFinset s ∩ S).card = 9 := by
      intro s hs
      have hnotK : s ∉ K := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs).1).2
      have hdk : (G.neighborFinset s ∩ K).card = 1 := (Finset.mem_filter.mp hs).2
      have h2p := h2path s
      have hcn : ∑ v ∈ K, (G.neighborFinset s ∩ G.neighborFinset v).card = 21 := by
        have hpt : ∀ v ∈ K, (G.neighborFinset s ∩ G.neighborFinset v).card +
            (if G.Adj s v then 1 else 0) = 2 := fun v hv => by
          have hne : s ≠ v := fun h => hnotK (h ▸ hv)
          by_cases ha : G.Adj s v
          · rw [ite_eq_left ha, hG.srg.adj_common ha]
          · rw [ite_eq_right ha, hG.srg.nonadj_common hne ha]
        have hsum := Finset.sum_congr rfl hpt
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hK] at hsum
        have hflt : ∑ v ∈ K, (if G.Adj s v then 1 else 0) = 1 := by
          simp only [Finset.sum_boole, Nat.cast_id]
          rw [← hdk]; congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, and_comm]
        rw [hflt] at hsum; omega
      have hsp := hsplit s
      omega
    have hPS_264 : dirEdgeCount G P S = 264 := by
      rw [dirEdgeCount_comm]
      dsimp only [dirEdgeCount]
      rw [Finset.sum_congr rfl fun s hs => (hS_row s hs).2.1,
        Finset.sum_const, smul_eq_mul, hS66]
    have hPP0 : dirEdgeCount G P P = 0 := by
      have htot : dirEdgeCount G P P + dirEdgeCount G P S = 264 := by
        dsimp only [dirEdgeCount]
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ p ∈ P, (G.neighborFinset p ∩ P).card + (G.neighborFinset p ∩ S).card = 12 :=
          fun p hp => by
            have hdk := (Finset.mem_filter.mp hp).2
            have hsp := hsplit p
            omega
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hP22]
      omega
    have hP_ind : ∀ p ∈ P, (G.neighborFinset p ∩ P).card = 0 :=
      fun p hp => (Finset.sum_eq_zero_iff.mp hPP0) p hp
    refine ⟨hP22, hS66, hcov, fun x hx y hy hadj => ?_, hK_row, fun p hp => ?_, hS_row⟩
    · have hm : y ∈ G.neighborFinset x ∩ P :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hy⟩
      exact (Finset.card_eq_zero.mp (hP_ind x hx) ▸ Finset.notMem_empty y) hm
    · have hdk := (Finset.mem_filter.mp hp).2
      have hdp := hP_ind p hp
      have hsp := hsplit p
      omega
  refine ⟨hle22, he22, fun halpha => ?_⟩
  by_contra hgt
  have h22 : inducedEdgeCard G K = 22 := by omega
  obtain ⟨hP22, _, _, hind, _, _, _⟩ := he22 h22
  have h21 := halpha _ hind
  omega

/-- **`e(K₁₀) ≤ 19` & `e(K₁₀) = 19` Outer-Degree `≤ 2` Rigidity:**
In ANY Conway-99 graph `G`, every `10`-vertex subset `K` satisfies `inducedEdgeCard G K ≤ 19`,
and if `inducedEdgeCard G K = 19`, then every outer vertex `w ∉ K` satisfies
`(G.neighborFinset w ∩ K).card ≤ 2`. -/
theorem conway99_k10_e19_outer_deg_le_two (hG : IsConway99 G) (K : Finset V) (hK : K.card = 10) :
    inducedEdgeCard G K ≤ 19 ∧
    (inducedEdgeCard G K = 19 → ∀ w : V, w ∉ K → (G.neighborFinset w ∩ K).card ≤ 2) := by
  have hle19 : inducedEdgeCard G K ≤ 19 := by
    have hid := (conway99_shifting_binomial_identity hG K).1
    rw [hK] at hid
    simp only [Nat.cast_ofNat] at hid
    have h1 : 0 ≤ ∑ w ∈ Finset.univ \ K,
        (((G.neighborFinset w ∩ K).card : ℤ) - 1) * (((G.neighborFinset w ∩ K).card : ℤ) - 2) :=
      Finset.sum_nonneg fun w _ => by
        set d : ℤ := ((G.neighborFinset w ∩ K).card : ℤ)
        have : d ≤ 1 ∨ 2 ≤ d := by omega
        rcases this with h | h <;> nlinarith
    have h2 : 0 ≤ ∑ u ∈ K, (((G.neighborFinset u ∩ K).card : ℤ) - 4) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hz : (inducedEdgeCard G K : ℤ) ≤ 19 := by linarith
    exact_mod_cast hz
  refine ⟨hle19, fun h19 w hw => ?_⟩
  by_contra hgt
  let K' : Finset V := insert w K
  have hK' : K'.card = 11 := by rw [Finset.card_insert_of_notMem hw, hK]
  have he' : inducedEdgeCard G K' = 19 + (G.neighborFinset w ∩ K).card := by
    rw [inducedEdgeCard_insert hw, h19]
  obtain ⟨hle22, he22, _⟩ := conway99_k11_e22_hoffman_coclique hG K' hK'
  have hdw3 : (G.neighborFinset w ∩ K).card = 3 := by omega
  have he'22 : inducedEdgeCard G K' = 22 := by omega
  have hdw4 := ((he22 he'22).2.2.2.2.1 w (Finset.mem_insert_self w K)).1
  have heq_set : G.neighborFinset w ∩ K' = G.neighborFinset w ∩ K := by
    ext x
    simp only [K', Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨hwx, hx⟩ => hx.elim (fun h => (G.loopless.irrefl w (h ▸ hwx)).elim) (fun h => ⟨hwx, h⟩),
      fun ⟨hwx, h⟩ => ⟨hwx, Or.inr h⟩⟩
  rw [heq_set, hdw3] at hdw4
  omega

/-- Combined integer-variance inequality from `conway99_outer_deg_shifted_quad_bound` (`t`) and
`∑_{u ∈ K} (d_u - q)(d_u - q - 1) ≥ 0` (`q`). -/
private lemma int_variance_edge_ineq (hG : IsConway99 G) (K : Finset V) (t q : ℤ) :
    (2 * q + 1) * (2 * (inducedEdgeCard G K : ℤ)) - q * (q + 1) * (K.card : ℤ) ≤
      2 * (K.card : ℤ) * ((K.card : ℤ) - 1) -
      2 * t * (14 * (K.card : ℤ) - 2 * (inducedEdgeCard G K : ℤ)) +
      t * (t + 1) * (99 - (K.card : ℤ)) := by
  have hub := (conway99_outer_deg_shifted_quad_bound hG K t).1
  have hnn : 0 ≤ ∑ u ∈ K,
      (((G.neighborFinset u ∩ K).card : ℤ) - q) *
      (((G.neighborFinset u ∩ K).card : ℤ) - q - 1) :=
    Finset.sum_nonneg fun u _ => by
      set d : ℤ := ((G.neighborFinset u ∩ K).card : ℤ)
      have : d ≤ q ∨ q + 1 ≤ d := by omega
      rcases this with h | h <;> nlinarith
  have hsum_d : ∑ u ∈ K, ((G.neighborFinset u ∩ K).card : ℤ) =
      2 * (inducedEdgeCard G K : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (dirEdgeCount_self_eq_two_mul (G := G) K)
    dsimp only [dirEdgeCount] at h; push_cast at h; exact h
  have hexp : ∑ u ∈ K,
      (((G.neighborFinset u ∩ K).card : ℤ) - q) *
      (((G.neighborFinset u ∩ K).card : ℤ) - q - 1) =
      (∑ u ∈ K, ((G.neighborFinset u ∩ K).card : ℤ) ^ 2) -
        (2 * q + 1) * (2 * (inducedEdgeCard G K : ℤ)) + q * (q + 1) * (K.card : ℤ) := by
    have hpt : ∀ u ∈ K,
        (((G.neighborFinset u ∩ K).card : ℤ) - q) *
        (((G.neighborFinset u ∩ K).card : ℤ) - q - 1) =
        ((G.neighborFinset u ∩ K).card : ℤ) ^ 2 -
          (2 * q + 1) * ((G.neighborFinset u ∩ K).card : ℤ) + q * (q + 1) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsum_d]
    ring
  linarith

/-- **Sharp Integer-Variance `e(K_m)` Bounds for `m ∈ {12..20}`:**
Combining `conway99_outer_deg_shifted_quad_bound` at `t ∈ {1, 2}` with integer degree-variance
`∑_{u ∈ K} (d_u - q)(d_u - q - 1) ≥ 0` (`q ∈ {4, 5}`) yields:
`12 ⇒ ≤ 24`, `13 ⇒ ≤ 27`, `14 ⇒ ≤ 30`, `15 ⇒ ≤ 33`, `16 ⇒ ≤ 37`,
`17 ⇒ ≤ 40` (strictly beating real Cauchy-Schwarz `41`), `18 ⇒ ≤ 45`,
`19 ⇒ ≤ 47`, and `20 ⇒ ≤ 51`. -/
theorem conway99_subset_edge_bounds_12_to_20 (hG : IsConway99 G) (K : Finset V) :
    (K.card = 12 → inducedEdgeCard G K ≤ 24) ∧
    (K.card = 13 → inducedEdgeCard G K ≤ 27) ∧
    (K.card = 14 → inducedEdgeCard G K ≤ 30) ∧
    (K.card = 15 → inducedEdgeCard G K ≤ 33) ∧
    (K.card = 16 → inducedEdgeCard G K ≤ 37) ∧
    (K.card = 17 → inducedEdgeCard G K ≤ 40) ∧
    (K.card = 18 → inducedEdgeCard G K ≤ 45) ∧
    (K.card = 19 → inducedEdgeCard G K ≤ 47) ∧
    (K.card = 20 → inducedEdgeCard G K ≤ 51) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have hi := int_variance_edge_ineq hG K 1 4; rw [h] at hi; omega
  · intro h; have hi := int_variance_edge_ineq hG K 1 4; rw [h] at hi; omega
  · intro h; have hi := int_variance_edge_ineq hG K 1 4; rw [h] at hi; omega
  · intro h; have hi := int_variance_edge_ineq hG K 1 4; rw [h] at hi; omega
  · intro h; have hi := int_variance_edge_ineq hG K 1 4; rw [h] at hi; omega
  · intro h; have hi := int_variance_edge_ineq hG K 1 4; rw [h] at hi; omega
  · intro h; have hi := int_variance_edge_ineq hG K 1 5; rw [h] at hi; omega
  · intro h; have hi := int_variance_edge_ineq hG K 2 5; rw [h] at hi; omega
  · intro h; have hi := int_variance_edge_ineq hG K 2 5; rw [h] at hi; omega

end ShiftingBinomial

end Graphs.Conway99
