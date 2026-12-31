import Graphs.Conway99.Case2Coclique
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Conway-99 `p = 3` Case 2: `G_Q = 4, Q = 0` (`3`-Block `C_4`) 3-Way Inclusion-Exclusion

This module formalizes the exact 3-way inclusion-exclusion, `W`-partition, `{8, 9}`
impossibility, `t_2(8) = o*` pinning, `CardTIDeg` (`kind = 17`), and canonical `parts5`
enumerations (`392` and `712`) for Conway-99 `p = 3` Case 2 (`Fix(g) ≅ K_3`, `a_1(g) = 6`)
under a normalized `G_Q = 4, Q = 0` `3`-block `C_4` collision:
`Q[0, 5] = 1`, `Q[0, 8] = Q[4, 8] = 1`, `t_2(0) = t_2(4) = 14`.

All results are derived strictly from `Case2Frame` (`IsConway99 G` + order-`3` automorphism
with `Fix(g) ≅ K_3`) with zero extra axioms, zero `sorry`, and zero `native_decide`:

1. **Internal Degree Lemma `CardTIDeg` (`kind = 17`)** (`Case2Frame.cardTIDeg`,
   `Case2Frame.cardTIDeg_eq_six_or_eight`):
   `∑_{l ∈ (12..32) \ {x}} Q[x, l] = 8 - Q[x, x]` (`6` on `T = {12, 13}`, `8` on `I = {14..31}`).
2. **Exact Degree & `QSq` Counts on `W = T ∪ (I \ {14})`** (`case2_g4c4_w_counts`):
   automatically derives `Q[0, 4] = 0`, `Q[1, 4] = 0` (`biC_4 = 0`), `|A| = |B| = |C| = 8`,
   `A ∩ B = ∅`, `|A ∩ C| = |B ∩ C| = 4 - Q[14, 8]`, `|A'| = |B'| = 4 + Q[14, 8]`,
   `|C'| = 2 Q[14, 8]`, and `|O| = 3 - 2 Q[14, 8]`.
3. **Case `Q[14, 8] = 0` (`has_wpart = 1`)** (`case2_g4c4_q14_8_eq_zero_partition`,
   `card_case2G4Parts5Domain0`, `case2_g4c4_parts5_mem_domain0`):
   `C' = ∅`, exact 5-part partition `(4, 4, 4, 4, 0, 3)`, and exact `392`-case canonical
   `parts5` domain.
4. **Case `Q[14, 8] = 1` (`has_wpart = 2` & `{8, 9}` Impossibility)**
   (`case2_g4c4_q14_8_eq_one_partition`, `case2_g4c4_q8_master_identity`,
   `case2_g4c4_u2_89_impossible`, `case2_g4c4_q14_8_eq_one_pinning`,
   `card_case2G4Parts5Domain1`, `case2_g4c4_parts5_mem_domain1`):
   exact `6`-part partition `(3, 3, 5, 5, 2, 1)` with unique `O = {o*}`, exact master identity
   `∑_{l ∈ AC ∪ BC} Q[8, l] - Q[8, o*] = -2 - Q[14, 9]`, 3-line impossibility of
   `N_{U_2}(14) = {8, 9}` (`Q[14, 9] = 1`), forced `t_2(8) = o* ∈ I \ {14}` (`T ∩ O = ∅`),
   `Q[9..11, o*] = 0`, `Q[8, AC ∪ BC] = 0`, and exact `712`-case canonical `parts5` domain.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section Case2G4C4

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {g : G ≃g G} (F : Case2Frame G g)

/-! ### Private Finset-Splitting Helpers -/

private lemma g4_uBlock0_eq : uBlock 0 = {0, 1, 2, 3} := by
  ext i
  simp only [uBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  change i.val / 4 = 0 ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3
  omega

private lemma g4_uBlock1_eq : uBlock 1 = {4, 5, 6, 7} := by
  ext i
  simp only [uBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  change i.val / 4 = 1 ↔ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7
  omega

private lemma g4_uBlock2_eq : uBlock 2 = {8, 9, 10, 11} := by
  ext i
  simp only [uBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  change i.val / 4 = 2 ↔ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11
  omega

private lemma g4_sum_uBlock0 (f : Fin 32 → ℕ) :
    ∑ l ∈ uBlock 0, f l = f 0 + f 1 + f 2 + f 3 := by
  rw [g4_uBlock0_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]; omega

private lemma g4_sum_uBlock1 (f : Fin 32 → ℕ) :
    ∑ l ∈ uBlock 1, f l = f 4 + f 5 + f 6 + f 7 := by
  rw [g4_uBlock1_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]; omega

private lemma g4_sum_uBlock2 (f : Fin 32 → ℕ) :
    ∑ l ∈ uBlock 2, f l = f 8 + f 9 + f 10 + f 11 := by
  rw [g4_uBlock2_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]; omega

/-- The `20`-orbit `T ∪ I` block `{12, 13, ..., 31}` (`12..32` in half-open notation). -/
def tiBlock : Finset (Fin 32) :=
  Finset.univ.filter fun l : Fin 32 => 12 ≤ l.val

private lemma g4_univ_split_ti :
    (Finset.univ : Finset (Fin 32)) = uBlock 0 ∪ uBlock 1 ∪ uBlock 2 ∪ tiBlock := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_union, uBlock, tiBlock, Finset.mem_filter,
    true_and, true_iff]
  change ((i.val / 4 = 0 ∨ i.val / 4 = 1) ∨ i.val / 4 = 2) ∨ 12 ≤ i.val
  omega

private lemma g4_sum_fin32_split_ti (f : Fin 32 → ℕ) :
    ∑ l : Fin 32, f l =
      (∑ l ∈ uBlock 0, f l) + (∑ l ∈ uBlock 1, f l) + (∑ l ∈ uBlock 2, f l) +
        ∑ l ∈ tiBlock, f l := by
  have h01 : Disjoint (uBlock 0) (uBlock 1) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [uBlock, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have h012 : Disjoint (uBlock 0 ∪ uBlock 1) (uBlock 2) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [uBlock, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hall_ti : Disjoint (uBlock 0 ∪ uBlock 1 ∪ uBlock 2) tiBlock := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [uBlock, tiBlock, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    omega
  conv_lhs => rw [g4_univ_split_ti]
  rw [Finset.sum_union hall_ti, Finset.sum_union h012, Finset.sum_union h01]

private lemma g4_tiBlock_split : tiBlock = {14} ∪ wSet := by
  ext i
  simp only [tiBlock, wSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_singleton, Fin.ext_iff]
  change 12 ≤ i.val ↔ i.val = 14 ∨ (i.val = 12 ∨ i.val = 13 ∨ 15 ≤ i.val)
  omega

private lemma g4_sum_fin32_split (f : Fin 32 → ℕ) :
    ∑ l : Fin 32, f l =
      (∑ l ∈ uBlock 0, f l) + (∑ l ∈ uBlock 1, f l) + (∑ l ∈ uBlock 2, f l) +
        f 14 + ∑ l ∈ wSet, f l := by
  have hd : Disjoint ({14} : Finset (Fin 32)) wSet := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_singleton, Fin.ext_iff, wSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    omega
  rw [g4_sum_fin32_split_ti, g4_tiBlock_split, Finset.sum_union hd, Finset.sum_singleton]
  omega

private lemma g4_card_wSet : wSet.card = 19 := by
  have h := g4_sum_fin32_split (fun _ : Fin 32 => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
  have hc0 : (uBlock 0).card = 4 := by
    rw [g4_uBlock0_eq, Finset.card_insert_of_notMem (by decide),
      Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have hc1 : (uBlock 1).card = 4 := by
    rw [g4_uBlock1_eq, Finset.card_insert_of_notMem (by decide),
      Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have hc2 : (uBlock 2).card = 4 := by
    rw [g4_uBlock2_eq, Finset.card_insert_of_notMem (by decide),
      Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  rw [hc0, hc1, hc2] at h
  omega

/-! ### Section 1: Internal Degree Lemma `CardTIDeg` (`kind = 17`) -/

/-- **Internal Degree Lemma (`CardTIDeg`, `kind = 17`):**
For every Case-2 orbit `x ∈ T ∪ I` (`12 ≤ x.val`), subtracting `CardFix(0, x) + CardFix(1, x) +
CardFix(2, x) = 6` from `CardRowDeg(x) = 14` yields
`∑_{l ∈ (12..32) \ {x}} Q[x, l] = 8 - Q[x, x]`. -/
theorem Case2Frame.cardTIDeg {x : Fin 32} (hx : 12 ≤ x.val) :
    ∑ l ∈ tiBlock.erase x, F.Q x l = 8 - F.Q x x := by
  have hdeg := F.cardRowDeg x
  have hnlt : ¬ x.val < 12 := by omega
  rw [g4_sum_fin32_split_ti, F.cardFix 0 x, F.cardFix 1 x, F.cardFix 2 x] at hdeg
  simp only [fixDeg, hnlt, ↓reduceIte] at hdeg
  have hx_mem : x ∈ tiBlock := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  rw [← Finset.add_sum_erase _ _ hx_mem] at hdeg
  have hqle : F.Q x x ≤ 2 := F.Q_le_two x x
  omega

/-- Explicit `6` / `8` form of `CardTIDeg`: `6` for triangle orbits `x ∈ {12, 13}` and `8` for
independent orbits `x ∈ {14..31}`. -/
theorem Case2Frame.cardTIDeg_eq_six_or_eight {x : Fin 32} (hx : 12 ≤ x.val) :
    ∑ l ∈ tiBlock.erase x, F.Q x l = if x.val = 12 ∨ x.val = 13 then 6 else 8 := by
  rw [F.cardTIDeg hx, F.Q_diag x]
  split_ifs <;> rfl

/-! ### Section 2: `G_Q = 4, Q = 0` (`3`-Block `C_4`) Exact `W`-Partition Counts -/

/-- The outer part `O = W \ (A ∪ B ∪ C)` of `W = T ∪ (I \ {14})` missed by `0`, `4`, and `14`. -/
def Case2Frame.partO : Finset (Fin 32) :=
  wSet \ (F.setA ∪ F.setB ∪ F.setC)

/-- **Exact Degree & `QSq` Counts for `G_Q = 4, Q = 0` (`3`-Block `C_4`):**
Strictly from `Case2Frame` + `Q[0, 5] = 1`, `Q[0, 8] = Q[4, 8] = 1`, `Q[0, 14] = Q[4, 14] = 2`:
- `Q[0, 4] = 0` and `Q[1, 4] = 0` (automatically excluding `biC_4`),
- `Q[14, 8] ≤ 1`,
- `|A| = |B| = |C| = 8`, `A ∩ B = ∅`,
- `|AC| = |BC| = 4 - Q[14, 8]`, `|A'| = |B'| = 4 + Q[14, 8]`,
- `|C'| = 2 Q[14, 8]` and `|O| = 3 - 2 Q[14, 8]`. -/
theorem case2_g4c4_w_counts (h05 : F.Q 0 5 = 1) (h08 : F.Q 0 8 = 1) (h48 : F.Q 4 8 = 1)
    (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2) :
    F.Q 0 4 = 0 ∧ F.Q 1 4 = 0 ∧ F.Q 14 8 ≤ 1 ∧
    F.setA.card = 8 ∧ F.setB.card = 8 ∧ F.setC.card = 8 ∧
    F.setA ∩ F.setB = ∅ ∧
    F.partAC.card = 4 - F.Q 14 8 ∧ F.partBC.card = 4 - F.Q 14 8 ∧
    F.partA'.card = 4 + F.Q 14 8 ∧ F.partB'.card = 4 + F.Q 14 8 ∧
    F.partC'.card = 2 * F.Q 14 8 ∧ F.partO.card = 3 - 2 * F.Q 14 8 := by
  have hu0_1 := F.Q_uBlock_unique (by decide) (show (5 : Fin 32) ∈ uBlock 1 by decide) (by omega : 1 ≤ F.Q 0 5)
  have hu0_2 := F.Q_uBlock_unique (by decide) (show (8 : Fin 32) ∈ uBlock 2 by decide) (by omega : 1 ≤ F.Q 0 8)
  have hu4_2 := F.Q_uBlock_unique (by decide) (show (8 : Fin 32) ∈ uBlock 2 by decide) (by omega : 1 ≤ F.Q 4 8)
  have h04 : F.Q 0 4 = 0 := hu0_1.2 4 (by decide) (by decide)
  have h14_8_le : F.Q 14 8 ≤ 1 :=
    F.Q_le_one_of_i_ne_pair (a := 0) (b := 4) (by decide) (by decide)
      (by rw [F.Q_symm]; exact h014) (by rw [F.Q_symm]; exact h414) (by decide) (by decide)
  obtain ⟨hA, hB, hC⟩ := F.card_setA_B_C h014 h414
  have hint0 := F.Q_u0_internal
  have hint1 := F.Q_u1_internal
  have h14_0 := F.Q_u0_14_zero h014
  have h14_1 := F.Q_u1_14_zero h414
  have h0d : F.Q 0 0 = 0 := by rw [F.Q_diag 0]; decide
  have h4d : F.Q 4 4 = 0 := by rw [F.Q_diag 4]; decide
  have h14d : F.Q 14 14 = 0 := by rw [F.Q_diag 14]; decide
  have hfc04 : fixC 0 4 = 0 := by decide
  have hfc014 : fixC 0 14 = 0 := by decide
  have hfc414 : fixC 4 14 = 0 := by decide
  -- (1) `QSq(0, 4)`: `Q[1, 4] + 1 + 1 + 4 + |A ∩ B| = 6`, forcing `Q[1, 4] = 0` and `A ∩ B = ∅`
  have h04_sq := F.qSq (i := 0) (j := 4) (by decide)
  rw [g4_sum_fin32_split, g4_sum_uBlock0, g4_sum_uBlock1, g4_sum_uBlock2, h04, hfc04] at h04_sq
  have h04_w : ∑ l ∈ wSet, F.Q 0 l * F.Q l 4 = (F.setA ∩ F.setB).card := by
    have hfilt : F.setA ∩ F.setB = wSet.filter fun l => F.Q 0 l = 1 ∧ F.Q 4 l = 1 := by
      ext l; simp [Case2Frame.setA, Case2Frame.setB, and_assoc, and_left_comm]
    rw [hfilt, Finset.card_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [F.Q_symm l 4]
    obtain ⟨ha, hb, _⟩ := F.Q_0_4_14_le_one_on_wSet h014 h414 hl
    interval_cases F.Q 0 l <;> interval_cases F.Q 4 l <;> rfl
  rw [h04_w, h0d, h4d, hint0.1, hint0.2.2.1, hint0.2.2.2.1, h05,
    F.Q_symm 5 4, hint1.1, hu0_1.2 6 (by decide) (by decide), hu0_1.2 7 (by decide) (by decide),
    h08, F.Q_symm 8 4, h48, hu0_2.2 9 (by decide) (by decide),
    hu0_2.2 10 (by decide) (by decide), hu0_2.2 11 (by decide) (by decide),
    h014, F.Q_symm 14 4, h414] at h04_sq
  have h14 : F.Q 1 4 = 0 := by omega
  have hAB_card : (F.setA ∩ F.setB).card = 0 := by omega
  have hAB_empty : F.setA ∩ F.setB = ∅ := Finset.card_eq_zero.mp hAB_card
  -- (2) `QSq(0, 14)`: `|A ∩ C| + Q[14, 8] = 4`
  have h014_sq := F.qSq (i := 0) (j := 14) (by decide)
  rw [g4_sum_fin32_split, g4_sum_uBlock0, g4_sum_uBlock1, g4_sum_uBlock2, h014, hfc014] at h014_sq
  have h014_w : ∑ l ∈ wSet, F.Q 0 l * F.Q l 14 = F.partAC.card := by
    have hfilt : F.partAC = wSet.filter fun l => F.Q 0 l = 1 ∧ F.Q 14 l = 1 := by
      ext l; simp [Case2Frame.partAC, Case2Frame.setA, Case2Frame.setC, and_assoc, and_left_comm]
    rw [hfilt, Finset.card_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [F.Q_symm l 14]
    obtain ⟨ha, _, hc⟩ := F.Q_0_4_14_le_one_on_wSet h014 h414 hl
    interval_cases F.Q 0 l <;> interval_cases F.Q 14 l <;> rfl
  rw [h014_w, h0d, h14d, h04, F.Q_symm 1 14, F.Q_symm 2 14, F.Q_symm 3 14,
    F.Q_symm 5 14, F.Q_symm 6 14, F.Q_symm 7 14,
    h14_0.1, h14_0.2.1, h14_0.2.2, h14_1.1, h14_1.2.1, h14_1.2.2,
    h08, F.Q_symm 8 14, hu0_2.2 9 (by decide) (by decide),
    hu0_2.2 10 (by decide) (by decide), hu0_2.2 11 (by decide) (by decide)] at h014_sq
  have hAC_card : F.partAC.card = 4 - F.Q 14 8 := by omega
  -- (3) `QSq(4, 14)`: `|B ∩ C| + Q[14, 8] = 4`
  have h414_sq := F.qSq (i := 4) (j := 14) (by decide)
  rw [g4_sum_fin32_split, g4_sum_uBlock0, g4_sum_uBlock1, g4_sum_uBlock2, h414, hfc414] at h414_sq
  have h414_w : ∑ l ∈ wSet, F.Q 4 l * F.Q l 14 = F.partBC.card := by
    have hfilt : F.partBC = wSet.filter fun l => F.Q 4 l = 1 ∧ F.Q 14 l = 1 := by
      ext l; simp [Case2Frame.partBC, Case2Frame.setB, Case2Frame.setC, and_assoc, and_left_comm]
    rw [hfilt, Finset.card_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [F.Q_symm l 14]
    obtain ⟨_, hb, hc⟩ := F.Q_0_4_14_le_one_on_wSet h014 h414 hl
    interval_cases F.Q 4 l <;> interval_cases F.Q 14 l <;> rfl
  rw [h414_w, h4d, h14d, F.Q_symm 4 0, h04, F.Q_symm 1 14, F.Q_symm 2 14, F.Q_symm 3 14,
    F.Q_symm 5 14, F.Q_symm 6 14, F.Q_symm 7 14,
    h14_0.1, h14_0.2.1, h14_0.2.2, h14_1.1, h14_1.2.1, h14_1.2.2,
    h48, F.Q_symm 8 14, hu4_2.2 9 (by decide) (by decide),
    hu4_2.2 10 (by decide) (by decide), hu4_2.2 11 (by decide) (by decide)] at h414_sq
  have hBC_card : F.partBC.card = 4 - F.Q 14 8 := by omega
  -- (4) Exact inclusion-exclusion on `W` (`|W| = 19`) and part cardinalities
  have hABC_empty : F.setA ∩ F.setB ∩ F.setC = ∅ := by rw [hAB_empty, Finset.empty_inter]
  have hie := finset_card_union_three F.setA F.setB F.setC
  rw [hABC_empty, hAB_empty, Finset.card_empty] at hie
  have hsub : F.setA ∪ F.setB ∪ F.setC ⊆ wSet :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have hO_split := Finset.card_sdiff_add_card_eq_card hsub
  change F.partO.card + (F.setA ∪ F.setB ∪ F.setC).card = wSet.card at hO_split
  rw [g4_card_wSet] at hO_split
  have hA'_card : F.partA'.card = 4 + F.Q 14 8 := by
    have hsp := Finset.card_sdiff_add_card_inter F.setA (F.setB ∪ F.setC)
    rw [Finset.inter_union_distrib_left, hAB_empty, Finset.empty_union, hA] at hsp
    change F.partA'.card + F.partAC.card = 8 at hsp; omega
  have hB'_card : F.partB'.card = 4 + F.Q 14 8 := by
    have hsp := Finset.card_sdiff_add_card_inter F.setB (F.setA ∪ F.setC)
    rw [Finset.inter_union_distrib_left, Finset.inter_comm F.setB F.setA, hAB_empty,
      Finset.empty_union, hB] at hsp
    change F.partB'.card + F.partBC.card = 8 at hsp; omega
  have hC'_card : F.partC'.card = 2 * F.Q 14 8 := by
    have hsp := Finset.card_sdiff_add_card_inter F.setC (F.setA ∪ F.setB)
    have hd : Disjoint (F.setC ∩ F.setA) (F.setC ∩ F.setB) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact Finset.notMem_empty x
        (hAB_empty ▸ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).2, (Finset.mem_inter.mp hx2).2⟩)
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hd,
      Finset.inter_comm F.setC F.setA, Finset.inter_comm F.setC F.setB, hC] at hsp
    change F.partC'.card + (F.partAC.card + F.partBC.card) = 8 at hsp; omega
  have hO_card : F.partO.card = 3 - 2 * F.Q 14 8 := by
    change (F.setA ∪ F.setB ∪ F.setC).card + 0 + F.partAC.card + F.partBC.card =
      F.setA.card + F.setB.card + F.setC.card + 0 at hie
    omega
  exact ⟨h04, h14, h14_8_le, hA, hB, hC, hAB_empty, hAC_card, hBC_card,
    hA'_card, hB'_card, hC'_card, hO_card⟩

/-- **Case `Q[14, 8] = 0` (`has_wpart = 1`):** `C' = ∅` and exact 5-part `W`-partition
`(|AC|, |BC|, |A'|, |B'|, |C'|, |O|) = (4, 4, 4, 4, 0, 3)`. -/
theorem case2_g4c4_q14_8_eq_zero_partition (h05 : F.Q 0 5 = 1) (h08 : F.Q 0 8 = 1)
    (h48 : F.Q 4 8 = 1) (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    (h14_8 : F.Q 14 8 = 0) :
    F.partC' = ∅ ∧
    F.partAC.card = 4 ∧ F.partBC.card = 4 ∧ F.partA'.card = 4 ∧ F.partB'.card = 4 ∧
    F.partC'.card = 0 ∧ F.partO.card = 3 := by
  have hc := case2_g4c4_w_counts F h05 h08 h48 h014 h414
  rw [h14_8] at hc
  refine ⟨Finset.card_eq_zero.mp hc.2.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Case `Q[14, 8] = 1` (`has_wpart = 2`):** exact 6-part `W`-partition
`(|AC|, |BC|, |A'|, |B'|, |C'|, |O|) = (3, 3, 5, 5, 2, 1)` with unique `O = {o*}`. -/
theorem case2_g4c4_q14_8_eq_one_partition (h05 : F.Q 0 5 = 1) (h08 : F.Q 0 8 = 1)
    (h48 : F.Q 4 8 = 1) (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    (h14_8 : F.Q 14 8 = 1) :
    (∃! oStar : Fin 32, F.partO = {oStar}) ∧
    F.partAC.card = 3 ∧ F.partBC.card = 3 ∧ F.partA'.card = 5 ∧ F.partB'.card = 5 ∧
    F.partC'.card = 2 ∧ F.partO.card = 1 := by
  have hc := case2_g4c4_w_counts F h05 h08 h48 h014 h414
  rw [h14_8] at hc
  have hO1 : F.partO.card = 1 := hc.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨oStar, ho⟩ := Finset.card_eq_one.mp hO1
  refine ⟨⟨oStar, ho, fun o' ho' => by
    have hmem : o' ∈ ({oStar} : Finset (Fin 32)) := ho ▸ ho' ▸ Finset.mem_singleton_self o'
    exact Finset.mem_singleton.mp hmem⟩,
    hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.1, hO1⟩

/-! ### Section 3: `Q[14, 8] = 1` Master `Q[8, ·]` Identity, `{8, 9}` Impossibility, and `t_2(8) = o*` Pinning -/

/-- Exact disjoint-partition sum identity on `W` when `A ∩ B = ∅`:
`∑_A f + ∑_B f + ∑_C f + ∑_O f = ∑_W f + ∑_{AC ∪ BC} f`. -/
private lemma sum_w_ie_disjoint_AB (hAB : F.setA ∩ F.setB = ∅) (f : Fin 32 → ℕ) :
    (∑ l ∈ F.setA, f l) + (∑ l ∈ F.setB, f l) + (∑ l ∈ F.setC, f l) + (∑ l ∈ F.partO, f l) =
      (∑ l ∈ wSet, f l) + ∑ l ∈ F.partAC ∪ F.partBC, f l := by
  have hA_eq : F.setA = F.partAC ∪ F.partA' := by
    ext x; simp only [Case2Frame.partAC, Case2Frame.partA', Finset.mem_union, Finset.mem_inter,
      Finset.mem_sdiff]
    constructor
    · intro hxA
      by_cases hxC : x ∈ F.setC
      · exact Or.inl ⟨hxA, hxC⟩
      · have hxB : x ∉ F.setB := fun hB =>
          Finset.notMem_empty x (hAB ▸ Finset.mem_inter.mpr ⟨hxA, hB⟩)
        exact Or.inr ⟨hxA, by simp [hxB, hxC]⟩
    · rintro (⟨hxA, _⟩ | ⟨hxA, _⟩) <;> exact hxA
  have hd_AC_A' : Disjoint F.partAC F.partA' := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_inter.mp h1).2)
  have hB_eq : F.setB = F.partBC ∪ F.partB' := by
    ext x; simp only [Case2Frame.partBC, Case2Frame.partB', Finset.mem_union, Finset.mem_inter,
      Finset.mem_sdiff]
    constructor
    · intro hxB
      by_cases hxC : x ∈ F.setC
      · exact Or.inl ⟨hxB, hxC⟩
      · have hxA : x ∉ F.setA := fun hA =>
          Finset.notMem_empty x (hAB ▸ Finset.mem_inter.mpr ⟨hA, hxB⟩)
        exact Or.inr ⟨hxB, by simp [hxA, hxC]⟩
    · rintro (⟨hxB, _⟩ | ⟨hxB, _⟩) <;> exact hxB
  have hd_BC_B' : Disjoint F.partBC F.partB' := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_inter.mp h1).2)
  have hd_AC_BC : Disjoint F.partAC F.partBC := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact Finset.notMem_empty x
      (hAB ▸ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩)
  have hC_eq : F.setC = (F.partAC ∪ F.partBC) ∪ F.partC' := by
    ext x; simp only [Case2Frame.partAC, Case2Frame.partBC, Case2Frame.partC', Finset.mem_union,
      Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro hxC
      by_cases hxA : x ∈ F.setA
      · exact Or.inl (Or.inl ⟨hxA, hxC⟩)
      · by_cases hxB : x ∈ F.setB
        · exact Or.inl (Or.inr ⟨hxB, hxC⟩)
        · exact Or.inr ⟨hxC, by simp [hxA, hxB]⟩
    · rintro ((⟨_, hxC⟩ | ⟨_, hxC⟩) | ⟨hxC, _⟩) <;> exact hxC
  have hd_AB_C' : Disjoint (F.partAC ∪ F.partBC) F.partC' := by
    rw [Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_union.mp h1 with hAC | hBC
    · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ (Finset.mem_inter.mp hAC).1)
    · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_inter.mp hBC).1)
  have hd_A_B : Disjoint F.setA F.setB := Finset.disjoint_iff_inter_eq_empty.mpr hAB
  have hU_eq : F.setA ∪ F.setB ∪ F.setC = (F.setA ∪ F.setB) ∪ F.partC' := by
    ext x; simp only [Case2Frame.partC', Finset.mem_union, Finset.mem_sdiff]; tauto
  have hd_UAB_C' : Disjoint (F.setA ∪ F.setB) F.partC' := by
    rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h2).2 h1
  have hsub : F.setA ∪ F.setB ∪ F.setC ⊆ wSet :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have hW_sum := Finset.sum_sdiff hsub (f := f)
  change (∑ l ∈ F.partO, f l) + ∑ l ∈ F.setA ∪ F.setB ∪ F.setC, f l = ∑ l ∈ wSet, f l at hW_sum
  have hU_sum : ∑ l ∈ F.setA ∪ F.setB ∪ F.setC, f l =
      (∑ l ∈ F.setA, f l) + (∑ l ∈ F.setB, f l) + ∑ l ∈ F.partC', f l := by
    rw [hU_eq, Finset.sum_union hd_UAB_C', Finset.sum_union hd_A_B]
  have hC_sum : ∑ l ∈ F.setC, f l =
      (∑ l ∈ F.partAC ∪ F.partBC, f l) + ∑ l ∈ F.partC', f l := by
    rw [hC_eq, Finset.sum_union hd_AB_C']
  rw [hU_sum] at hW_sum
  omega

/-- **Master `Q[8, ·]` Identity for `Q[14, 8] = 1`:**
Combining `QSq(8, 0)`, `QSq(8, 4)`, `QSq(8, 14)`, and `CardRowDeg(8)` gives:
`Q[8, o*] = 2 + Q[14, 9] + ∑_{l ∈ AC ∪ BC} Q[8, l]`,
equivalently over `ℤ`:
`∑_{l ∈ AC ∪ BC} Q[8, l] - Q[8, o*] = -2 - Q[14, 9]`. -/
theorem case2_g4c4_q8_master_identity (h05 : F.Q 0 5 = 1) (h08 : F.Q 0 8 = 1)
    (h48 : F.Q 4 8 = 1) (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    (h14_8 : F.Q 14 8 = 1) {oStar : Fin 32} (ho : F.partO = {oStar}) :
    F.Q 8 oStar = 2 + F.Q 14 9 + ∑ l ∈ F.partAC ∪ F.partBC, F.Q 8 l ∧
    (∑ l ∈ F.partAC ∪ F.partBC, (F.Q 8 l : ℤ)) - (F.Q 8 oStar : ℤ) = -2 - (F.Q 14 9 : ℤ) := by
  have hc := case2_g4c4_w_counts F h05 h08 h48 h014 h414
  have h04 : F.Q 0 4 = 0 := hc.1
  have hAB : F.setA ∩ F.setB = ∅ := hc.2.2.2.2.2.2.1
  have h80 : F.Q 8 0 = 1 := by rw [F.Q_symm]; exact h08
  have h84 : F.Q 8 4 = 1 := by rw [F.Q_symm]; exact h48
  have h814 : F.Q 8 14 = 1 := by rw [F.Q_symm]; exact h14_8
  have hu8_0 := F.Q_uBlock_unique (by decide) (show (0 : Fin 32) ∈ uBlock 0 by decide) (by omega : 1 ≤ F.Q 8 0)
  have hu8_1 := F.Q_uBlock_unique (by decide) (show (4 : Fin 32) ∈ uBlock 1 by decide) (by omega : 1 ≤ F.Q 8 4)
  have hu0_2 := F.Q_uBlock_unique (by decide) (show (8 : Fin 32) ∈ uBlock 2 by decide) (by omega : 1 ≤ F.Q 0 8)
  have hu4_2 := F.Q_uBlock_unique (by decide) (show (8 : Fin 32) ∈ uBlock 2 by decide) (by omega : 1 ≤ F.Q 4 8)
  have hint2 := F.Q_u_internal 2
  have h89 : F.Q 8 9 = 1 := hint2.1
  have h810 : F.Q 8 10 = 0 := hint2.2.2.1
  have h811 : F.Q 8 11 = 0 := hint2.2.2.2.1
  have h0d : F.Q 0 0 = 0 := by rw [F.Q_diag 0]; decide
  have h4d : F.Q 4 4 = 0 := by rw [F.Q_diag 4]; decide
  have h8d : F.Q 8 8 = 0 := by rw [F.Q_diag 8]; decide
  have h14d : F.Q 14 14 = 0 := by rw [F.Q_diag 14]; decide
  have hfc80 : fixC 8 0 = 0 := by decide
  have hfc84 : fixC 8 4 = 0 := by decide
  have hfc814 : fixC 8 14 = 0 := by decide
  -- (1) `QSq(8, 0)` → `∑_{l ∈ A} Q[8, l] = 3`
  have h80_sq := F.qSq (i := 8) (j := 0) (by decide)
  rw [g4_sum_fin32_split, g4_sum_uBlock0, g4_sum_uBlock1, g4_sum_uBlock2, h80, hfc80] at h80_sq
  have h80_w : ∑ l ∈ wSet, F.Q 8 l * F.Q l 0 = ∑ l ∈ F.setA, F.Q 8 l := by
    rw [Case2Frame.setA, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [F.Q_symm l 0]
    have hle := (F.Q_0_4_14_le_one_on_wSet h014 h414 hl).1
    interval_cases F.Q 0 l <;> simp
  rw [h80_w, h0d, h8d, h89, h810, h811, h814, F.Q_symm 14 0, h014,
    F.Q_symm 4 0, h04, F.Q_symm 9 0, hu0_2.2 9 (by decide) (by decide),
    hu8_0.2 1 (by decide) (by decide), hu8_0.2 2 (by decide) (by decide), hu8_0.2 3 (by decide) (by decide),
    hu8_1.2 5 (by decide) (by decide), hu8_1.2 6 (by decide) (by decide), hu8_1.2 7 (by decide) (by decide)] at h80_sq
  have hsumA : ∑ l ∈ F.setA, F.Q 8 l = 3 := by omega
  -- (2) `QSq(8, 4)` → `∑_{l ∈ B} Q[8, l] = 3`
  have h84_sq := F.qSq (i := 8) (j := 4) (by decide)
  rw [g4_sum_fin32_split, g4_sum_uBlock0, g4_sum_uBlock1, g4_sum_uBlock2, h84, hfc84] at h84_sq
  have h84_w : ∑ l ∈ wSet, F.Q 8 l * F.Q l 4 = ∑ l ∈ F.setB, F.Q 8 l := by
    rw [Case2Frame.setB, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [F.Q_symm l 4]
    have hle := (F.Q_0_4_14_le_one_on_wSet h014 h414 hl).2.1
    interval_cases F.Q 4 l <;> simp
  rw [h84_w, h4d, h8d, h89, h810, h811, h814, F.Q_symm 14 4, h414,
    h04, F.Q_symm 9 4, hu4_2.2 9 (by decide) (by decide),
    hu8_0.2 1 (by decide) (by decide), hu8_0.2 2 (by decide) (by decide), hu8_0.2 3 (by decide) (by decide),
    hu8_1.2 5 (by decide) (by decide), hu8_1.2 6 (by decide) (by decide), hu8_1.2 7 (by decide) (by decide)] at h84_sq
  have hsumB : ∑ l ∈ F.setB, F.Q 8 l = 3 := by omega
  -- (3) `QSq(8, 14)` → `∑_{l ∈ C} Q[8, l] + Q[14, 9] = 1`
  have h814_sq := F.qSq (i := 8) (j := 14) (by decide)
  rw [g4_sum_fin32_split, g4_sum_uBlock0, g4_sum_uBlock1, g4_sum_uBlock2, h814, hfc814] at h814_sq
  have h814_w : ∑ l ∈ wSet, F.Q 8 l * F.Q l 14 = ∑ l ∈ F.setC, F.Q 8 l := by
    rw [Case2Frame.setC, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [F.Q_symm l 14]
    have hle := (F.Q_0_4_14_le_one_on_wSet h014 h414 hl).2.2
    interval_cases F.Q 14 l <;> simp
  rw [h814_w, h8d, h14d, h80, h014, h84, h414, h89, F.Q_symm 9 14, h810, h811,
    hu8_0.2 1 (by decide) (by decide), hu8_0.2 2 (by decide) (by decide), hu8_0.2 3 (by decide) (by decide),
    hu8_1.2 5 (by decide) (by decide), hu8_1.2 6 (by decide) (by decide), hu8_1.2 7 (by decide) (by decide)] at h814_sq
  have hsumC : (∑ l ∈ F.setC, F.Q 8 l) + F.Q 14 9 = 1 := by omega
  -- (4) `CardRowDeg(8)` → `∑_{l ∈ W} Q[8, l] = 9`
  have hdeg8 := F.cardRowDeg 8
  rw [g4_sum_fin32_split, F.cardFix 0 8, F.cardFix 1 8, F.cardFix 2 8, h814] at hdeg8
  simp only [fixDeg, show (8 : Fin 32).val < 12 by decide, ↓reduceIte] at hdeg8
  have hsumW : ∑ l ∈ wSet, F.Q 8 l = 9 := by omega
  -- Combine via disjoint-partition IE
  have hie := sum_w_ie_disjoint_AB F hAB (fun l => F.Q 8 l)
  rw [ho, Finset.sum_singleton, hsumA, hsumB, hsumW] at hie
  have hnat : F.Q 8 oStar = 2 + F.Q 14 9 + ∑ l ∈ F.partAC ∪ F.partBC, F.Q 8 l := by omega
  refine ⟨hnat, ?_⟩
  have hcast : (F.Q 8 oStar : ℤ) =
      2 + (F.Q 14 9 : ℤ) + ∑ l ∈ F.partAC ∪ F.partBC, (F.Q 8 l : ℤ) := by
    exact_mod_cast hnat
  omega

/-- **3-Line Impossibility of `N_{U_2}(14) = {8, 9}` (`Q[14, 8] = Q[14, 9] = 1`):**
Forces `Q[8, o*] ≥ 3`, contradicting `Q[8, o*] ≤ 2`. -/
theorem case2_g4c4_u2_89_impossible (h05 : F.Q 0 5 = 1) (h08 : F.Q 0 8 = 1)
    (h48 : F.Q 4 8 = 1) (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    (h14_8 : F.Q 14 8 = 1) (h14_9 : F.Q 14 9 = 1) : False := by
  obtain ⟨⟨oStar, ho, _⟩, _⟩ := case2_g4c4_q14_8_eq_one_partition F h05 h08 h48 h014 h414 h14_8
  have hm := (case2_g4c4_q8_master_identity F h05 h08 h48 h014 h414 h14_8 ho).1
  have hle : F.Q 8 oStar ≤ 2 := F.Q_le_two 8 oStar
  omega

/-- **Exact `t_2(8) = o*` Pinning for `Q[14, 8] = 1` (`has_wpart = 2`):**
Whenever `Q[14, 8] = 1` and `O = {o*}`:
1. `Q[14, 9] = 0` and `Q[14, 10] + Q[14, 11] = 1` (so `N_{U_2}(14) ∈ {{8, 10}, {8, 11}}`),
2. `Q[8, o*] = 2` (so `t_2(8) = o*`) and `Q[8, l] ≤ 1` for all `l ≠ o*`,
3. `15 ≤ o*.val` (`o* ∈ I \ {14}`), hence `T ∩ O = ∅` (`12 ∉ O` and `13 ∉ O`),
4. `Q[9, o*] = Q[10, o*] = Q[11, o*] = 0`,
5. `Q[8, l] = 0` for all `l ∈ AC ∪ BC`. -/
theorem case2_g4c4_q14_8_eq_one_pinning (h05 : F.Q 0 5 = 1) (h08 : F.Q 0 8 = 1)
    (h48 : F.Q 4 8 = 1) (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    (h14_8 : F.Q 14 8 = 1) {oStar : Fin 32} (ho : F.partO = {oStar}) :
    F.Q 14 9 = 0 ∧ F.Q 14 10 + F.Q 14 11 = 1 ∧
    F.Q 8 oStar = 2 ∧ (∀ l : Fin 32, l ≠ oStar → F.Q 8 l ≤ 1) ∧
    15 ≤ oStar.val ∧ (12 : Fin 32) ∉ F.partO ∧ (13 : Fin 32) ∉ F.partO ∧
    F.Q 9 oStar = 0 ∧ F.Q 10 oStar = 0 ∧ F.Q 11 oStar = 0 ∧
    ∀ l ∈ F.partAC ∪ F.partBC, F.Q 8 l = 0 := by
  have hm := (case2_g4c4_q8_master_identity F h05 h08 h48 h014 h414 h14_8 ho).1
  have hle : F.Q 8 oStar ≤ 2 := F.Q_le_two 8 oStar
  have h14_9 : F.Q 14 9 = 0 := by omega
  have h8o : F.Q 8 oStar = 2 := by omega
  have hsum0 : ∑ l ∈ F.partAC ∪ F.partBC, F.Q 8 l = 0 := by omega
  have hACBC0 : ∀ l ∈ F.partAC ∪ F.partBC, F.Q 8 l = 0 := fun l hl =>
    Finset.sum_eq_zero_iff.mp hsum0 l hl
  -- `Q[14, 10] + Q[14, 11] = 1` from `CardFix(2, 14) = 2`
  have h14_u2 := F.cardFix 2 14
  rw [ite_eq_right (by decide), g4_sum_uBlock2, h14_8, h14_9] at h14_u2
  have h1011 : F.Q 14 10 + F.Q 14 11 = 1 := by omega
  -- `o* ∈ wSet` and `Q[8, o*] = 2` forces `15 ≤ o*.val` (not in `T = {12, 13}`)
  have ho_w : oStar ∈ wSet := by
    have hmem : oStar ∈ F.partO := ho ▸ Finset.mem_singleton_self oStar
    exact (Finset.mem_sdiff.mp hmem).1
  have ho_ge15 : 15 ≤ oStar.val := by
    have hcases := (Finset.mem_filter.mp ho_w).2
    rcases hcases with h12 | h13 | h15
    · exfalso
      have hne : (8 : Fin 32) ≠ oStar := fun h => by rw [← h] at h12; norm_num at h12
      have hle1 := F.Q_le_one_of_tBlock (Or.inl h12) hne
      rw [F.Q_symm] at hle1; omega
    · exfalso
      have hne : (8 : Fin 32) ≠ oStar := fun h => by rw [← h] at h13; norm_num at h13
      have hle1 := F.Q_le_one_of_tBlock (Or.inr h13) hne
      rw [F.Q_symm] at hle1; omega
    · exact h15
  have h12n : (12 : Fin 32) ∉ F.partO := fun h => by
    rw [ho, Finset.mem_singleton] at h; rw [← h] at ho_ge15; norm_num at ho_ge15
  have h13n : (13 : Fin 32) ∉ F.partO := fun h => by
    rw [ho, Finset.mem_singleton] at h; rw [← h] at ho_ge15; norm_num at ho_ge15
  -- `CardFix(2, o*) = 2` with `Q[o*, 8] = 2` forces `Q[9..11, o*] = 0`
  have hcf2 := F.cardFix 2 oStar
  rw [ite_eq_right (by omega : ¬ oStar.val < 12), g4_sum_uBlock2,
    F.Q_symm oStar 8, h8o, F.Q_symm oStar 9, F.Q_symm oStar 10, F.Q_symm oStar 11] at hcf2
  refine ⟨h14_9, h1011, h8o, fun l hl => F.Q_le_one_of_u_ne_t2 (by decide) h8o hl,
    ho_ge15, h12n, h13n, by omega, by omega, by omega, hACBC0⟩

/-! ### Section 4: Exact Canonical `parts5` Domains (`392` and `712`) -/

/-- Part index `0..5` in the `G_Q = 4, Q = 0` `W`-partition
(`0 = AC, 1 = BC, 2 = A', 3 = B', 4 = C', 5 = O`), matching `G4_SIG` in `c99_cert_checker`. -/
def Case2Frame.g4PartOf (l : Fin 32) : Fin 6 :=
  if l ∈ F.partAC then 0
  else if l ∈ F.partBC then 1
  else if l ∈ F.partA' then 2
  else if l ∈ F.partB' then 3
  else if l ∈ F.partC' then 4
  else 5

/-- The `p`-th part of `W` (`0 = AC, 1 = BC, 2 = A', 3 = B', 4 = C', 5 = O`). -/
def Case2Frame.g4PartSet : Fin 6 → Finset (Fin 32)
  | 0 => F.partAC
  | 1 => F.partBC
  | 2 => F.partA'
  | 3 => F.partB'
  | 4 => F.partC'
  | 5 => F.partO

/-- Part capacities `[4, 4, 4, 4, 0, 3]` for `Q[14, 8] = 0` (`has_wpart = 1`). -/
def g4Cap0 : Fin 6 → ℕ
  | 0 => 4
  | 1 => 4
  | 2 => 4
  | 3 => 4
  | 4 => 0
  | 5 => 3

/-- Part capacities `[3, 3, 5, 5, 2, 1]` for `Q[14, 8] = 1` (`has_wpart = 2`). -/
def g4Cap1 : Fin 6 → ℕ
  | 0 => 3
  | 1 => 3
  | 2 => 5
  | 3 => 5
  | 4 => 2
  | 5 => 1

/-- Canonical `parts5` domain for `Q[14, 8] = 0` (`has_wpart = 1`):
`p₁₂ ≤ p₁₃ ∈ {0, 1, 2, 3, 5}`, `p₁₅, p₁₆, p₁₇ ∈ {1, 3, 5}`, capacity `[4, 4, 4, 4, 0, 3]`. -/
def case2G4Parts5Domain0 : Finset (Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  (({0, 1, 2, 3, 5} : Finset (Fin 6)) ×ˢ ({0, 1, 2, 3, 5} : Finset (Fin 6)) ×ˢ
    ({1, 3, 5} : Finset (Fin 6)) ×ˢ ({1, 3, 5} : Finset (Fin 6)) ×ˢ
    ({1, 3, 5} : Finset (Fin 6))).filter fun (p12, p13, p15, p16, p17) =>
    p12 ≤ p13 ∧ ∀ p : Fin 6, ([p12, p13, p15, p16, p17].count p) ≤ g4Cap0 p

/-- Canonical `parts5` domain for `Q[14, 8] = 1` (`has_wpart = 2`):
`p₁₂ ≤ p₁₃ ∈ {0, 1, 2, 3, 4}` (`T ∩ O = ∅`), `p₁₅, p₁₆, p₁₇ ∈ {1, 3, 4, 5}`,
capacity `[3, 3, 5, 5, 2, 1]`. -/
def case2G4Parts5Domain1 : Finset (Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  (({0, 1, 2, 3, 4} : Finset (Fin 6)) ×ˢ ({0, 1, 2, 3, 4} : Finset (Fin 6)) ×ˢ
    ({1, 3, 4, 5} : Finset (Fin 6)) ×ˢ ({1, 3, 4, 5} : Finset (Fin 6)) ×ˢ
    ({1, 3, 4, 5} : Finset (Fin 6))).filter fun (p12, p13, p15, p16, p17) =>
    p12 ≤ p13 ∧ ∀ p : Fin 6, ([p12, p13, p15, p16, p17].count p) ≤ g4Cap1 p

private lemma card_prod5_filter {α : Type*} [DecidableEq α]
    (s1 s2 s3 s4 s5 : Finset α) (P : α × α × α × α × α → Prop) [DecidablePred P] :
    ((s1 ×ˢ s2 ×ˢ s3 ×ˢ s4 ×ˢ s5).filter P).card =
      ∑ a ∈ s1, ∑ b ∈ s2, ∑ c ∈ s3, ∑ d ∈ s4, ∑ e ∈ s5, if P (a, b, c, d, e) then 1 else 0 := by
  rw [Finset.card_filter]
  simp_rw [Finset.sum_product]

private lemma list_count_five_split (a b c d e p : Fin 6) :
    [a, b, c, d, e].count p = [a, b].count p + [c, d, e].count p := by
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  omega

private def g4Fiber0 (n1 n3 n5 : ℕ) : ℕ :=
  ∑ c ∈ ({1, 3, 5} : Finset (Fin 6)),
    ∑ d ∈ ({1, 3, 5} : Finset (Fin 6)),
      ∑ e ∈ ({1, 3, 5} : Finset (Fin 6)),
        if n1 + [c, d, e].count 1 ≤ 4 ∧ n3 + [c, d, e].count 3 ≤ 4 ∧ n5 + [c, d, e].count 5 ≤ 3
        then 1 else 0

private lemma g4_cap0_iff {a b c d e : Fin 6}
    (ha : a ∈ ({0, 1, 2, 3, 5} : Finset (Fin 6))) (hb : b ∈ ({0, 1, 2, 3, 5} : Finset (Fin 6)))
    (hc : c ∈ ({1, 3, 5} : Finset (Fin 6))) (hd : d ∈ ({1, 3, 5} : Finset (Fin 6)))
    (he : e ∈ ({1, 3, 5} : Finset (Fin 6))) :
    (∀ p : Fin 6, [a, b, c, d, e].count p ≤ g4Cap0 p) ↔
      [a, b].count 1 + [c, d, e].count 1 ≤ 4 ∧
      [a, b].count 3 + [c, d, e].count 3 ≤ 4 ∧
      [a, b].count 5 + [c, d, e].count 5 ≤ 3 := by
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · rw [← list_count_five_split]; exact hall 1
    · rw [← list_count_five_split]; exact hall 3
    · rw [← list_count_five_split]; exact hall 5
  · rintro ⟨h1, h3, h5⟩ p
    rw [list_count_five_split]
    fin_cases p
    · dsimp [g4Cap0]
      have h0c : [c, d, e].count 0 = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd he
        rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
          rcases he with rfl | rfl | rfl <;> rfl
      have h0ab : [a, b].count 0 ≤ 2 := by
        simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
      omega
    · exact h1
    · dsimp [g4Cap0]
      have h2c : [c, d, e].count 2 = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd he
        rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
          rcases he with rfl | rfl | rfl <;> rfl
      have h2ab : [a, b].count 2 ≤ 2 := by
        simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
      omega
    · exact h3
    · dsimp [g4Cap0]
      have hne4 : ∀ x : Fin 6, x ∈ ({0, 1, 2, 3, 5} : Finset (Fin 6)) → x ≠ 4 := by decide
      have hne4' : ∀ x : Fin 6, x ∈ ({1, 3, 5} : Finset (Fin 6)) → x ≠ 4 := by decide
      simp [hne4 a ha, hne4 b hb, hne4' c hc, hne4' d hd, hne4' e he]
    · exact h5

/-- **Exact `392`-case count for the canonical `has_wpart = 1` (`Q[14, 8] = 0`) `parts5` domain.** -/
theorem card_case2G4Parts5Domain0 : case2G4Parts5Domain0.card = 392 := by
  dsimp only [case2G4Parts5Domain0]
  rw [card_prod5_filter]
  dsimp only
  have hinner : ∀ a ∈ ({0, 1, 2, 3, 5} : Finset (Fin 6)), ∀ b ∈ ({0, 1, 2, 3, 5} : Finset (Fin 6)),
      (∑ c ∈ ({1, 3, 5} : Finset (Fin 6)),
        ∑ d ∈ ({1, 3, 5} : Finset (Fin 6)),
          ∑ e ∈ ({1, 3, 5} : Finset (Fin 6)),
            if a ≤ b ∧ ∀ p : Fin 6, [a, b, c, d, e].count p ≤ g4Cap0 p then 1 else 0) =
      if a ≤ b then g4Fiber0 ([a, b].count 1) ([a, b].count 3) ([a, b].count 5) else 0 := by
    intro a ha b hb
    by_cases hab : a ≤ b
    · rw [ite_eq_left hab]; dsimp only [g4Fiber0]
      refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun d hd =>
        Finset.sum_congr rfl fun e he => ?_
      simp only [hab, true_and, g4_cap0_iff ha hb hc hd he]
    · rw [ite_eq_right hab]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ =>
        Finset.sum_eq_zero fun e _ => by simp [hab]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hinner a ha b hb]
  let g4Fiber0Fast : ℕ → ℕ → ℕ → ℕ := fun n1 n3 n5 =>
    if n5 = 2 then 20 else if n1 = 2 ∨ n3 = 2 ∨ n5 = 1 then 26 else 27
  have hfast : ∀ a ∈ ({0, 1, 2, 3, 5} : Finset (Fin 6)), ∀ b ∈ ({0, 1, 2, 3, 5} : Finset (Fin 6)),
      (if a ≤ b then g4Fiber0 ([a, b].count 1) ([a, b].count 3) ([a, b].count 5) else 0) =
      if a ≤ b then g4Fiber0Fast ([a, b].count 1) ([a, b].count 3) ([a, b].count 5) else 0 := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hfast a ha b hb]
  decide

private def g4Fiber1 (n1 n4 : ℕ) : ℕ :=
  ∑ c ∈ ({1, 3, 4, 5} : Finset (Fin 6)),
    ∑ d ∈ ({1, 3, 4, 5} : Finset (Fin 6)),
      ∑ e ∈ ({1, 3, 4, 5} : Finset (Fin 6)),
        if n1 + [c, d, e].count 1 ≤ 3 ∧ n4 + [c, d, e].count 4 ≤ 2 ∧ [c, d, e].count 5 ≤ 1
        then 1 else 0

private lemma g4_cap1_iff {a b c d e : Fin 6}
    (ha : a ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6))) (hb : b ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)))
    (hc : c ∈ ({1, 3, 4, 5} : Finset (Fin 6))) (hd : d ∈ ({1, 3, 4, 5} : Finset (Fin 6)))
    (he : e ∈ ({1, 3, 4, 5} : Finset (Fin 6))) :
    (∀ p : Fin 6, [a, b, c, d, e].count p ≤ g4Cap1 p) ↔
      [a, b].count 1 + [c, d, e].count 1 ≤ 3 ∧
      [a, b].count 4 + [c, d, e].count 4 ≤ 2 ∧
      [c, d, e].count 5 ≤ 1 := by
  have h5ab : [a, b].count 5 = 0 := by
    have hne5 : ∀ x : Fin 6, x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)) → x ≠ 5 := by decide
    simp [hne5 a ha, hne5 b hb]
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · rw [← list_count_five_split]; exact hall 1
    · rw [← list_count_five_split]; exact hall 4
    · have h5 := hall 5; rw [list_count_five_split, h5ab, zero_add] at h5; exact h5
  · rintro ⟨h1, h4, h5⟩ p
    rw [list_count_five_split]
    fin_cases p
    · dsimp [g4Cap1]
      have h0c : [c, d, e].count 0 = 0 := by
        have hne0 : ∀ x : Fin 6, x ∈ ({1, 3, 4, 5} : Finset (Fin 6)) → x ≠ 0 := by decide
        simp [hne0 c hc, hne0 d hd, hne0 e he]
      have h0ab : [a, b].count 0 ≤ 2 := by
        simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
      omega
    · exact h1
    · dsimp [g4Cap1]
      have h2le : [a, b].count 2 + [c, d, e].count 2 ≤ 5 := by
        simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
      exact h2le
    · dsimp [g4Cap1]
      have h3le : [a, b].count 3 + [c, d, e].count 3 ≤ 5 := by
        simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
      exact h3le
    · exact h4
    · dsimp [g4Cap1]; omega

/-- **Exact `712`-case count for the canonical `has_wpart = 2` (`Q[14, 8] = 1`) `parts5` domain.** -/
theorem card_case2G4Parts5Domain1 : case2G4Parts5Domain1.card = 712 := by
  dsimp only [case2G4Parts5Domain1]
  rw [card_prod5_filter]
  dsimp only
  have hinner : ∀ a ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)), ∀ b ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)),
      (∑ c ∈ ({1, 3, 4, 5} : Finset (Fin 6)),
        ∑ d ∈ ({1, 3, 4, 5} : Finset (Fin 6)),
          ∑ e ∈ ({1, 3, 4, 5} : Finset (Fin 6)),
            if a ≤ b ∧ ∀ p : Fin 6, [a, b, c, d, e].count p ≤ g4Cap1 p then 1 else 0) =
      if a ≤ b then g4Fiber1 ([a, b].count 1) ([a, b].count 4) else 0 := by
    intro a ha b hb
    by_cases hab : a ≤ b
    · rw [ite_eq_left hab]; dsimp only [g4Fiber1]
      refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun d hd =>
        Finset.sum_congr rfl fun e he => ?_
      simp only [hab, true_and, g4_cap1_iff ha hb hc hd he]
    · rw [ite_eq_right hab]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ =>
        Finset.sum_eq_zero fun e _ => by simp [hab]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hinner a ha b hb]
  let g4Fiber1Fast : ℕ → ℕ → ℕ := fun n1 n4 =>
    if n4 = 2 then 20 else if n1 + n4 = 2 then 43 else if n4 = 1 then 44 else if n1 = 1 then 52 else 53
  have hfast : ∀ a ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)), ∀ b ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)),
      (if a ≤ b then g4Fiber1 ([a, b].count 1) ([a, b].count 4) else 0) =
      if a ≤ b then g4Fiber1Fast ([a, b].count 1) ([a, b].count 4) else 0 := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hfast a ha b hb]
  decide

/-- Whenever `A ∩ B = ∅`, `g4PartOf l = p` implies `l ∈ g4PartSet p` for every `l ∈ wSet`. -/
private lemma g4PartOf_mem_g4PartSet (hAB : F.setA ∩ F.setB = ∅)
    {l : Fin 32} (hl : l ∈ wSet) (p : Fin 6) (hp : F.g4PartOf l = p) :
    l ∈ F.g4PartSet p := by
  subst hp
  dsimp only [Case2Frame.g4PartOf]
  split_ifs with h0 h1 h2 h3 h4
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · refine Finset.mem_sdiff.mpr ⟨hl, fun hU => ?_⟩
    rcases Finset.mem_union.mp hU with hABu | hC
    · rcases Finset.mem_union.mp hABu with hA | hB
      · by_cases hC' : l ∈ F.setC
        · exact h0 (Finset.mem_inter.mpr ⟨hA, hC'⟩)
        · have hB' : l ∉ F.setB := fun hb =>
            Finset.notMem_empty l (hAB ▸ Finset.mem_inter.mpr ⟨hA, hb⟩)
          exact h2 (Finset.mem_sdiff.mpr ⟨hA, by simp [hB', hC']⟩)
      · by_cases hC' : l ∈ F.setC
        · exact h1 (Finset.mem_inter.mpr ⟨hB, hC'⟩)
        · have hA' : l ∉ F.setA := fun ha =>
            Finset.notMem_empty l (hAB ▸ Finset.mem_inter.mpr ⟨ha, hB⟩)
          exact h3 (Finset.mem_sdiff.mpr ⟨hB, by simp [hA', hC']⟩)
    · by_cases hA : l ∈ F.setA
      · exact h0 (Finset.mem_inter.mpr ⟨hA, hC⟩)
      · by_cases hB : l ∈ F.setB
        · exact h1 (Finset.mem_inter.mpr ⟨hB, hC⟩)
        · exact h4 (Finset.mem_sdiff.mpr ⟨hC, by simp [hA, hB]⟩)

/-- Universal capacity bound: `[g4PartOf 12, ..., g4PartOf 17].count p ≤ (g4PartSet p).card`. -/
private lemma g4_parts5_count_le_partSet (hAB : F.setA ∩ F.setB = ∅) (p : Fin 6) :
    ([F.g4PartOf 12, F.g4PartOf 13, F.g4PartOf 15, F.g4PartOf 16, F.g4PartOf 17].count p) ≤
      (F.g4PartSet p).card := by
  let S5 : Finset (Fin 32) := {12, 13, 15, 16, 17}
  have hcount_eq :
      ([F.g4PartOf 12, F.g4PartOf 13, F.g4PartOf 15, F.g4PartOf 16, F.g4PartOf 17].count p) =
        (S5.filter fun l => F.g4PartOf l = p).card := by
    rw [Finset.card_filter]
    dsimp only [S5]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  rw [hcount_eq]
  refine Finset.card_le_card fun l hl => ?_
  rcases Finset.mem_filter.mp hl with ⟨hl5, hlp⟩
  have hlw : l ∈ wSet := by
    simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hl5
    rcases hl5 with rfl | rfl | rfl | rfl | rfl <;> decide
  exact g4PartOf_mem_g4PartSet F hAB hlw p hlp

/-- If `Q[0, l] = 0`, then `g4PartOf l ∉ {0, 2}` (so `g4PartOf l ∈ {1, 3, 4, 5}`). -/
private lemma g4PartOf_notA {l : Fin 32} (hq0 : F.Q 0 l = 0) :
    F.g4PartOf l = 1 ∨ F.g4PartOf l = 3 ∨ F.g4PartOf l = 4 ∨ F.g4PartOf l = 5 := by
  have hlA : l ∉ F.setA := fun h => by have := (Finset.mem_filter.mp h).2; omega
  have hAC : l ∉ F.partAC := fun h => hlA (Finset.mem_inter.mp h).1
  have hA' : l ∉ F.partA' := fun h => hlA (Finset.mem_sdiff.mp h).1
  dsimp only [Case2Frame.g4PartOf]
  rw [ite_eq_right hAC, ite_eq_right hA']
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Under a normalized `G_Q = 4, Q = 0` collision with `Q[14, 8] = 0` (`has_wpart = 1`),
`t_2(1) = 15, t_2(2) = 16, t_2(3) = 17`, and `g4PartOf 12 ≤ g4PartOf 13`, the 5-tuple
`(g4PartOf 12, g4PartOf 13, g4PartOf 15, g4PartOf 16, g4PartOf 17)` lies in the
`392`-element canonical domain `case2G4Parts5Domain0`. -/
theorem case2_g4c4_parts5_mem_domain0 (h05 : F.Q 0 5 = 1) (h08 : F.Q 0 8 = 1)
    (h48 : F.Q 4 8 = 1) (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    (h115 : F.Q 1 15 = 2) (h216 : F.Q 2 16 = 2) (h317 : F.Q 3 17 = 2)
    (h14_8 : F.Q 14 8 = 0) (hsym : F.g4PartOf 12 ≤ F.g4PartOf 13) :
    (F.g4PartOf 12, F.g4PartOf 13, F.g4PartOf 15, F.g4PartOf 16, F.g4PartOf 17) ∈
      case2G4Parts5Domain0 := by
  have hc := case2_g4c4_w_counts F h05 h08 h48 h014 h414
  have hAB : F.setA ∩ F.setB = ∅ := hc.2.2.2.2.2.2.1
  obtain ⟨hC'0, hAC4, hBC4, hA'4, hB'4, hC'card, hO3⟩ :=
    case2_g4c4_q14_8_eq_zero_partition F h05 h08 h48 h014 h414 h14_8
  have hQ0_15 : F.Q 0 15 = 0 := by
    have h := F.cardFix 0 15
    rw [ite_eq_right (by decide), g4_sum_uBlock0, F.Q_symm 15 1, h115, F.Q_symm 15 0] at h; omega
  have hQ0_16 : F.Q 0 16 = 0 := by
    have h := F.cardFix 0 16
    rw [ite_eq_right (by decide), g4_sum_uBlock0, F.Q_symm 16 2, h216, F.Q_symm 16 0] at h; omega
  have hQ0_17 : F.Q 0 17 = 0 := by
    have h := F.cardFix 0 17
    rw [ite_eq_right (by decide), g4_sum_uBlock0, F.Q_symm 17 3, h317, F.Q_symm 17 0] at h; omega
  have hne4 : ∀ l : Fin 32, F.g4PartOf l ≠ 4 := fun l => by
    dsimp only [Case2Frame.g4PartOf]; rw [hC'0]
    simp only [Finset.notMem_empty, ↓reduceIte]
    split_ifs <;> decide
  have hmem_no4 : ∀ l : Fin 32, F.g4PartOf l ∈ ({0, 1, 2, 3, 5} : Finset (Fin 6)) := fun l => by
    have h4 := hne4 l
    generalize hv : F.g4PartOf l = v at h4 ⊢
    fin_cases v <;> simp_all
  have hmem_135 : ∀ l : Fin 32, F.Q 0 l = 0 → F.g4PartOf l ∈ ({1, 3, 5} : Finset (Fin 6)) := by
    intro l hq0
    have h4 := hne4 l
    rcases g4PartOf_notA F hq0 with h | h | h | h
    · simp [h]
    · simp [h]
    · exact absurd h h4
    · simp [h]
  dsimp only [case2G4Parts5Domain0]
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product,
    Finset.mem_product]
  refine ⟨⟨hmem_no4 12, hmem_no4 13, hmem_135 15 hQ0_15, hmem_135 16 hQ0_16, hmem_135 17 hQ0_17⟩,
    hsym, fun p => ?_⟩
  have hle := g4_parts5_count_le_partSet F hAB p
  have hcap : (F.g4PartSet p).card = g4Cap0 p := by
    fin_cases p <;> dsimp [Case2Frame.g4PartSet, g4Cap0] <;> assumption
  dsimp only
  omega

/-- Under a normalized `G_Q = 4, Q = 0` collision with `Q[14, 8] = 1` (`has_wpart = 2`),
`t_2(1) = 15, t_2(2) = 16, t_2(3) = 17`, and `g4PartOf 12 ≤ g4PartOf 13`, the 5-tuple
`(g4PartOf 12, g4PartOf 13, g4PartOf 15, g4PartOf 16, g4PartOf 17)` lies in the
`712`-element canonical domain `case2G4Parts5Domain1`. -/
theorem case2_g4c4_parts5_mem_domain1 (h05 : F.Q 0 5 = 1) (h08 : F.Q 0 8 = 1)
    (h48 : F.Q 4 8 = 1) (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    (h115 : F.Q 1 15 = 2) (h216 : F.Q 2 16 = 2) (h317 : F.Q 3 17 = 2)
    (h14_8 : F.Q 14 8 = 1) (hsym : F.g4PartOf 12 ≤ F.g4PartOf 13) :
    (F.g4PartOf 12, F.g4PartOf 13, F.g4PartOf 15, F.g4PartOf 16, F.g4PartOf 17) ∈
      case2G4Parts5Domain1 := by
  have hc := case2_g4c4_w_counts F h05 h08 h48 h014 h414
  have hAB : F.setA ∩ F.setB = ∅ := hc.2.2.2.2.2.2.1
  obtain ⟨⟨oStar, ho, _⟩, hAC3, hBC3, hA'5, hB'5, hC'2, hO1⟩ :=
    case2_g4c4_q14_8_eq_one_partition F h05 h08 h48 h014 h414 h14_8
  have hpin := case2_g4c4_q14_8_eq_one_pinning F h05 h08 h48 h014 h414 h14_8 ho
  have h12nO : (12 : Fin 32) ∉ F.partO := hpin.2.2.2.2.2.1
  have h13nO : (13 : Fin 32) ∉ F.partO := hpin.2.2.2.2.2.2.1
  have hQ0_15 : F.Q 0 15 = 0 := by
    have h := F.cardFix 0 15
    rw [ite_eq_right (by decide), g4_sum_uBlock0, F.Q_symm 15 1, h115, F.Q_symm 15 0] at h; omega
  have hQ0_16 : F.Q 0 16 = 0 := by
    have h := F.cardFix 0 16
    rw [ite_eq_right (by decide), g4_sum_uBlock0, F.Q_symm 16 2, h216, F.Q_symm 16 0] at h; omega
  have hQ0_17 : F.Q 0 17 = 0 := by
    have h := F.cardFix 0 17
    rw [ite_eq_right (by decide), g4_sum_uBlock0, F.Q_symm 17 3, h317, F.Q_symm 17 0] at h; omega
  have hmem_no5 : ∀ l ∈ wSet, l ∉ F.partO → F.g4PartOf l ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)) := by
    intro l hlw hnO
    have hne5 : F.g4PartOf l ≠ 5 := fun h5 =>
      hnO (g4PartOf_mem_g4PartSet F hAB hlw 5 h5)
    generalize hv : F.g4PartOf l = v at hne5 ⊢
    fin_cases v <;> simp_all
  have hmem_1345 : ∀ l : Fin 32, F.Q 0 l = 0 → F.g4PartOf l ∈ ({1, 3, 4, 5} : Finset (Fin 6)) := by
    intro l hq0
    rcases g4PartOf_notA F hq0 with h | h | h | h <;> simp [h]
  dsimp only [case2G4Parts5Domain1]
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product,
    Finset.mem_product]
  refine ⟨⟨hmem_no5 12 (by decide) h12nO, hmem_no5 13 (by decide) h13nO,
      hmem_1345 15 hQ0_15, hmem_1345 16 hQ0_16, hmem_1345 17 hQ0_17⟩,
    hsym, fun p => ?_⟩
  have hle := g4_parts5_count_le_partSet F hAB p
  have hcap : (F.g4PartSet p).card = g4Cap1 p := by
    fin_cases p <;> dsimp [Case2Frame.g4PartSet, g4Cap1] <;> assumption
  dsimp only
  omega

end Case2G4C4

end Graphs.Conway99
