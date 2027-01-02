import Graphs.Conway99.CoreProfileEngine
import Graphs.Conway99.SubsetEdgeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wave 37 Direct Zero-Assumption `m_core = 10` `K₁₀ == 0` Pure-Integer Farkas Proofs (`3 / 3`)

Formalizes the **`3` zero-assumption (`assumes_g9_5309_zero = False`) `m_core = 10` `89`-vertex
`56`-equation pure-integer LP Farkas refutations** from Wave 37
(`cert_w37_j9_k10_refutations.json`), directly checking `A₀ᵀ y ≤ 0` and `b₀ᵀ y > 0` across ALL
Conway-local valid extensions of `K₁₀` in the Lean 4 kernel (ZERO external assumptions, ZERO
`g9[5309] = 0`, ZERO floating point, ZERO `native_decide`):

1. **`w37K10_e20_0`** (mask `1044661497868`, `4`-regular, `20` edges, `4` triangles, `20` valid
   extensions, `b₀ᵀ y = 1 > 0`, `max_col = 0`);
2. **`w37K10_e20_1`** (mask `1044670256800`, `4`-regular, `20` edges, `5` triangles, `21` valid
   extensions, `b₀ᵀ y = 1 > 0`, `max_col = 0`);
3. **`w37K10_e18_L23_disjoint_K1`** (mask `11717236144`, `L₂(3) ⊔ K₁`, `18` edges, degrees
   `[4⁹, 0]`, `6` triangles, `20` valid extensions, `b₀ᵀ y = 4 > 0`, `max_col = 0`).

Also provides a general reusable `OuterEqFarkasCert` engine (`conway99_outer_eq_farkas_sound`)
applicable to ANY `m`-vertex core graph `maskGraph m adjMask` via pruned downward-closed
recursion over all Conway-local valid extensions (using NO `g9[5309] = 0` assumption), certifies
all `3` `K₁₀` graphs are pairwise non-isomorphic (`4`, `5`, `6` triangles), and records the
unconditional universal bound `|E(H)| ≤ 19` for every `10`-vertex subgraph (from
`SubsetEdgeBounds.lean`, zero `g9[5309] = 0` assumption).
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: General Zero-Assumption Outer-Equation LP Farkas Engine -/

section OuterEqFarkas

/-- Direct outer-equation pure-`ℤ` LP Farkas certificate for an `m`-vertex core graph
`maskGraph m adjMask` in Conway-99 (using ONLY the `1 + m + C(m, 2)` outer-vertex counting
equations `A₀ n = b₀` and Conway-local extension validity — ZERO `g9[5309] = 0` assumption!). -/
structure OuterEqFarkasCert where
  m : ℕ
  adjMask : ℕ
  y0 : ℤ
  y1 : List ℤ
  yPair : List (ℕ × ℕ × ℤ)

/-- Can vertex `k < m` be added to a Conway-local valid subset `cur` (disjoint from `k`) while
preserving Conway-local validity?
Checks:
1. For every `u ∈ cur`, `cn_H(u, k) < if adj u k then 1 else 2` (from `cn_G(e u, e k)` + `w`),
2. `|N_H(k) ∩ cur| ≤ 1` (from `λ = 1` on `w ~ e k`),
3. For every `u ∈ cur` with `adj u k`, `|N_H(u) ∩ cur| = 0` (so adding `k` gives `≤ 1`, from `λ = 1` on `w ~ e u`). -/
def OuterEqFarkasCert.canAdd (m adjMask cur k : ℕ) : Bool :=
  (allRange m fun u =>
    !cur.testBit u ||
    (cnM m adjMask u k < if maskAdj adjMask u k then 1 else 2)) &&
  (nbhdInterCardM m adjMask k cur ≤ 1) &&
  (allRange m fun u =>
    !(cur.testBit u && maskAdj adjMask u k) ||
    (nbhdInterCardM m adjMask u cur == 0))

/-- Dual column value `(A₀ᵀ y)_S` on attachment bitmask `mask`. -/
def OuterEqFarkasCert.colVal (c : OuterEqFarkasCert) (mask : ℕ) : ℤ :=
  c.y0 +
  sumRange c.m (fun u => if mask.testBit u then c.y1.getD u 0 else 0) +
  (c.yPair.foldl (fun acc p =>
    if mask.testBit p.1 && mask.testBit p.2.1 then acc + p.2.2 else acc) 0)

/-- Dual RHS value `b₀ᵀ y = y₀ (99 - m) + ∑_u y₁[u] (14 - deg u) + ∑_{(i,j,v)} v (tgt - cn(i,j))`. -/
def OuterEqFarkasCert.rhsVal (c : OuterEqFarkasCert) : ℤ :=
  c.y0 * (99 - (c.m : ℤ)) +
  sumRange c.m (fun u => c.y1.getD u 0 * (14 - (degM c.m c.adjMask u : ℤ))) +
  (c.yPair.foldl (fun acc p =>
    acc + p.2.2 * ((if maskAdj c.adjMask p.1 p.2.1 then (1 : ℤ) else 2) -
      (cnM c.m c.adjMask p.1 p.2.1 : ℤ))) 0)

/-- Pruned downward-closed DFS over all subsets of `{0, ..., k - 1}` verifying `colVal ≤ 0` on
every Conway-local valid extension of `maskGraph c.m c.adjMask`. -/
def OuterEqFarkasCert.checkColsDFS (c : OuterEqFarkasCert) : ℕ → ℕ → Bool
  | 0, cur => decide (c.colVal cur ≤ 0)
  | k + 1, cur =>
    c.checkColsDFS k cur &&
    (!OuterEqFarkasCert.canAdd c.m c.adjMask cur k || c.checkColsDFS k (cur ||| (1 <<< k)))

/-- Count of Conway-local valid extensions (matching `nx_exts` in Wave 37 certificates). -/
def OuterEqFarkasCert.countValidDFS (m adjMask : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, cur =>
    countValidDFS m adjMask k cur +
    (if canAdd m adjMask cur k then countValidDFS m adjMask k (cur ||| (1 <<< k)) else 0)

/-- Decidable soundness check for `OuterEqFarkasCert`:
1. `m ≤ 99` and every pair `(i, j, _)` in `yPair` satisfies `i < j < m`;
2. `0 < c.rhsVal`;
3. `c.colVal S ≤ 0` for every Conway-local valid subset `S ⊆ Fin m`. -/
def OuterEqFarkasCert.check (c : OuterEqFarkasCert) : Bool :=
  (c.m ≤ 99) &&
  c.yPair.all (fun p => p.1 < p.2.1 && p.2.1 < c.m) &&
  decide (0 < c.rhsVal) &&
  c.checkColsDFS c.m 0

private lemma foldl_add_shift {α : Type*} (xs : List α) (f : α → ℤ) (init : ℤ) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f a), ih (f a)]
    ring

private lemma checkColsDFS_sound (c : OuterEqFarkasCert) (S : ℕ)
    (hvalid : ∀ u v : Fin c.m, S.testBit u.val = true → S.testBit v.val = true →
      u ≠ v → cnM c.m c.adjMask u.val v.val < if maskAdj c.adjMask u.val v.val then 1 else 2)
    (hdeg1 : ∀ u : Fin c.m, S.testBit u.val = true → nbhdInterCardM c.m c.adjMask u.val S ≤ 1)
    (k : ℕ) (hk : k ≤ c.m) (cur : ℕ)
    (hlo : ∀ j, j < k → cur.testBit j = false)
    (hhi : ∀ j, k ≤ j → cur.testBit j = S.testBit j)
    (hdfs : c.checkColsDFS k cur = true) :
    c.colVal S ≤ 0 := by
  induction k generalizing cur with
  | zero =>
    have heq : cur = S := Nat.eq_of_testBit_eq fun j => hhi j (Nat.zero_le j)
    subst heq
    simpa [OuterEqFarkasCert.checkColsDFS] using hdfs
  | succ k ih =>
    simp only [OuterEqFarkasCert.checkColsDFS, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at hdfs
    rcases hdfs with ⟨h0, h1⟩
    by_cases hbit : S.testBit k = true
    · have hcur_sub_S : ∀ j, cur.testBit j = true → S.testBit j = true := by
        intro j hj
        by_cases hjk : j < k + 1
        · rw [hlo j hjk] at hj; exact absurd hj Bool.false_ne_true
        · rw [← hhi j (by omega)]; exact hj
      have hk_lt : k < c.m := by omega
      have hcan : OuterEqFarkasCert.canAdd c.m c.adjMask cur k = true := by
        simp only [OuterEqFarkasCert.canAdd, Bool.and_eq_true, allRange_eq_true_iff,
          Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro u
          by_cases hu : cur.testBit u.val = true
          · right
            have hne : u ≠ ⟨k, hk_lt⟩ := by
              intro heq; have : u.val = k := congrArg Fin.val heq
              rw [this, hlo k (by omega)] at hu; exact Bool.false_ne_true hu
            exact hvalid u ⟨k, hk_lt⟩ (hcur_sub_S u.val hu) hbit hne
          · left; exact Bool.eq_false_iff.mpr hu
        · have hle : nbhdInterCardM c.m c.adjMask k cur ≤ nbhdInterCardM c.m c.adjMask k S := by
            rw [nbhdInterCardM_eq_card (u := ⟨k, hk_lt⟩), nbhdInterCardM_eq_card (u := ⟨k, hk_lt⟩)]
            refine Finset.card_le_card fun v hv => ?_
            rcases Finset.mem_inter.mp hv with ⟨hkv, hvC⟩
            exact Finset.mem_inter.mpr ⟨hkv, mem_maskToFinset.mpr (hcur_sub_S v.val (mem_maskToFinset.mp hvC))⟩
          exact le_trans hle (hdeg1 ⟨k, hk_lt⟩ hbit)
        · intro u
          by_cases hu : (cur.testBit u.val && maskAdj c.adjMask u.val k) = true
          · right
            simp only [Bool.and_eq_true] at hu
            rcases hu with ⟨huC, huAdj⟩
            have hsub : insert (⟨k, hk_lt⟩ : Fin c.m)
                ((maskGraph c.m c.adjMask).neighborFinset u ∩ maskToFinset c.m cur) ⊆
                (maskGraph c.m c.adjMask).neighborFinset u ∩ maskToFinset c.m S := by
              intro v hv
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact Finset.mem_inter.mpr
                  ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huAdj, mem_maskToFinset.mpr hbit⟩
              · rcases Finset.mem_inter.mp hv' with ⟨huv, hvC⟩
                exact Finset.mem_inter.mpr ⟨huv, mem_maskToFinset.mpr (hcur_sub_S v.val (mem_maskToFinset.mp hvC))⟩
            have hk_not : (⟨k, hk_lt⟩ : Fin c.m) ∉
                (maskGraph c.m c.adjMask).neighborFinset u ∩ maskToFinset c.m cur := by
              intro hm
              have := mem_maskToFinset.mp (Finset.mem_inter.mp hm).2
              rw [hlo k (by omega)] at this; exact Bool.false_ne_true this
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hk_not] at hcard
            have hd := hdeg1 u (hcur_sub_S u.val huC)
            rw [nbhdInterCardM_eq_card] at hd ⊢
            omega
          · left; exact Bool.eq_false_iff.mpr hu
      have hdfs' : c.checkColsDFS k (cur ||| (1 <<< k)) = true := by
        rcases h1 with hfalse | hok
        · rw [hcan] at hfalse; cases hfalse
        · exact hok
      refine ih (by omega) (cur ||| (1 <<< k)) ?_ ?_ hdfs'
      · intro j hj
        rw [Nat.testBit_or, hlo j (by omega), Nat.testBit_shiftLeft]
        simp [show ¬ k ≤ j by omega]
      · intro j hj
        rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hjk : j = k
        · subst hjk; simp [hbit]
        · have hlt : k + 1 ≤ j := by omega
          rw [hhi j hlt]
          have : (1 : ℕ).testBit (j - k) = false := by
            cases hd : j - k with
            | zero => omega
            | succ d => rw [Nat.testBit_succ]; simp
          simp [this]
    · refine ih (by omega) cur (fun j hj => hlo j (by omega)) ?_ h0
      intro j hj
      by_cases hjk : j = k
      · rw [hjk, hlo k (by omega), Bool.eq_false_iff.mpr hbit]
      · exact hhi j (by omega)

private def bitsMask : ∀ {k : ℕ}, (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, f => bitsMask (fun i : Fin k => f i.castSucc) ||| (if f (Fin.last k) then 1 <<< k else 0)

private lemma bitsMask_testBit : ∀ {k : ℕ} (f : Fin k → Bool) (j : ℕ),
    (bitsMask f).testBit j = if hj : j < k then f ⟨j, hj⟩ else false
  | 0, _, _ => by simp [bitsMask]
  | k + 1, f, j => by
    simp only [bitsMask, Nat.testBit_or, bitsMask_testBit]
    by_cases hfk : f (Fin.last k) = true
    · rw [ite_eq_left hfk, Nat.testBit_shiftLeft]
      by_cases hjk : j < k
      · rw [dite_eq_left hjk, dite_eq_left (by omega : j < k + 1)]
        simp [show ¬ k ≤ j by omega]
      · rw [dite_eq_right hjk]
        by_cases hjeq : j = k
        · rw [hjeq, dite_eq_left (by omega : k < k + 1)]
          simpa [Fin.last] using hfk.symm
        · rw [dite_eq_right (by omega : ¬ j < k + 1)]
          have h1b : (1 : ℕ).testBit (j - k) = false := by
            cases hd : j - k with
            | zero => omega
            | succ d => rw [Nat.testBit_succ]; simp
          simp [h1b]
    · rw [ite_eq_right hfk, Nat.zero_testBit, Bool.or_false]
      by_cases hjk : j < k
      · rw [dite_eq_left hjk, dite_eq_left (by omega : j < k + 1)]; rfl
      · rw [dite_eq_right hjk]
        by_cases hjeq : j = k
        · rw [hjeq, dite_eq_left (by omega : k < k + 1)]
          exact (Bool.eq_false_iff.mpr hfk).symm
        · rw [dite_eq_right (by omega : ¬ j < k + 1)]

private lemma outer_degM_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m adjMask : ℕ} {H : Finset V}
    (e : maskGraph m adjMask ≃g G.induce (H : Set V)) (u : Fin m) :
    (G.neighborFinset (e u).1 ∩ H).card = degM m adjMask u.val := by
  rw [degM, sumRangeNat_indicator_eq_filter_card]
  refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hux, hxH⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact e.map_rel_iff.mp (by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hux)
  · intro x₁ _ x₂ _ h
    have := congrArg (fun z => (e z).1) h; simpa using this
  · intro v hv
    have huv : G.Adj (e u).1 (e v).1 := e.map_rel_iff.mpr (Finset.mem_filter.mp hv).2
    exact ⟨(e v).1, Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr huv, (e v).2⟩, by simp⟩

private lemma outer_cnM_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m adjMask : ℕ} {H : Finset V}
    (e : maskGraph m adjMask ≃g G.induce (H : Set V)) (u v : Fin m) :
    ((G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) ∩ H).card = cnM m adjMask u.val v.val := by
  rw [cnM, sumRangeNat_indicator_eq_filter_card]
  refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨huv, hxH⟩
    rcases Finset.mem_inter.mp huv with ⟨hux, hvx⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩⟩
    · exact e.map_rel_iff.mp (by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hux)
    · exact e.map_rel_iff.mp (by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hvx)
  · intro x₁ _ x₂ _ h
    have := congrArg (fun z => (e z).1) h; simpa using this
  · intro z hz
    have hboth := Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hz).2
    have huz : G.Adj (e u).1 (e z).1 := e.map_rel_iff.mpr hboth.1
    have hvz : G.Adj (e v).1 (e z).1 := e.map_rel_iff.mpr hboth.2
    exact ⟨(e z).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr huz,
       (SimpleGraph.mem_neighborFinset G _ _).mpr hvz⟩, (e z).2⟩, by simp⟩

/-- **General Zero-Assumption Outer-Equation Farkas Soundness (`conway99_outer_eq_farkas_sound`):**
If `c.check = true`, then NO Conway-99 graph `G = srg(99, 14, 1, 2)` contains an induced copy
of `maskGraph c.m c.adjMask` — using ZERO `g9[5309] = 0` or external assumptions! -/
theorem conway99_outer_eq_farkas_sound (c : OuterEqFarkasCert) (hchk : c.check = true) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ (H : Finset V), IsEmpty (maskGraph c.m c.adjMask ≃g G.induce (H : Set V)) := by
  intro V _ _ G _ hG H
  refine ⟨fun e => ?_⟩
  simp only [OuterEqFarkasCert.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hm_le, hpairs⟩, hrhs_pos⟩, hdfs⟩
  let out : Finset V := Finset.univ \ H
  have hH_card : H.card = c.m := by simpa using (Fintype.card_congr e.toEquiv).symm
  have hout_card : out.card = 99 - c.m := by
    dsimp only [out]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ, hG.card_eq, hH_card]
  have hval_inj : Function.Injective fun u : Fin c.m => (e u).1 :=
    fun _ _ h => e.injective (Subtype.ext h)
  -- Encode each outer vertex's attachment set as an `m`-bit integer mask `wMask w`.
  let wMask : V → ℕ := fun w => bitsMask fun u : Fin c.m => decide (G.Adj w (e u).1)
  have hwMask_bit : ∀ (w : V) (j : ℕ),
      (wMask w).testBit j = if hj : j < c.m then decide (G.Adj w (e ⟨j, hj⟩).1) else false :=
    fun w j => bitsMask_testBit _ j
  have hwMask_adj : ∀ (w : V) (u : Fin c.m),
      (wMask w).testBit u.val = true ↔ G.Adj w (e u).1 := by
    intro w u
    rw [hwMask_bit w u.val, dite_eq_left u.isLt, decide_eq_true_eq]
  -- 1. Every `w ∈ out` has a Conway-local valid `wMask w`, hence `c.colVal (wMask w) ≤ 0`.
  have hcol_le : ∀ w ∈ out, c.colVal (wMask w) ≤ 0 := by
    intro w hw
    have hw_notH : w ∉ H := (Finset.mem_sdiff.mp hw).2
    refine checkColsDFS_sound c (wMask w) ?_ ?_ c.m (le_refl c.m) 0
      (fun j _ => by simp) (fun j hj => by rw [Nat.zero_testBit, hwMask_bit w j, dite_eq_right (by omega)]) hdfs
    · intro u v hu hv huv
      have hwu : G.Adj w (e u).1 := (hwMask_adj w u).mp hu
      have hwv : G.Adj w (e v).1 := (hwMask_adj w v).mp hv
      have hne : (e u).1 ≠ (e v).1 := hval_inj.ne huv
      have hcn_tot : (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1).card =
          if maskAdj c.adjMask u.val v.val then 1 else 2 := by
        by_cases hadj : maskAdj c.adjMask u.val v.val = true
        · have hGadj : G.Adj (e u).1 (e v).1 := e.map_rel_iff.mpr hadj
          rw [ite_eq_left hadj, hG.srg.adj_common hGadj]
        · rw [ite_eq_right hadj, hG.srg.nonadj_common hne (fun h => hadj (e.map_rel_iff.mp h))]
      have hsplit := Finset.card_sdiff_add_card_inter
        (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) H
      rw [hcn_tot, outer_cnM_eq e u v] at hsplit
      have hw_mem : w ∈ (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) \ H :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwu.symm,
           (SimpleGraph.mem_neighborFinset G _ _).mpr hwv.symm⟩, hw_notH⟩
      have hpos := Finset.card_pos.mpr ⟨w, hw_mem⟩
      omega
    · intro u hu
      have hwu : G.Adj w (e u).1 := (hwMask_adj w u).mp hu
      rw [nbhdInterCardM_eq_card]
      have hsub : ((maskGraph c.m c.adjMask).neighborFinset u ∩ maskToFinset c.m (wMask w)).image
            (fun v : Fin c.m => (e v).1) ⊆
          G.neighborFinset w ∩ G.neighborFinset (e u).1 := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨v, hvI, rfl⟩
        rcases Finset.mem_inter.mp hvI with ⟨huv, hvS⟩
        exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr ((hwMask_adj w v).mp (mem_maskToFinset.mp hvS)),
           (SimpleGraph.mem_neighborFinset G _ _).mpr
             (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp huv))⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hval_inj, hG.srg.adj_common hwu] at hle
      exact hle
  -- 2. Summing `c.colVal (wMask w)` over `w ∈ out` equals `c.rhsVal`.
  have hdeg_sum : ∀ u : Fin c.m,
      (∑ w ∈ out, if (wMask w).testBit u.val then (1 : ℤ) else 0) =
        14 - (degM c.m c.adjMask u.val : ℤ) := by
    intro u
    have hcnt : (out.filter fun w => (wMask w).testBit u.val = true) = G.neighborFinset (e u).1 \ H := by
      ext w
      simp only [out, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset, hwMask_adj w u, G.adj_comm, and_comm]
    rw [Finset.sum_boole, hcnt]
    have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset (e u).1) H
    rw [hG.srg.deg (e u).1, outer_degM_eq e u] at hsplit
    have hle : degM c.m c.adjMask u.val ≤ 14 := by omega
    have hsub : (G.neighborFinset (e u).1 \ H).card = 14 - degM c.m c.adjMask u.val := by omega
    rw [hsub, Nat.cast_sub hle]
    norm_num
  have hcn_sum : ∀ u v : Fin c.m, u ≠ v →
      (∑ w ∈ out, if (wMask w).testBit u.val && (wMask w).testBit v.val then (1 : ℤ) else 0) =
        (if maskAdj c.adjMask u.val v.val then (1 : ℤ) else 2) - (cnM c.m c.adjMask u.val v.val : ℤ) := by
    intro u v huv
    have hcnt : (out.filter fun w => ((wMask w).testBit u.val && (wMask w).testBit v.val) = true) =
        (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) \ H := by
      ext w
      simp only [out, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_univ,
        true_and, Bool.and_eq_true, SimpleGraph.mem_neighborFinset, hwMask_adj, G.adj_comm]
      tauto
    rw [Finset.sum_boole, hcnt]
    have hne : (e u).1 ≠ (e v).1 := hval_inj.ne huv
    have hcn_tot : (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1).card =
        if maskAdj c.adjMask u.val v.val then 1 else 2 := by
      by_cases hadj : maskAdj c.adjMask u.val v.val = true
      · have hGadj : G.Adj (e u).1 (e v).1 := e.map_rel_iff.mpr hadj
        rw [ite_eq_left hadj, hG.srg.adj_common hGadj]
      · rw [ite_eq_right hadj, hG.srg.nonadj_common hne (fun h => hadj (e.map_rel_iff.mp h))]
    have hsplit := Finset.card_sdiff_add_card_inter
      (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) H
    rw [hcn_tot, outer_cnM_eq e u v] at hsplit
    by_cases hadj : maskAdj c.adjMask u.val v.val = true
    · simp only [hadj, ↓reduceIte] at hsplit ⊢
      have hcast := congrArg (Nat.cast : ℕ → ℤ) hsplit
      push_cast at hcast; linarith
    · simp only [hadj, Bool.false_eq_true, ↓reduceIte] at hsplit ⊢
      have hcast := congrArg (Nat.cast : ℕ → ℤ) hsplit
      push_cast at hcast; linarith
  have hfold_sum : ∀ (ps : List (ℕ × ℕ × ℤ)),
      (∀ p ∈ ps, p.1 < p.2.1 ∧ p.2.1 < c.m) →
      (∑ w ∈ out, ps.foldl (fun acc p =>
          if (wMask w).testBit p.1 && (wMask w).testBit p.2.1 then acc + p.2.2 else acc) 0) =
        ps.foldl (fun acc p =>
          acc + p.2.2 * ((if maskAdj c.adjMask p.1 p.2.1 then (1 : ℤ) else 2) -
            (cnM c.m c.adjMask p.1 p.2.1 : ℤ))) 0 := by
    intro ps hps
    induction ps with
    | nil => simp
    | cons p tl ih =>
      have hp0 := hps p (by simp)
      have htl := ih (fun q hq => hps q (by simp [hq]))
      have hstep_L : ∀ w ∈ out,
          (p :: tl).foldl (fun acc q =>
            if (wMask w).testBit q.1 && (wMask w).testBit q.2.1 then acc + q.2.2 else acc) 0 =
          (if (wMask w).testBit p.1 && (wMask w).testBit p.2.1 then p.2.2 else 0) +
          tl.foldl (fun acc q =>
            if (wMask w).testBit q.1 && (wMask w).testBit q.2.1 then acc + q.2.2 else acc) 0 := by
        intro w _
        simp only [List.foldl_cons, zero_add]
        have hf := foldl_add_shift tl (fun q => if (wMask w).testBit q.1 && (wMask w).testBit q.2.1 then q.2.2 else 0)
        have hfn : (fun acc (q : ℕ × ℕ × ℤ) =>
            if (wMask w).testBit q.1 && (wMask w).testBit q.2.1 then acc + q.2.2 else acc) =
          (fun acc q => acc + if (wMask w).testBit q.1 && (wMask w).testBit q.2.1 then q.2.2 else 0) := by
          funext acc q; split_ifs <;> ring
        rw [hfn, hf]
      rw [Finset.sum_congr rfl hstep_L, Finset.sum_add_distrib, htl]
      simp only [List.foldl_cons, zero_add]
      conv_rhs => rw [foldl_add_shift tl]
      congr 1
      have hmul : ∑ w ∈ out, (if (wMask w).testBit p.1 && (wMask w).testBit p.2.1 then p.2.2 else 0) =
          p.2.2 * ∑ w ∈ out, (if (wMask w).testBit p.1 && (wMask w).testBit p.2.1 then (1 : ℤ) else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
      rw [hmul]
      have hc := hcn_sum ⟨p.1, by omega⟩ ⟨p.2.1, hp0.2⟩
        (by intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega)
      exact congrArg (p.2.2 * ·) hc
  have hsum_eq : ∑ w ∈ out, c.colVal (wMask w) = c.rhsVal := by
    simp only [OuterEqFarkasCert.colVal, OuterEqFarkasCert.rhsVal, Finset.sum_add_distrib,
      sumRange_eq_fin_sum]
    have h0 : ∑ _w ∈ out, c.y0 = c.y0 * (99 - (c.m : ℤ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hout_card, Nat.cast_sub hm_le]; norm_num; ring
    have h1 : (∑ w ∈ out, ∑ u : Fin c.m, if (wMask w).testBit u.val then c.y1.getD u.val 0 else 0) =
        ∑ u : Fin c.m, c.y1.getD u.val 0 * (14 - (degM c.m c.adjMask u.val : ℤ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← hdeg_sum u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
    have h2 := hfold_sum c.yPair (fun p hp => by simpa using hpairs p hp)
    rw [h0, h1, h2]
  have hsum_le : ∑ w ∈ out, c.colVal (wMask w) ≤ 0 := Finset.sum_nonpos hcol_le
  linarith

end OuterEqFarkas

/-! ### Section 2: All `3 / 3` Wave-37 Direct Zero-Assumption `m_core = 10` `K₁₀ == 0` Proofs -/

section Wave37K10Direct

/-- `K10_e20_0`: `4`-regular `20`-edge `10`-vertex Conway-local valid graph (`4` triangles,
`20` valid extensions, mask `1044661497868`). -/
def w37K10_e20_0 : SimpleGraph (Fin 10) := maskGraph 10 1044661497868

/-- `K10_e20_1`: `4`-regular `20`-edge `10`-vertex Conway-local valid graph (`5` triangles,
`21` valid extensions, mask `1044670256800`). -/
def w37K10_e20_1 : SimpleGraph (Fin 10) := maskGraph 10 1044670256800

/-- `K10_e18_L23_disjoint_K1`: `L₂(3) ⊔ K₁` (`18` edges, degrees `[4⁹, 0]`, `6` triangles,
`20` valid extensions, mask `11717236144`). -/
def w37K10_e18_L23_disjoint_K1 : SimpleGraph (Fin 10) := maskGraph 10 11717236144

/-- Literal Wave-37 `56`-eq `89`-vertex pure-`ℤ` Farkas certificate for `K10_e20_0` (`rhs = 1`). -/
def w37Farkas_K10_e20_0 : OuterEqFarkasCert where
  m := 10
  adjMask := 1044661497868
  y0 := -1
  y1 := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  yPair := [(0, 7, -1), (0, 8, -1), (1, 6, -1), (1, 8, -1), (2, 5, -1),
            (2, 7, -1), (3, 5, -1), (3, 6, -1), (4, 9, -1)]

/-- Literal Wave-37 `56`-eq `89`-vertex pure-`ℤ` Farkas certificate for `K10_e20_1` (`rhs = 1`). -/
def w37Farkas_K10_e20_1 : OuterEqFarkasCert where
  m := 10
  adjMask := 1044670256800
  y0 := -1
  y1 := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  yPair := [(0, 7, -1), (0, 9, -1), (1, 6, -1), (1, 9, -1), (2, 4, -1),
            (2, 8, -1), (3, 5, -1), (3, 8, -1), (4, 5, -1), (6, 7, -1)]

/-- Literal Wave-37 `56`-eq `89`-vertex pure-`ℤ` Farkas certificate for `L₂(3) ⊔ K₁` (`rhs = 4`). -/
def w37Farkas_K10_e18_L23_disjoint_K1 : OuterEqFarkasCert where
  m := 10
  adjMask := 11717236144
  y0 := 0
  y1 := [0, 0, 0, 0, 0, 0, 0, 0, 0, -1]
  yPair := [(0, 9, 1), (1, 9, 1), (2, 9, 1), (3, 9, 1), (4, 9, 1),
            (5, 9, 1), (6, 9, 1), (7, 9, 1), (8, 9, 1)]

private def w37OrdTri10 (adjMask : ℕ) : ℕ :=
  sumRangeNat 10 fun u => sumRangeNat 10 fun v => sumRangeNat 10 fun w =>
    if maskAdj adjMask u v && maskAdj adjMask v w && maskAdj adjMask u w then 1 else 0

private lemma w37OrdTri10_eq_card (adjMask : ℕ) :
    w37OrdTri10 adjMask =
      (Finset.univ.filter fun t : Fin 10 × Fin 10 × Fin 10 =>
        (maskGraph 10 adjMask).Adj t.1 t.2.1 ∧
        (maskGraph 10 adjMask).Adj t.2.1 t.2.2 ∧
        (maskGraph 10 adjMask).Adj t.1 t.2.2).card := by
  dsimp only [w37OrdTri10]
  simp_rw [sumRangeNat_eq_fin_sum]
  rw [Finset.card_filter]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ =>
      if_congr (by simp [maskGraph, Bool.and_eq_true, and_assoc]) rfl rfl

private lemma w37_noniso_of_tri10 {m1 m2 : ℕ} (hne : w37OrdTri10 m1 ≠ w37OrdTri10 m2) :
    IsEmpty (maskGraph 10 m1 ≃g maskGraph 10 m2) := ⟨fun iso => by
  have hbij : (Finset.univ.filter fun t : Fin 10 × Fin 10 × Fin 10 =>
      (maskGraph 10 m1).Adj t.1 t.2.1 ∧
      (maskGraph 10 m1).Adj t.2.1 t.2.2 ∧
      (maskGraph 10 m1).Adj t.1 t.2.2).card =
    (Finset.univ.filter fun t : Fin 10 × Fin 10 × Fin 10 =>
      (maskGraph 10 m2).Adj t.1 t.2.1 ∧
      (maskGraph 10 m2).Adj t.2.1 t.2.2 ∧
      (maskGraph 10 m2).Adj t.1 t.2.2).card := by
    refine Finset.card_bij (fun t _ => (iso t.1, iso t.2.1, iso t.2.2)) ?_ ?_ ?_
    · intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2, h3⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        iso.map_rel_iff.mpr h1, iso.map_rel_iff.mpr h2, iso.map_rel_iff.mpr h3⟩
    · intro t₁ _ t₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (iso.injective h.1) (Prod.ext (iso.injective h.2.1) (iso.injective h.2.2))
    · intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2, h3⟩
      exact ⟨(iso.symm t.1, iso.symm t.2.1, iso.symm t.2.2), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, iso.symm.map_rel_iff.mpr h1, iso.symm.map_rel_iff.mpr h2,
         iso.symm.map_rel_iff.mpr h3⟩, by simp⟩
  rw [← w37OrdTri10_eq_card, ← w37OrdTri10_eq_card] at hbij
  exact hne hbij⟩

/-- **Wave-37 Direct `K10_e20_0 == 0` (`4`-regular, `20` edges, `4` triangles, `assumes_g9_5309_zero = False`).** -/
theorem conway99_w37_k10_e20_0_impossible :
    w37Farkas_K10_e20_0.rhsVal = 1 ∧
    OuterEqFarkasCert.countValidDFS 10 1044661497868 10 0 = 20 ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ (H : Finset V), IsEmpty (w37K10_e20_0 ≃g G.induce (H : Set V)) :=
  ⟨by decide, by decide, fun hG H => conway99_outer_eq_farkas_sound w37Farkas_K10_e20_0 (by decide) hG H⟩

/-- **Wave-37 Direct `K10_e20_1 == 0` (`4`-regular, `20` edges, `5` triangles, `assumes_g9_5309_zero = False`).** -/
theorem conway99_w37_k10_e20_1_impossible :
    w37Farkas_K10_e20_1.rhsVal = 1 ∧
    OuterEqFarkasCert.countValidDFS 10 1044670256800 10 0 = 21 ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ (H : Finset V), IsEmpty (w37K10_e20_1 ≃g G.induce (H : Set V)) :=
  ⟨by decide, by decide, fun hG H => conway99_outer_eq_farkas_sound w37Farkas_K10_e20_1 (by decide) hG H⟩

/-- **Wave-37 Direct `L₂(3) ⊔ K₁ == 0` (`18` edges, `6` triangles, `assumes_g9_5309_zero = False`).** -/
theorem conway99_w37_k10_e18_l23_disjoint_k1_impossible :
    w37Farkas_K10_e18_L23_disjoint_K1.rhsVal = 4 ∧
    OuterEqFarkasCert.countValidDFS 10 11717236144 10 0 = 20 ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ (H : Finset V), IsEmpty (w37K10_e18_L23_disjoint_K1 ≃g G.induce (H : Set V)) :=
  ⟨by decide, by decide, fun hG H =>
    conway99_outer_eq_farkas_sound w37Farkas_K10_e18_L23_disjoint_K1 (by decide) hG H⟩

/-- **All `3 / 3` Wave-37 Direct Zero-Assumption `m_core = 10` `K₁₀`s Are Pairwise Non-Isomorphic
(`4, 5, 6` triangles), Conway-Local Valid, and Unconditionally Impossible (plus `e(K₁₀) ≤ 19`).** -/
theorem conway99_w37_all3_k10_direct_refuted :
    IsEmpty (w37K10_e20_0 ≃g w37K10_e20_1) ∧
    IsEmpty (w37K10_e20_0 ≃g w37K10_e18_L23_disjoint_K1) ∧
    IsEmpty (w37K10_e20_1 ≃g w37K10_e18_L23_disjoint_K1) ∧
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      IsConway99 G → ∀ (H : Finset V),
        IsEmpty (w37K10_e20_0 ≃g G.induce (H : Set V)) ∧
        IsEmpty (w37K10_e20_1 ≃g G.induce (H : Set V)) ∧
        IsEmpty (w37K10_e18_L23_disjoint_K1 ≃g G.induce (H : Set V)) ∧
        (H.card = 10 → inducedEdgeCard G H ≤ 19) :=
  ⟨w37_noniso_of_tri10 (by decide),
   w37_noniso_of_tri10 (by decide),
   w37_noniso_of_tri10 (by decide),
   fun hG H =>
    ⟨conway99_w37_k10_e20_0_impossible.2.2 hG H,
     conway99_w37_k10_e20_1_impossible.2.2 hG H,
     conway99_w37_k10_e18_l23_disjoint_k1_impossible.2.2 hG H,
     fun h10 => (conway99_no_ten_vertex_twenty_edges hG H h10).1⟩⟩

end Wave37K10Direct

end Graphs.Conway99
