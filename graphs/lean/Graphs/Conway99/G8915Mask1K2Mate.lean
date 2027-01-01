import Graphs.Conway99.G8915K2Mate

/-!
# Wave 31 Pure-SRG Double-Counting Lock (`S(p*) ↔ S(q*)`) & Zero-Computer `mask 1` `K₂`-Mate Exclusion

Companion to `Graphs.Conway99.G8915K2Mate`, this module formalizes Wave 31's verified 6-line
pure-SRG double-counting theorem (`conway99/g8915/runs/wave31/FINDINGS.md`, §3.2) — with **ZERO
global `#L₂(3) = 0` assumption** (only local no-`L₂(3)` on `H ≅ g8[915]`:
`∀ w ∉ H, ¬ IsInducedL23 G (insert w H)`), **ZERO automorphism-group assumption**, **ZERO
floating point**, and **ZERO computer**:

1. **Local-no-`L₂(3)` unique `P`-edge collapse & `c₁ = c₂ = 0`**
   (`conway99_g8915_unique_p_edge_of_no_local_l23`,
   `conway99_g8915_p_cn_singletons_of_no_local_l23`):
   Upgrades the 4-line pure-integer collapse to strictly local no-`L₂(3)`:
   `dirEdgeCount G P P = 2` (unique `P`-edge `p* ~ q*`, `pGraphMask G H e ∈ uniquePEdgeMasks7`),
   `W₀ = 13 K₁` independent, `|N(w) ∩ P| = 2` for all `w ∈ W₀`, and
   `N(p*) ∩ N(q) ∩ (D₃ ∪ D₄) = ∅` for every `q ∈ P \ {p*}` (`c₁ = c₂ = 0`).
2. **Exact `S(p*) ↔ S(q*)` cross-edge lock (`conway99_g8915_sp_sq_pointwise_lock`,
   `conway99_g8915_sp_sq_cross_edge_lock`):**
   Setting `S(p) = N(p) ∩ (D₃ ∪ D₄)` (`|S(p*)| = |S(q*)| = 6`, disjoint),
   `S_sat(p*, q*) = {x ∈ S(p*) : h(x) ∈ N_H(q*)}`, `S_open(p*, q*) = S(p*) \ S_sat(p*, q*)`,
   `A = (N(p*) \ N(q*)) ∩ W₀`, and `B = (N(q*) \ N(p*)) ∩ W₀`:
   - Every `x ∈ S_sat(p*, q*)` saturates `μ = 2` with `q*` via `{h(x), p*}`, forcing
     `N(x) ∩ (B ∪ S(q*)) = ∅`;
   - Every `x ∈ S_open(p*, q*)` satisfies `|N(x) ∩ B| + |N(x) ∩ S(q*)| = 1`;
   - Every `w ∈ B` satisfies `|N(w) ∩ S_open(p*, q*)| = 1`;
   - Double-counting yields the exact lock
     **`e(S(p*), S(q*)) = e(S_open(p*, q*), S_open(q*, p*)) = |S_open(p*, q*)| − |B|`**.
3. **Exact evaluation across all `7` single-edge masks (`conway99_g8915_sp_sq_exact_by_mask`,
   `conway99_g8915_sp_sq_exact_three_canonical_masks`):**
   - **`mask 1`** (`j = 0`, `{0, 1} ~ {2, 5}`): `|S_open| = 4`, `|B| = 4` ⇒ **`e = 0`**;
   - **`mask 2` orbit** (`j ∈ {1, 2, 5, 6}`, `{2, 4, 32, 64}`): `|S_open| = 6`, `|B| = 5` ⇒ **`e = 1`**;
   - **`mask 8` orbit** (`j ∈ {3, 4}`, `{8, 16}`): `|S_open| = 6`, `|B| = 4` ⇒ **`e = 2`**.
4. **Unconditional zero-computer exclusion of ALL `45/48` `mask 1` `D₄` `K₂`-mates & saturation
   bijections (`conway99_g8915_mask1_no_sp_sq_edges`, `conway99_g8915_mask1_d4_k2_mate_exclusion`,
   `conway99_g8915_mask1_open_w0_perfect_matching`,
   `conway99_g8915_mask2_unique_cross_edge_saturation`,
   `conway99_g8915_mask8_two_cross_edges_saturation`):**
   - On `mask 1`, `e(S(p₀), S(p₅)) = 0` forbids ALL `36` cross-edges between `S(p₀)` and `S(p₅)`,
     immediately eliminating every `D₄` `K₂`-mate across all `4` core cells `{3, 4, 6, 7}` (all
     `15/16` branches per orbit = `45/48` across `mask1_orb{0,1,2}`), uniquely pinning the
     non-mate `3f_4f_6f_7f` configuration, and forcing exact `4 × 4` perfect matchings
     `S(p₀) ∩ D₄ ↔ B` and `S(p₅) ∩ D₄ ↔ A`.
   - On the `mask 2` orbit, the unique cross-edge `(x₀, y₀) ∈ S(p*) × S(q*)` forces all `25`
     remaining cross-edges `FALSE` and exact `5 × 5` perfect matchings
     `S(p*) \ {x₀} ↔ B` and `S(q*) \ {y₀} ↔ A`.
   - On the `mask 8` orbit, any two disjoint cross-edges (such as `C₄m_C₆m`) saturate `e = 2`,
     forcing all `16` remaining cross-edges `FALSE` and exact `4 × 4` perfect matchings.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section G8915Mask1Defs

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The `6`-vertex singleton neighborhood `S(p) = N(p) ∩ (D₃ ∪ D₄)` of `p ∈ P`. -/
def g8915S (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) (p : V) : Finset V :=
  G.neighborFinset p ∩ g8915D34 H e

/-- Saturated subset `S_sat(p, q) = {x ∈ S(p) : h(x) ∈ N_H(q)}` of `S(p)` relative to `q ∈ P`. -/
def g8915SSat (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) (p q : V) : Finset V :=
  (g8915S G H e p).filter fun x => ¬ Disjoint (attachSet e x) (attachSet e q)

/-- Open subset `S_open(p, q) = {x ∈ S(p) : h(x) ∉ N_H(q)}` of `S(p)` relative to `q ∈ P`. -/
def g8915SOpen (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) (p q : V) : Finset V :=
  (g8915S G H e p).filter fun x => Disjoint (attachSet e x) (attachSet e q)

/-- Exclusive `W₀`-neighborhood `(N(p) \ N(q)) ∩ W₀` (`A` for `(p*, q*)`, `B` for `(q*, p*)`). -/
def g8915W0Only (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) (p q : V) : Finset V :=
  (G.neighborFinset p ∩ attachClass H e ∅) \ (G.neighborFinset q ∩ attachClass H e ∅)

end G8915Mask1Defs

/-! ### Section 1: Local-No-`L₂(3)` Unique `P`-Edge Collapse & `c₁ = c₂ = 0` -/

section LocalNoL23UniquePEdge

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private def pair6Idx (k : Fin 6) : Finset (Fin 8) :=
  match k.val with
  | 0 => {0, 1}
  | 1 => {2, 5}
  | 2 => {0, 2}
  | 3 => {1, 2}
  | 4 => {0, 5}
  | _ => {1, 5}

private lemma pair6Idx_inj : Function.Injective pair6Idx := by
  intro a b h; revert a b h; decide

private lemma pair6Idx_card2 (k : Fin 6) : (pair6Idx k).card = 2 := by
  revert k; decide

private lemma pair6Idx_row_inter_sum (k : Fin 6) :
    ∑ j ∈ (Finset.univ : Finset (Fin 6)).erase k, (pair6Idx k ∩ pair6Idx j).card = 4 := by
  revert k; decide

private lemma card_attachSet_m1 {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) (w : V) :
    (attachSet e w).card = (G.neighborFinset w ∩ H).card := by
  refine Finset.card_bij (fun i _ => (e i).1) ?_
    (fun _ _ _ _ h => e.injective (Subtype.ext h)) ?_
  · intro i hi
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2, (e i).2⟩
  · intro x hx
    obtain ⟨hadj, hxH⟩ := Finset.mem_inter.mp hx
    exact ⟨e.symm ⟨x, hxH⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hadj⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨x, hxH⟩)⟩

private lemma cn_H_eq_attachSet_inter {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) (p q : V) :
    (G.neighborFinset p ∩ G.neighborFinset q ∩ H).card =
      (attachSet e p ∩ attachSet e q).card := by
  refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_
    (fun _ _ _ _ h => congrArg Subtype.val (e.symm.injective h)) ?_
  · intro x hx
    obtain ⟨h12, hxH⟩ := Finset.mem_inter.mp hx
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h12
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h2⟩⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hi
    exact ⟨(e i).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp h1).2,
       (SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp h2).2⟩,
      (e i).2⟩, e.symm_apply_apply i⟩

private lemma outer_cn_single_u_m1 (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) {x : V} (hx : x ∉ H) (u : Fin 8) :
    ((G.neighborFinset x \ H).filter fun v => u ∈ attachSet e v).card =
      (if u ∈ attachSet e x then 1 else 2) -
        (g8915.neighborFinset u ∩ attachSet e x).card := by
  have hEq_out : (G.neighborFinset x \ H).filter (fun v => u ∈ attachSet e v) =
      (G.neighborFinset x ∩ G.neighborFinset (e u).1) \ H := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, attachSet, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3.symm⟩, h2⟩,
           fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3.symm⟩⟩
  have hEq_in : (G.neighborFinset x ∩ G.neighborFinset (e u).1 ∩ H).card =
      (g8915.neighborFinset u ∩ attachSet e x).card := by
    refine Finset.card_bij (fun y hy => e.symm ⟨y, (Finset.mem_inter.mp hy).2⟩) ?_
      (fun _ _ _ _ h => congrArg Subtype.val (e.symm.injective h)) ?_
    · intro y hy
      obtain ⟨h12, hyH⟩ := Finset.mem_inter.mp hy
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h12
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset g8915 _ _).mpr
           (e.map_rel_iff.mp (by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h2)),
         Finset.mem_filter.mpr ⟨Finset.mem_univ _,
           by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h1⟩⟩
    · intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hk
      exact ⟨(e k).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp h2).2,
         (SimpleGraph.mem_neighborFinset G _ _).mpr
           (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g8915 _ _).mp h1))⟩,
        (e k).2⟩, e.symm_apply_apply k⟩
  have hsplit := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_left : G.neighborFinset x ∩ G.neighborFinset (e u).1 ∩ H ⊆
      G.neighborFinset x ∩ G.neighborFinset (e u).1)
  have hsdiff : (G.neighborFinset x ∩ G.neighborFinset (e u).1) \
      (G.neighborFinset x ∩ G.neighborFinset (e u).1 ∩ H) =
      (G.neighborFinset x ∩ G.neighborFinset (e u).1) \ H := by
    ext y; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [hsdiff, ← hEq_out, hEq_in] at hsplit
  have hxu_ne : x ≠ (e u).1 := fun h => hx (h ▸ (e u).2)
  by_cases hu : u ∈ attachSet e x
  · simp only [hu, ↓reduceIte]
    rw [hG.srg.adj_common (Finset.mem_filter.mp hu).2] at hsplit; omega
  · simp only [hu, ↓reduceIte]
    have hnadj : ¬ G.Adj x (e u).1 := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [hG.srg.nonadj_common hxu_ne hnadj] at hsplit; omega

private lemma dirEdgeCount_comm (A B : Finset V) :
    dirEdgeCount G A B = dirEdgeCount G B A := by
  have hr : ∀ X Y : Finset V,
      dirEdgeCount G X Y = ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then 1 else 0 := fun X Y => by
    unfold dirEdgeCount
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter]; congr 1; ext y
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]; exact and_comm
  rw [hr A B, hr B A, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by simp only [G.adj_comm x y]

private lemma pSet_eq_biUnion_m1 (hG : IsConway99 G)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    g8915PSet H e = Finset.univ.biUnion fun k : Fin 6 => attachClass H e (pair6Idx k) := by
  ext w
  simp only [g8915PSet, attachClass, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨hwOut, h2⟩
    have hvalid := (Finset.mem_filter.mp (g8915_attachSet_mem_valid20 hG e
      (Finset.mem_sdiff.mp hwOut).2)).2
    obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp h2
    have hpair : ∀ x y : Fin 8, x ≠ y →
        ((g8915.neighborFinset x ∩ g8915.neighborFinset y).card + 1 ≤
          if g8915.Adj x y then 1 else 2) → ∃ k : Fin 6, ({x, y} : Finset (Fin 8)) = pair6Idx k := by
      decide
    obtain ⟨k, hk⟩ := hpair a b hab (hvalid a (by rw [hEq]; simp) b (by rw [hEq]; simp) hab)
    exact ⟨k, hwOut, hEq.trans hk⟩
  · rintro ⟨k, hwOut, hk⟩
    exact ⟨hwOut, hk ▸ pair6Idx_card2 k⟩

private lemma pair6_card1_local (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H)) (k : Fin 6) :
    (attachClass H e (pair6Idx k)).card = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, c01, c02, c12, c05, c15, c25, _, _, _, _⟩ :=
    (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).2
  fin_cases k
  · exact c01
  · exact c25
  · exact c02
  · exact c12
  · exact c05
  · exact c15

private lemma pSet_card6_local (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H)) :
    (g8915PSet H e).card = 6 := by
  rw [pSet_eq_biUnion_m1 hG e, Finset.card_biUnion]
  · simp [pair6_card1_local hG e hNoLocalL23]
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun w h1 h2 => hne ?_
    exact pair6Idx_inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma w0_pdeg_local (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    {w : V} (hw : w ∈ attachClass H e ∅) :
    (G.neighborFinset w ∩ g8915PSet H e).card =
      2 + (G.neighborFinset w ∩ attachClass H e ∅).card := by
  have hwH : w ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
  have hwS : attachSet e w = ∅ := (Finset.mem_filter.mp hw).2
  have hle2 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).1
  have hN_disj : ∀ v ∈ G.neighborFinset w, v ∉ H := by
    intro v hv hvH
    have hu : e.symm ⟨v, hvH⟩ ∈ attachSet e w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hv⟩
    rw [hwS] at hu; exact Finset.notMem_empty _ hu
  have hsum16 : ∑ v ∈ G.neighborFinset w, (attachSet e v).card = 16 := by
    have h1 : ∀ v ∈ G.neighborFinset w,
        (attachSet e v).card = ∑ u : Fin 8, if G.Adj v (e u).1 then 1 else 0 := fun v _ => by
      rw [← Finset.card_filter]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hu2 : ∀ u : Fin 8, (∑ v ∈ G.neighborFinset w, if G.Adj v (e u).1 then 1 else 0) = 2 := by
      intro u
      rw [← Finset.card_filter]
      have hflt : (G.neighborFinset w).filter (fun v => G.Adj v (e u).1) =
          G.neighborFinset w ∩ G.neighborFinset (e u).1 := by
        ext v; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      rw [hflt]
      have hne : w ≠ (e u).1 := fun h => hwH (h ▸ (e u).2)
      have hnadj : ¬ G.Adj w (e u).1 := fun h => by
        have hm : u ∈ attachSet e w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hwS] at hm; exact Finset.notMem_empty _ hm
      exact hG.srg.nonadj_common hne hnadj
    rw [Finset.sum_congr rfl fun u _ => hu2 u]; simp
  have hpt : ∀ v ∈ G.neighborFinset w,
      (attachSet e v).card + (if (attachSet e v).card = 0 then 1 else 0) =
        1 + (if (attachSet e v).card = 2 then 1 else 0) := by
    intro v hv
    have h2 : (attachSet e v).card ≤ 2 := by
      rw [card_attachSet_m1 e v]; exact hle2 v (hN_disj v hv)
    interval_cases (attachSet e v).card <;> simp
  have hsum := Finset.sum_congr rfl hpt
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← Finset.card_filter] at hsum
  have hW0_eq : (G.neighborFinset w).filter (fun v => (attachSet e v).card = 0) =
      G.neighborFinset w ∩ attachClass H e ∅ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_inter, attachClass, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.card_eq_zero]
    exact ⟨fun ⟨hv, h0⟩ => ⟨hv, hN_disj v hv, h0⟩, fun ⟨hv, _, h0⟩ => ⟨hv, h0⟩⟩
  have hP_eq : (G.neighborFinset w).filter (fun v => (attachSet e v).card = 2) =
      G.neighborFinset w ∩ g8915PSet H e := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_inter, g8915PSet, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨hv, h2⟩ => ⟨hv, hN_disj v hv, h2⟩, fun ⟨hv, _, h2⟩ => ⟨hv, h2⟩⟩
  rw [hsum16, hW0_eq, hP_eq, hG.srg.deg w] at hsum
  omega

private lemma no_adj_of_shared_adj_rim_m1 (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) {a b : Fin 8} (hab : g8915.Adj a b)
    {p q : V} (hp : p ∈ attachClass H e {a, b}) (hqH : q ∉ H) (hqa : a ∈ attachSet e q) :
    ¬ G.Adj p q := by
  intro hpq
  have hpa : G.Adj p (e a).1 :=
    (Finset.mem_filter.mp (by rw [(Finset.mem_filter.mp hp).2]; simp : a ∈ attachSet e p)).2
  have hpb : G.Adj p (e b).1 :=
    (Finset.mem_filter.mp (by rw [(Finset.mem_filter.mp hp).2]; simp : b ∈ attachSet e p)).2
  have habG : G.Adj (e a).1 (e b).1 := e.map_rel_iff.mpr hab
  have hqa' : G.Adj q (e a).1 := (Finset.mem_filter.mp hqa).2
  have hq_ne_b : q ≠ (e b).1 := fun h => hqH (h ▸ (e b).2)
  have hsub2 : ({q, (e b).1} : Finset V) ⊆ G.neighborFinset p ∩ G.neighborFinset (e a).1 := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hpq,
         (SimpleGraph.mem_neighborFinset G _ _).mpr hqa'.symm⟩
    · exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hpb,
         (SimpleGraph.mem_neighborFinset G _ _).mpr habG⟩
  have hle := Finset.card_le_card hsub2
  rw [Finset.card_pair hq_ne_b, hG.srg.adj_common hpa] at hle
  omega

private lemma pBit_pGraphMask_m1 (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) (j : Fin 7) :
    pBit (pGraphMask G H e) j = pEdgeBit G H e j := by
  have hle : ∀ k : Fin 7, pEdgeBit G H e k ≤ 1 := fun k => by
    unfold pEdgeBit; split_ifs <;> omega
  set a0 := pEdgeBit G H e 0; set a1 := pEdgeBit G H e 1; set a2 := pEdgeBit G H e 2
  set a3 := pEdgeBit G H e 3; set a4 := pEdgeBit G H e 4; set a5 := pEdgeBit G H e 5
  set a6 := pEdgeBit G H e 6
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  have h4 := hle 4; have h5 := hle 5; have h6 := hle 6
  fin_cases j
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 2 ^ 0 % 2 = a0; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 2 ^ 1 % 2 = a1; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 2 ^ 2 % 2 = a2; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 2 ^ 3 % 2 = a3; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 2 ^ 4 % 2 = a4; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 2 ^ 5 % 2 = a5; omega
  · change (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5 + 64 * a6) / 2 ^ 6 % 2 = a6; omega

private lemma dirEdgeCount_pSet_self_local (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H)) :
    dirEdgeCount G (g8915PSet H e) (g8915PSet H e) = 2 * pEdgeCount (pGraphMask G H e) := by
  have hbi : ∀ (f : Fin 6 → Finset V),
      (∀ i j : Fin 6, i ≠ j → Disjoint (f i) (f j)) →
      dirEdgeCount G (Finset.univ.biUnion f) (Finset.univ.biUnion f) =
        ∑ i : Fin 6, ∑ j : Fin 6, dirEdgeCount G (f i) (f j) := by
    intro f hdisj
    unfold dirEdgeCount
    rw [Finset.sum_biUnion (fun i _ j _ hne => hdisj i j hne)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.inter_biUnion, Finset.card_biUnion]
    intro a _ b _ hne
    exact (hdisj a b hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hp_disj : ∀ i j : Fin 6, i ≠ j →
      Disjoint (attachClass H e (pair6Idx i)) (attachClass H e (pair6Idx j)) := fun i j hne =>
    Finset.disjoint_left.mpr fun w h1 h2 =>
      hne (pair6Idx_inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  have hdiag0 : ∀ i : Fin 6,
      dirEdgeCount G (attachClass H e (pair6Idx i)) (attachClass H e (pair6Idx i)) = 0 := by
    intro i
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (pair6_card1_local hG e hNoLocalL23 i)
    unfold dirEdgeCount
    rw [hx, Finset.sum_singleton]
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hy
    rw [Finset.mem_singleton] at h2; subst h2
    exact G.loopless.irrefl _ ((SimpleGraph.mem_neighborFinset G _ _).mp h1)
  have hle1 : ∀ i j : Fin 6,
      dirEdgeCount G (attachClass H e (pair6Idx i)) (attachClass H e (pair6Idx j)) ≤ 1 := by
    intro i j
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (pair6_card1_local hG e hNoLocalL23 i)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (pair6_card1_local hG e hNoLocalL23 j)
    unfold dirEdgeCount
    rw [hx, hy, Finset.sum_singleton]
    exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
  have hforb : ∀ (a b : Fin 8), g8915.Adj a b → ∀ S : Finset (Fin 8), a ∈ S →
      dirEdgeCount G (attachClass H e {a, b}) (attachClass H e S) = 0 := by
    intro a b hab S haS
    unfold dirEdgeCount
    refine Finset.sum_eq_zero fun p hp => Finset.card_eq_zero.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr fun q hq => ?_)
    obtain ⟨hpq, hqS⟩ := Finset.mem_inter.mp hq
    have hqH : q ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqS).1).2
    have hqa : a ∈ attachSet e q := by rw [(Finset.mem_filter.mp hqS).2]; exact haS
    exact no_adj_of_shared_adj_rim_m1 hG e hab hp hqH hqa ((SimpleGraph.mem_neighborFinset G _ _).mp hpq)
  have hpair_bit : ∀ j : Fin 7,
      dirEdgeCount G (attachClass H e (pEdgePair j).1) (attachClass H e (pEdgePair j).2) =
        pEdgeBit G H e j := by
    intro j
    have hle : dirEdgeCount G (attachClass H e (pEdgePair j).1) (attachClass H e (pEdgePair j).2) ≤ 1 := by
      fin_cases j
      · exact hle1 0 1
      · exact hle1 2 3
      · exact hle1 2 4
      · exact hle1 2 5
      · exact hle1 3 4
      · exact hle1 3 5
      · exact hle1 4 5
    unfold pEdgeBit
    split_ifs with h0
    · exact h0
    · omega
  have hsum6 : ∀ f : Fin 6 → ℕ, ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := fun f => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [add_assoc]
  have h01 : dirEdgeCount G (attachClass H e {0, 1}) (attachClass H e {2, 5}) = pEdgeBit G H e 0 :=
    hpair_bit 0
  have h23 : dirEdgeCount G (attachClass H e {0, 2}) (attachClass H e {1, 2}) = pEdgeBit G H e 1 :=
    hpair_bit 1
  have h24 : dirEdgeCount G (attachClass H e {0, 2}) (attachClass H e {0, 5}) = pEdgeBit G H e 2 :=
    hpair_bit 2
  have h25 : dirEdgeCount G (attachClass H e {0, 2}) (attachClass H e {1, 5}) = pEdgeBit G H e 3 :=
    hpair_bit 3
  have h34 : dirEdgeCount G (attachClass H e {1, 2}) (attachClass H e {0, 5}) = pEdgeBit G H e 4 :=
    hpair_bit 4
  have h35 : dirEdgeCount G (attachClass H e {1, 2}) (attachClass H e {1, 5}) = pEdgeBit G H e 5 :=
    hpair_bit 5
  have h45 : dirEdgeCount G (attachClass H e {0, 5}) (attachClass H e {1, 5}) = pEdgeBit G H e 6 :=
    hpair_bit 6
  have hf02 : dirEdgeCount G (attachClass H e {0, 1}) (attachClass H e {0, 2}) = 0 :=
    hforb 0 1 (by decide) {0, 2} (by decide)
  have hf03 : dirEdgeCount G (attachClass H e {0, 1}) (attachClass H e {1, 2}) = 0 := by
    rw [show ({0, 1} : Finset (Fin 8)) = {1, 0} by decide]
    exact hforb 1 0 (by decide) {1, 2} (by decide)
  have hf04 : dirEdgeCount G (attachClass H e {0, 1}) (attachClass H e {0, 5}) = 0 :=
    hforb 0 1 (by decide) {0, 5} (by decide)
  have hf05 : dirEdgeCount G (attachClass H e {0, 1}) (attachClass H e {1, 5}) = 0 := by
    rw [show ({0, 1} : Finset (Fin 8)) = {1, 0} by decide]
    exact hforb 1 0 (by decide) {1, 5} (by decide)
  have hf12 : dirEdgeCount G (attachClass H e {2, 5}) (attachClass H e {0, 2}) = 0 :=
    hforb 2 5 (by decide) {0, 2} (by decide)
  have hf13 : dirEdgeCount G (attachClass H e {2, 5}) (attachClass H e {1, 2}) = 0 :=
    hforb 2 5 (by decide) {1, 2} (by decide)
  have hf14 : dirEdgeCount G (attachClass H e {2, 5}) (attachClass H e {0, 5}) = 0 := by
    rw [show ({2, 5} : Finset (Fin 8)) = {5, 2} by decide]
    exact hforb 5 2 (by decide) {0, 5} (by decide)
  have hf15 : dirEdgeCount G (attachClass H e {2, 5}) (attachClass H e {1, 5}) = 0 := by
    rw [show ({2, 5} : Finset (Fin 8)) = {5, 2} by decide]
    exact hforb 5 2 (by decide) {1, 5} (by decide)
  rw [pSet_eq_biUnion_m1 hG e, hbi _ hp_disj, hsum6]
  simp_rw [hsum6]
  have hd0 := hdiag0 0; have hd1 := hdiag0 1; have hd2 := hdiag0 2
  have hd3 := hdiag0 3; have hd4 := hdiag0 4; have hd5 := hdiag0 5
  have hp0 : pair6Idx 0 = {0, 1} := rfl
  have hp1 : pair6Idx 1 = {2, 5} := rfl
  have hp2 : pair6Idx 2 = {0, 2} := rfl
  have hp3 : pair6Idx 3 = {1, 2} := rfl
  have hp4 : pair6Idx 4 = {0, 5} := rfl
  have hp5 : pair6Idx 5 = {1, 5} := rfl
  rw [hp0] at hd0; rw [hp1] at hd1; rw [hp2] at hd2
  rw [hp3] at hd3; rw [hp4] at hd4; rw [hp5] at hd5
  rw [hp0, hp1, hp2, hp3, hp4, hp5]
  rw [hd0, hd1, hd2, hd3, hd4, hd5,
      h01, dirEdgeCount_comm (attachClass H e {2, 5}) (attachClass H e {0, 1}), h01,
      h23, dirEdgeCount_comm (attachClass H e {1, 2}) (attachClass H e {0, 2}), h23,
      h24, dirEdgeCount_comm (attachClass H e {0, 5}) (attachClass H e {0, 2}), h24,
      h25, dirEdgeCount_comm (attachClass H e {1, 5}) (attachClass H e {0, 2}), h25,
      h34, dirEdgeCount_comm (attachClass H e {0, 5}) (attachClass H e {1, 2}), h34,
      h35, dirEdgeCount_comm (attachClass H e {1, 5}) (attachClass H e {1, 2}), h35,
      h45, dirEdgeCount_comm (attachClass H e {1, 5}) (attachClass H e {0, 5}), h45,
      hf02, dirEdgeCount_comm (attachClass H e {0, 2}) (attachClass H e {0, 1}), hf02,
      hf03, dirEdgeCount_comm (attachClass H e {1, 2}) (attachClass H e {0, 1}), hf03,
      hf04, dirEdgeCount_comm (attachClass H e {0, 5}) (attachClass H e {0, 1}), hf04,
      hf05, dirEdgeCount_comm (attachClass H e {1, 5}) (attachClass H e {0, 1}), hf05,
      hf12, dirEdgeCount_comm (attachClass H e {0, 2}) (attachClass H e {2, 5}), hf12,
      hf13, dirEdgeCount_comm (attachClass H e {1, 2}) (attachClass H e {2, 5}), hf13,
      hf14, dirEdgeCount_comm (attachClass H e {0, 5}) (attachClass H e {2, 5}), hf14,
      hf15, dirEdgeCount_comm (attachClass H e {1, 5}) (attachClass H e {2, 5}), hf15]
  unfold pEdgeCount
  rw [pBit_pGraphMask_m1 H e 0, pBit_pGraphMask_m1 H e 1, pBit_pGraphMask_m1 H e 2,
      pBit_pGraphMask_m1 H e 3, pBit_pGraphMask_m1 H e 4, pBit_pGraphMask_m1 H e 5,
      pBit_pGraphMask_m1 H e 6]
  omega

/-- **Local-No-`L₂(3)` Unique `P`-Edge & `W₀ = 13 K₁` Collapse
(`conway99_g8915_unique_p_edge_of_no_local_l23`):**
Under local no-`L₂(3)` alone (NO global `#L₂(3) = 0`, NO symmetry assumption, ZERO FP):
1. `dirEdgeCount G P P = 2` and `pEdgeCount (pGraphMask G H e) = 1`,
2. `pGraphMask G H e ∈ uniquePEdgeMasks7`,
3. `dirEdgeCount G W₀ W₀ = 0` (`W₀` is an independent `13`-set),
4. Every `w ∈ W₀` has exact degree `2` in `P`, and
5. `P` contains a unique unordered edge `{p*, q*}`. -/
theorem conway99_g8915_unique_p_edge_of_no_local_l23 (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H)) :
    let W0 := attachClass H e ∅
    let P := g8915PSet H e
    dirEdgeCount G P P = 2 ∧
    pEdgeCount (pGraphMask G H e) = 1 ∧
    pGraphMask G H e ∈ uniquePEdgeMasks7 ∧
    dirEdgeCount G W0 W0 = 0 ∧
    (∀ x ∈ W0, ∀ y ∈ W0, ¬ G.Adj x y) ∧
    (∀ w ∈ W0, (G.neighborFinset w ∩ P).card = 2) ∧
    ∃ p ∈ P, ∃ q ∈ P, G.Adj p q ∧
      ∀ x ∈ P, ∀ y ∈ P, G.Adj x y ↔ (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
  let W0 := attachClass H e ∅
  let P := g8915PSet H e
  have hP1 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).2
  have hW0_card : W0.card = 13 := hP1.1
  have hP_card : P.card = 6 := pSet_card6_local hG e hNoLocalL23
  have hdirP : dirEdgeCount G P P = 2 * pEdgeCount (pGraphMask G H e) :=
    dirEdgeCount_pSet_self_local hG e hNoLocalL23
  -- Balance `E(W₀, P) = E(P, W₀)` gives `dirEdgeCount G W₀ W₀ + 2 = dirEdgeCount G P P`
  have hW0P : dirEdgeCount G W0 P = 26 + dirEdgeCount G W0 W0 := by
    unfold dirEdgeCount
    have hpt : ∀ w ∈ W0, (G.neighborFinset w ∩ P).card = 2 + (G.neighborFinset w ∩ W0).card :=
      fun w hw => w0_pdeg_local hG e hNoLocalL23 hw
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hW0_card]
  have hPW0 : dirEdgeCount G P W0 = 24 + dirEdgeCount G P P := by
    unfold dirEdgeCount
    have hpt : ∀ p ∈ P, (G.neighborFinset p ∩ W0).card = 4 + (G.neighborFinset p ∩ P).card :=
      fun p hp => conway99_g8915_p_w0_deg_of_no_local_l23 hG e hNoLocalL23 hp
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hP_card]
  have hW0_dir : dirEdgeCount G W0 W0 + 2 = 2 * pEdgeCount (pGraphMask G H e) := by
    have heq : dirEdgeCount G W0 P = dirEdgeCount G P W0 := dirEdgeCount_comm W0 P
    omega
  -- 4-line Cauchy–Schwarz double count on `P` and `W₀`
  have hLHS : ∑ w ∈ W0, (G.neighborFinset w ∩ P).card * ((G.neighborFinset w ∩ P).card - 1) =
      18 + 8 * pEdgeCount (pGraphMask G H e) +
      ∑ w ∈ W0, (G.neighborFinset w ∩ W0).card * ((G.neighborFinset w ∩ W0).card - 1) := by
    have hpt : ∀ w ∈ W0,
        (G.neighborFinset w ∩ P).card * ((G.neighborFinset w ∩ P).card - 1) =
        2 + 4 * (G.neighborFinset w ∩ W0).card +
          (G.neighborFinset w ∩ W0).card * ((G.neighborFinset w ∩ W0).card - 1) := by
      intro w hw
      rw [w0_pdeg_local hG e hNoLocalL23 hw]
      set d := (G.neighborFinset w ∩ W0).card
      cases d with
      | zero => simp
      | succ k =>
        have h1 : 2 + (k + 1) - 1 = k + 2 := by omega
        have h2 : k + 1 - 1 = k := by omega
        rw [h1, h2]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, hW0_card, ← Finset.mul_sum]
    change 13 * 2 + 4 * dirEdgeCount G W0 W0 + _ = _
    omega
  have hswap : ∑ w ∈ W0, (G.neighborFinset w ∩ P).card * ((G.neighborFinset w ∩ P).card - 1) =
      ∑ p ∈ P, ∑ q ∈ P.erase p, (G.neighborFinset p ∩ G.neighborFinset q ∩ W0).card := by
    have hL : ∀ w ∈ W0,
        (G.neighborFinset w ∩ P).card * ((G.neighborFinset w ∩ P).card - 1) =
        ∑ p ∈ P, ∑ q ∈ P.erase p, if G.Adj p w ∧ G.Adj q w then 1 else 0 := by
      intro w _
      have hinner : ∀ p ∈ P,
          (∑ q ∈ P.erase p, if G.Adj p w ∧ G.Adj q w then 1 else 0) =
          if p ∈ G.neighborFinset w ∩ P then ((G.neighborFinset w ∩ P).card - 1) else 0 := by
        intro p hp
        by_cases hpw : G.Adj p w
        · have hpN : p ∈ G.neighborFinset w ∩ P :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hpw.symm, hp⟩
          simp only [hpw, hpN, true_and, ↓reduceIte, ← Finset.card_filter]
          have hflt : (P.erase p).filter (fun q => G.Adj q w) = (G.neighborFinset w ∩ P).erase p := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter,
              SimpleGraph.mem_neighborFinset, G.adj_comm]
            tauto
          rw [hflt, Finset.card_erase_of_mem hpN]
        · have hpN : p ∉ G.neighborFinset w ∩ P := fun h =>
            hpw ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp h).1).symm
          simp [hpw, hpN]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hflt : P.filter (fun p => p ∈ G.neighborFinset w ∩ P) = G.neighborFinset w ∩ P := by
        ext p; simp
      rw [hflt]
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    tauto
  have hpair_le : ∀ p ∈ P, ∀ q ∈ P.erase p,
      (G.neighborFinset p ∩ G.neighborFinset q ∩ W0).card +
        (attachSet e p ∩ attachSet e q).card +
        (if G.Adj p q then 1 else 0) ≤ 2 := by
    intro p _ q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hdisj : Disjoint (G.neighborFinset p ∩ G.neighborFinset q ∩ W0)
        (G.neighborFinset p ∩ G.neighborFinset q ∩ H) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hw1).2).1).2
          (Finset.mem_inter.mp hw2).2
    have hsub : (G.neighborFinset p ∩ G.neighborFinset q ∩ W0) ∪
        (G.neighborFinset p ∩ G.neighborFinset q ∩ H) ⊆
        G.neighborFinset p ∩ G.neighborFinset q :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, cn_H_eq_attachSet_inter e p q] at hle
    by_cases hadj : G.Adj p q
    · simp only [hadj, ↓reduceIte]; rw [hG.srg.adj_common hadj] at hle; omega
    · simp only [hadj, ↓reduceIte]; rw [hG.srg.nonadj_common hqp.symm hadj] at hle; omega
  have hsum_le60 :
      (∑ p ∈ P, ∑ q ∈ P.erase p, (G.neighborFinset p ∩ G.neighborFinset q ∩ W0).card) +
      (∑ p ∈ P, ∑ q ∈ P.erase p, (attachSet e p ∩ attachSet e q).card) +
      (∑ p ∈ P, ∑ q ∈ P.erase p, if G.Adj p q then 1 else 0) ≤ 60 := by
    have h1 : ∑ p ∈ P, ∑ q ∈ P.erase p,
        ((G.neighborFinset p ∩ G.neighborFinset q ∩ W0).card +
          (attachSet e p ∩ attachSet e q).card +
          (if G.Adj p q then 1 else 0)) ≤
        ∑ p ∈ P, ∑ _q ∈ P.erase p, 2 :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair_le p hp q hq
    simp only [Finset.sum_add_distrib] at h1
    have h60 : ∑ p ∈ P, ∑ _q ∈ P.erase p, 2 = 60 := by
      have hrow : ∀ p ∈ P, ∑ _q ∈ P.erase p, 2 = 10 := fun p hp => by
        rw [Finset.sum_const, Finset.card_erase_of_mem hp, smul_eq_mul, hP_card]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, hP_card]
    omega
  have hsum_H24 : ∑ p ∈ P, ∑ q ∈ P.erase p, (attachSet e p ∩ attachSet e q).card = 24 := by
    let rep : Fin 6 → V := fun k => (Finset.card_eq_one.mp (pair6_card1_local hG e hNoLocalL23 k)).choose
    have hrep_eq : ∀ k : Fin 6, attachClass H e (pair6Idx k) = {rep k} := fun k =>
      (Finset.card_eq_one.mp (pair6_card1_local hG e hNoLocalL23 k)).choose_spec
    have hrep_att : ∀ k : Fin 6, attachSet e (rep k) = pair6Idx k := fun k =>
      (Finset.mem_filter.mp (by rw [hrep_eq k]; simp : rep k ∈ attachClass H e (pair6Idx k))).2
    have hrep_mem : ∀ k : Fin 6, rep k ∈ P := fun k => by
      have hm : rep k ∈ attachClass H e (pair6Idx k) := by rw [hrep_eq k]; simp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (hrep_att k).symm ▸ pair6Idx_card2 k⟩
    have hrep_inj : Function.Injective rep := fun k₁ k₂ h =>
      pair6Idx_inj (by rw [← hrep_att k₁, ← hrep_att k₂, h])
    have hP_img : P = Finset.univ.image rep := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hrep_mem k
      · rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_fin]
        exact hP_card.le
    rw [hP_img, Finset.sum_image (fun _ _ _ _ h => hrep_inj h)]
    have hrow : ∀ k : Fin 6,
        ∑ q ∈ (Finset.univ.image rep).erase (rep k), (attachSet e (rep k) ∩ attachSet e q).card = 4 := by
      intro k
      have her : (Finset.univ.image rep).erase (rep k) =
          ((Finset.univ : Finset (Fin 6)).erase k).image rep := by
        ext x; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
        exact ⟨fun ⟨hne, j, h⟩ => ⟨j, fun hjk => hne (by rw [← h, hjk]), h⟩,
               fun ⟨j, hjk, h⟩ => ⟨by rw [← h]; exact hrep_inj.ne hjk, j, h⟩⟩
      rw [her, Finset.sum_image (fun _ _ _ _ h => hrep_inj h)]
      rw [Finset.sum_congr rfl fun j _ => by rw [hrep_att k, hrep_att j]]
      exact pair6Idx_row_inter_sum k
    rw [Finset.sum_congr rfl fun k _ => hrow k]; simp
  have hsum_adj : ∑ p ∈ P, ∑ q ∈ P.erase p, (if G.Adj p q then 1 else 0) =
      2 * pEdgeCount (pGraphMask G H e) := by
    rw [← hdirP]
    unfold dirEdgeCount
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨⟨_, hqP⟩, hadj⟩ => ⟨hadj, hqP⟩,
           fun ⟨hadj, hqP⟩ => ⟨⟨(G.ne_of_adj hadj).symm, hqP⟩, hadj⟩⟩
  have hep1 : pEdgeCount (pGraphMask G H e) = 1 := by omega
  have hdir2 : dirEdgeCount G P P = 2 := by rw [hdirP, hep1]
  have hmask7 : pGraphMask G H e ∈ uniquePEdgeMasks7 := by
    rw [← pGraph_unique_edge_masks_counts.1]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hep1⟩
  have hW0_zero : dirEdgeCount G W0 W0 = 0 := by omega
  have hW0_indep : ∀ x ∈ W0, ∀ y ∈ W0, ¬ G.Adj x y := by
    intro x hx y hy hadj
    have hpos : 0 < (G.neighborFinset x ∩ W0).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hy⟩⟩
    have hle : (G.neighborFinset x ∩ W0).card ≤ dirEdgeCount G W0 W0 :=
      Finset.single_le_sum (f := fun z => (G.neighborFinset z ∩ W0).card)
        (fun _ _ => Nat.zero_le _) hx
    omega
  have hW0_p2 : ∀ w ∈ W0, (G.neighborFinset w ∩ P).card = 2 := by
    intro w hw
    have h0 : (G.neighborFinset w ∩ W0).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
        hW0_indep w hw y (Finset.mem_inter.mp hy).2
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hy).1))
    dsimp only [W0, P] at h0 ⊢
    rw [w0_pdeg_local hG e hNoLocalL23 hw, h0]
  -- Extract the unique edge `{p, q}` of `P` from `dirEdgeCount G P P = 2`
  have hex_edge : ∃ p ∈ P, ∃ q ∈ P, G.Adj p q ∧
      ∀ x ∈ P, ∀ y ∈ P, G.Adj x y ↔ (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
    have hposP : 0 < ∑ p ∈ P, (G.neighborFinset p ∩ P).card := by
      change 0 < dirEdgeCount G P P; omega
    obtain ⟨p, hpP, hp_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hposP)
    obtain ⟨q, hqN⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hp_pos)
    obtain ⟨hpq, hqP⟩ := Finset.mem_inter.mp hqN
    have hpq' : G.Adj p q := (SimpleGraph.mem_neighborFinset G _ _).mp hpq
    have hpq_ne : p ≠ q := G.ne_of_adj hpq'
    have hE_card : ((P ×ˢ P).filter fun r => G.Adj r.1 r.2).card = 2 := by
      have hfib : ((P ×ˢ P).filter fun r => G.Adj r.1 r.2).card = dirEdgeCount G P P := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := P) (fun r hr =>
          (Finset.mem_product.mp (Finset.mem_filter.mp hr).1).1)]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hbi : ((P ×ˢ P).filter fun r => G.Adj r.1 r.2).filter (fun r => r.1 = x) =
            (G.neighborFinset x ∩ P).image (fun y => (x, y)) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_inter,
            SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨_, hb⟩, hab⟩, rfl⟩
            exact ⟨b, ⟨hab, hb⟩, rfl, rfl⟩
          · rintro ⟨y, ⟨hxy, hy⟩, rfl, rfl⟩
            exact ⟨⟨⟨hx, hy⟩, hxy⟩, rfl⟩
        rw [hbi, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      rw [hfib, hdir2]
    have hsub2 : ({(p, q), (q, p)} : Finset (V × V)) ⊆ (P ×ˢ P).filter (fun r => G.Adj r.1 r.2) := by
      intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpP, hqP⟩, hpq'⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqP, hpP⟩, hpq'.symm⟩
    have hne_pair : (p, q) ≠ (q, p) := fun h => hpq_ne (Prod.mk.inj h).1
    have hEq2 : (P ×ˢ P).filter (fun r => G.Adj r.1 r.2) = {(p, q), (q, p)} :=
      (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hne_pair, hE_card])).symm
    refine ⟨p, hpP, q, hqP, hpq', fun x hx y hy => ?_⟩
    have hmem : (x, y) ∈ (P ×ˢ P).filter (fun r => G.Adj r.1 r.2) ↔
        (x, y) ∈ ({(p, q), (q, p)} : Finset (V × V)) := by rw [hEq2]
    simpa only [Finset.mem_filter, Finset.mem_product, hx, hy, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] using hmem
  exact ⟨hdir2, hep1, hmask7, hW0_zero, hW0_indep, hW0_p2, hex_edge⟩

/-- **Local-No-`L₂(3)` Exact `P` Common-Neighbor Law in `D₃ ∪ D₄` (`c₁ = c₂ = 0`):**
Under local no-`L₂(3)` alone (NO global `#L₂(3) = 0`), for every `p ∈ P = g8915PSet H e`:
1. `∑_{q ∈ P \ {p}} |N(p) ∩ N(q) ∩ (D₃ ∪ D₄)| = 2 − 2 deg_P(p)`, and
2. For each endpoint `p` of the unique edge of `P` (`deg_P(p) = 1`), `p` shares **ZERO** common
   neighbors with EVERY other `q ∈ P \ {p}` across all `72` singletons `D₃ ∪ D₄`. -/
theorem conway99_g8915_p_cn_singletons_of_no_local_l23 (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    {p : V} (hp : p ∈ g8915PSet H e) :
    (∑ q ∈ (g8915PSet H e).erase p,
      (G.neighborFinset p ∩ G.neighborFinset q ∩ g8915D34 H e).card) =
      2 - 2 * (G.neighborFinset p ∩ g8915PSet H e).card ∧
    ((G.neighborFinset p ∩ g8915PSet H e).card = 1 →
      ∀ q ∈ g8915PSet H e, q ≠ p →
        G.neighborFinset p ∩ G.neighborFinset q ∩ g8915D34 H e = ∅) := by
  let W0 := attachClass H e ∅
  let P := g8915PSet H e
  let D34 := g8915D34 H e
  have hle2 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).1
  obtain ⟨hdir2, _, _, _, _, hW0_p2, _⟩ := conway99_g8915_unique_p_edge_of_no_local_l23 hG e hNoLocalL23
  have hP_card : P.card = 6 := pSet_card6_local hG e hNoLocalL23
  have hpart : ∀ q ∈ P.erase p,
      (G.neighborFinset p ∩ G.neighborFinset q).card =
        (G.neighborFinset p ∩ G.neighborFinset q ∩ H).card +
        (G.neighborFinset p ∩ G.neighborFinset q ∩ W0).card +
        (G.neighborFinset p ∩ G.neighborFinset q ∩ D34).card +
        (G.neighborFinset p ∩ G.neighborFinset q ∩ P).card := by
    intro q _
    set I := G.neighborFinset p ∩ G.neighborFinset q
    have hcov : I = (I ∩ H) ∪ (I ∩ W0) ∪ (I ∩ D34) ∪ (I ∩ P) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, W0, D34, P, attachClass, g8915D34, g8915PSet,
        Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, ← Finset.card_eq_zero]
      constructor
      · intro hvI
        by_cases hvH : v ∈ H
        · exact Or.inl (Or.inl (Or.inl ⟨hvI, hvH⟩))
        · have h2 : (attachSet e v).card ≤ 2 := by
            rw [card_attachSet_m1 e v]; exact hle2 v hvH
          interval_cases hc : (attachSet e v).card
          · exact Or.inl (Or.inl (Or.inr ⟨hvI, hvH, rfl⟩))
          · exact Or.inl (Or.inr ⟨hvI, hvH, rfl⟩)
          · exact Or.inr ⟨hvI, hvH, rfl⟩
      · rintro (((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    have hd_HW : Disjoint (I ∩ H) (I ∩ W0) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).1).2 (Finset.mem_inter.mp h1).2
    have hd_HD : Disjoint (I ∩ H) (I ∩ D34) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).1).2 (Finset.mem_inter.mp h1).2
    have hd_HP : Disjoint (I ∩ H) (I ∩ P) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).1).2 (Finset.mem_inter.mp h1).2
    have hd_WD : Disjoint (I ∩ W0) (I ∩ D34) := Finset.disjoint_left.mpr fun v h1 h2 => by
      have h0 : attachSet e v = ∅ := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have h1' : (attachSet e v).card = 1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      rw [h0] at h1'; simp at h1'
    have hd_WP : Disjoint (I ∩ W0) (I ∩ P) := Finset.disjoint_left.mpr fun v h1 h2 => by
      have h0 : attachSet e v = ∅ := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have h2' : (attachSet e v).card = 2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      rw [h0] at h2'; simp at h2'
    have hd_DP : Disjoint (I ∩ D34) (I ∩ P) := Finset.disjoint_left.mpr fun v h1 h2 => by
      have h1' : (attachSet e v).card = 1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have h2' : (attachSet e v).card = 2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      omega
    conv_lhs => rw [hcov]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hd_HP, hd_WP⟩, hd_DP⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_HD, hd_WD⟩),
        Finset.card_union_of_disjoint hd_HW]
  have htot : ∑ q ∈ P.erase p, (G.neighborFinset p ∩ G.neighborFinset q).card +
      (G.neighborFinset p ∩ P).card = 10 := by
    have hpt : ∀ q ∈ P.erase p,
        (G.neighborFinset p ∩ G.neighborFinset q).card + (if G.Adj p q then 1 else 0) = 2 := by
      intro q hq
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      by_cases hadj : G.Adj p q
      · simp only [hadj, ↓reduceIte]; rw [hG.srg.adj_common hadj]
      · simp only [hadj, ↓reduceIte]; rw [hG.srg.nonadj_common hqp.symm hadj]
    have hsum := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hp, smul_eq_mul,
      hP_card, ← Finset.card_filter] at hsum
    have hflt : (P.erase p).filter (fun q => G.Adj p q) = G.neighborFinset p ∩ P := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨⟨_, hqP⟩, hadj⟩ => ⟨hadj, hqP⟩,
             fun ⟨hadj, hqP⟩ => ⟨⟨(G.ne_of_adj hadj).symm, hqP⟩, hadj⟩⟩
    rw [hflt] at hsum; exact hsum
  have hH_sum : ∑ q ∈ P.erase p, (G.neighborFinset p ∩ G.neighborFinset q ∩ H).card = 4 := by
    let rep : Fin 6 → V := fun k => (Finset.card_eq_one.mp (pair6_card1_local hG e hNoLocalL23 k)).choose
    have hrep_eq : ∀ k : Fin 6, attachClass H e (pair6Idx k) = {rep k} := fun k =>
      (Finset.card_eq_one.mp (pair6_card1_local hG e hNoLocalL23 k)).choose_spec
    have hrep_att : ∀ k : Fin 6, attachSet e (rep k) = pair6Idx k := fun k =>
      (Finset.mem_filter.mp (by rw [hrep_eq k]; simp : rep k ∈ attachClass H e (pair6Idx k))).2
    have hrep_mem : ∀ k : Fin 6, rep k ∈ P := fun k => by
      have hm : rep k ∈ attachClass H e (pair6Idx k) := by rw [hrep_eq k]; simp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (hrep_att k).symm ▸ pair6Idx_card2 k⟩
    have hrep_inj : Function.Injective rep := fun k₁ k₂ h =>
      pair6Idx_inj (by rw [← hrep_att k₁, ← hrep_att k₂, h])
    have hP_img : P = Finset.univ.image rep := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hrep_mem k
      · rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_fin]
        exact hP_card.le
    have hp_img : p ∈ Finset.univ.image rep := by rw [← hP_img]; exact hp
    obtain ⟨kp, _, hkp⟩ := Finset.mem_image.mp hp_img
    have her : P.erase p = ((Finset.univ : Finset (Fin 6)).erase kp).image rep := by
      rw [hP_img, ← hkp]; ext x
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
      exact ⟨fun ⟨hne, j, h⟩ => ⟨j, fun hjk => hne (by rw [← h, hjk]), h⟩,
             fun ⟨j, hjk, h⟩ => ⟨by rw [← h]; exact hrep_inj.ne hjk, j, h⟩⟩
    rw [her, Finset.sum_image (fun _ _ _ _ h => hrep_inj h)]
    rw [Finset.sum_congr rfl fun j _ => by rw [cn_H_eq_attachSet_inter e, ← hkp, hrep_att kp, hrep_att j]]
    exact pair6Idx_row_inter_sum kp
  have hP_sum : ∑ q ∈ P.erase p, (G.neighborFinset p ∩ G.neighborFinset q ∩ P).card = 0 := by
    refine Finset.sum_eq_zero fun q hq => Finset.card_eq_zero.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr fun r hr => ?_)
    obtain ⟨h12, hrP⟩ := Finset.mem_inter.mp hr
    obtain ⟨hpr, hqr⟩ := Finset.mem_inter.mp h12
    have hpr' : G.Adj p r := (SimpleGraph.mem_neighborFinset G _ _).mp hpr
    have hqr' : G.Adj q r := (SimpleGraph.mem_neighborFinset G _ _).mp hqr
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hqP : q ∈ P := (Finset.mem_erase.mp hq).2
    have hpr_ne : p ≠ r := G.ne_of_adj hpr'
    have hqr_ne : q ≠ r := G.ne_of_adj hqr'
    have h3sub : ({p, q, r} : Finset V) ⊆ P := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hge4 : 4 ≤ dirEdgeCount G P P := by
      have hp1 : 1 ≤ (G.neighborFinset p ∩ P).card :=
        Finset.card_pos.mpr ⟨r, Finset.mem_inter.mpr ⟨hpr, hrP⟩⟩
      have hq1 : 1 ≤ (G.neighborFinset q ∩ P).card :=
        Finset.card_pos.mpr ⟨r, Finset.mem_inter.mpr ⟨hqr, hrP⟩⟩
      have hr2 : 2 ≤ (G.neighborFinset r ∩ P).card := by
        have hsub2 : ({p, q} : Finset V) ⊆ G.neighborFinset r ∩ P := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hpr'.symm, hp⟩
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hqr'.symm, hqP⟩
        have := Finset.card_le_card hsub2
        rwa [Finset.card_pair hqp.symm] at this
      have hsum_le : ∑ x ∈ ({p, q, r} : Finset V), (G.neighborFinset x ∩ P).card ≤
          dirEdgeCount G P P := Finset.sum_le_sum_of_subset h3sub
      have hnot_p : p ∉ ({q, r} : Finset V) := by simp [hqp.symm, hpr_ne]
      have hnot_q : q ∉ ({r} : Finset V) := by simp [hqr_ne]
      rw [Finset.sum_insert hnot_p, Finset.sum_insert hnot_q, Finset.sum_singleton] at hsum_le
      omega
    change 4 ≤ dirEdgeCount G (g8915PSet H e) (g8915PSet H e) at hge4
    omega
  have hW0_sum : ∑ q ∈ P.erase p, (G.neighborFinset p ∩ G.neighborFinset q ∩ W0).card =
      (G.neighborFinset p ∩ W0).card := by
    have hsw : ∑ q ∈ P.erase p, (G.neighborFinset p ∩ G.neighborFinset q ∩ W0).card =
        ∑ w ∈ G.neighborFinset p ∩ W0, ((G.neighborFinset w ∩ P).card - 1) := by
      have h1 : ∀ q ∈ P.erase p,
          (G.neighborFinset p ∩ G.neighborFinset q ∩ W0).card =
            ∑ w ∈ G.neighborFinset p ∩ W0, if G.Adj w q then 1 else 0 := fun q _ => by
        rw [← Finset.card_filter]
        congr 1; ext w
        simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset, G.adj_comm]
        tauto
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← Finset.card_filter]
      have hpw : p ∈ G.neighborFinset w ∩ P :=
        Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
             ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1).symm, hp⟩
      have hflt : (P.erase p).filter (fun q => G.Adj w q) = (G.neighborFinset w ∩ P).erase p := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter,
          SimpleGraph.mem_neighborFinset]
        tauto
      rw [hflt, Finset.card_erase_of_mem hpw]
    rw [hsw]
    have hones : ∀ w ∈ G.neighborFinset p ∩ W0, (G.neighborFinset w ∩ P).card - 1 = 1 := fun w hw => by
      rw [hW0_p2 w (Finset.mem_inter.mp hw).2]
    rw [Finset.sum_congr rfl hones]; simp
  have hp_w0_deg : (G.neighborFinset p ∩ W0).card = 4 + (G.neighborFinset p ∩ P).card :=
    conway99_g8915_p_w0_deg_of_no_local_l23 hG e hNoLocalL23 hp
  have hsum_part := Finset.sum_congr rfl hpart
  simp only [Finset.sum_add_distrib] at hsum_part
  rw [hH_sum, hW0_sum, hP_sum, hp_w0_deg] at hsum_part
  have hmain : (∑ q ∈ P.erase p, (G.neighborFinset p ∩ G.neighborFinset q ∩ D34).card) =
      2 - 2 * (G.neighborFinset p ∩ P).card := by omega
  refine ⟨hmain, ?_⟩
  intro hdeg1 q hqP hqp
  rw [hdeg1] at hmain
  have h0 : (G.neighborFinset p ∩ G.neighborFinset q ∩ D34).card = 0 := by
    have hle : (G.neighborFinset p ∩ G.neighborFinset q ∩ D34).card ≤
        ∑ r ∈ P.erase p, (G.neighborFinset p ∩ G.neighborFinset r ∩ D34).card :=
      Finset.single_le_sum (f := fun r => (G.neighborFinset p ∩ G.neighborFinset r ∩ D34).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hqp, hqP⟩)
    omega
  exact Finset.card_eq_zero.mp h0

end LocalNoL23UniquePEdge

/-! ### Section 2: Master 6-Line Pure-SRG Double-Counting Lock (`S(p*) ↔ S(q*)`) -/

section SpSqDoubleCounting

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma unique_p_edge_nbhdP (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    {p q : V} (hp : p ∈ g8915PSet H e) (hq : q ∈ g8915PSet H e) (hpq : G.Adj p q) :
    G.neighborFinset p ∩ g8915PSet H e = {q} ∧
    G.neighborFinset q ∩ g8915PSet H e = {p} := by
  obtain ⟨_, _, _, _, _, _, p₀, hp₀, q₀, hq₀, hp₀q₀, huniq⟩ :=
    conway99_g8915_unique_p_edge_of_no_local_l23 hG e hNoLocalL23
  have hcase := (huniq p hp q hq).mp hpq
  constructor
  · ext r; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hpr, hrP⟩
      have hr := (huniq p hp r hrP).mp hpr
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hr with ⟨_, rfl⟩ | ⟨heq, _⟩
        · rfl
        · exact (G.ne_of_adj hp₀q₀ heq).elim
      · rcases hr with ⟨heq, _⟩ | ⟨_, rfl⟩
        · exact (G.ne_of_adj hp₀q₀ heq.symm).elim
        · rfl
    · rintro rfl; exact ⟨hpq, hq⟩
  · ext r; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hqr, hrP⟩
      have hr := (huniq q hq r hrP).mp hqr
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hr with ⟨heq, _⟩ | ⟨_, rfl⟩
        · exact (G.ne_of_adj hp₀q₀ heq.symm).elim
        · rfl
      · rcases hr with ⟨_, rfl⟩ | ⟨heq, _⟩
        · rfl
        · exact (G.ne_of_adj hp₀q₀ heq).elim
    · rintro rfl; exact ⟨hpq.symm, hp⟩

/-- **Pointwise `S(p*) ↔ S(q*)` Structural Lock (`conway99_g8915_sp_sq_pointwise_lock`):**
For the unique `P`-edge `p ~ q` (`p, q ∈ g8915PSet H e`, `G.Adj p q`) under local no-`L₂(3)`:
1. `|S(p)| = 6`, `|S(q)| = 6`, and `Disjoint (S p) (S q)`.
2. `|B| = 4 + |attachSet e p ∩ attachSet e q|` (where `B = (N(q) \ N(p)) ∩ W₀`), and identically
   `|A| = 4 + |attachSet e p ∩ attachSet e q|` (where `A = (N(p) \ N(q)) ∩ W₀`).
3. Every `x ∈ S_sat(p, q)` satisfies `N(x) ∩ B = ∅` and `N(x) ∩ S(q) = ∅`.
4. Every `x ∈ S_open(p, q)` satisfies `|N(x) ∩ B| + |N(x) ∩ S(q)| = 1`.
5. Every `w ∈ B` satisfies `|N(w) ∩ S_open(p, q)| = 1` (with `N(w) ∩ S(p) = N(w) ∩ S_open(p, q)`). -/
theorem conway99_g8915_sp_sq_pointwise_lock (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    {p q : V} (hp : p ∈ g8915PSet H e) (hq : q ∈ g8915PSet H e) (hpq : G.Adj p q) :
    let Sp := g8915S G H e p
    let Sq := g8915S G H e q
    let Ssat := g8915SSat G H e p q
    let Sopen := g8915SOpen G H e p q
    let A := g8915W0Only G H e p q
    let B := g8915W0Only G H e q p
    Sp.card = 6 ∧ Sq.card = 6 ∧ Disjoint Sp Sq ∧
    A.card = 4 + (attachSet e p ∩ attachSet e q).card ∧
    B.card = 4 + (attachSet e p ∩ attachSet e q).card ∧
    (∀ x ∈ Ssat, G.neighborFinset x ∩ B = ∅ ∧ G.neighborFinset x ∩ Sq = ∅) ∧
    (∀ x ∈ Sopen, (G.neighborFinset x ∩ B).card + (G.neighborFinset x ∩ Sq).card = 1) ∧
    (∀ w ∈ B, (G.neighborFinset w ∩ Sopen).card = 1 ∧
      G.neighborFinset w ∩ Sp = G.neighborFinset w ∩ Sopen) := by
  let W0 := attachClass H e ∅
  let P := g8915PSet H e
  let D34 := g8915D34 H e
  let Sp := g8915S G H e p
  let Sq := g8915S G H e q
  let Ssat := g8915SSat G H e p q
  let Sopen := g8915SOpen G H e p q
  let A := g8915W0Only G H e p q
  let B := g8915W0Only G H e q p
  let C := G.neighborFinset p ∩ G.neighborFinset q ∩ W0
  have hle2 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).1
  obtain ⟨_, _, _, _, hW0_indep, _, _⟩ := conway99_g8915_unique_p_edge_of_no_local_l23 hG e hNoLocalL23
  obtain ⟨hp_nbP, hq_nbP⟩ := unique_p_edge_nbhdP hG e hNoLocalL23 hp hq hpq
  have hp_degP : (G.neighborFinset p ∩ P).card = 1 := by rw [hp_nbP, Finset.card_singleton]
  have hq_degP : (G.neighborFinset q ∩ P).card = 1 := by rw [hq_nbP, Finset.card_singleton]
  have hp_w0 : (G.neighborFinset p ∩ W0).card = 5 := by
    rw [conway99_g8915_p_w0_deg_of_no_local_l23 hG e hNoLocalL23 hp, hp_degP]
  have hq_w0 : (G.neighborFinset q ∩ W0).card = 5 := by
    rw [conway99_g8915_p_w0_deg_of_no_local_l23 hG e hNoLocalL23 hq, hq_degP]
  have hcn_D34_zero : G.neighborFinset p ∩ G.neighborFinset q ∩ D34 = ∅ :=
    (conway99_g8915_p_cn_singletons_of_no_local_l23 hG e hNoLocalL23 hp).2 hp_degP q hq
      (G.ne_of_adj hpq).symm
  -- Reusable 4-way partition of any subset `I ⊆ Finset.univ` into `H, W0, D34, P`
  have hpart4 : ∀ I : Finset V,
      I.card = (I ∩ H).card + (I ∩ W0).card + (I ∩ D34).card + (I ∩ P).card := by
    intro I
    have hcov : I = (I ∩ H) ∪ (I ∩ W0) ∪ (I ∩ D34) ∪ (I ∩ P) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, W0, D34, P, attachClass, g8915D34, g8915PSet,
        Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, ← Finset.card_eq_zero]
      constructor
      · intro hvI
        by_cases hvH : v ∈ H
        · exact Or.inl (Or.inl (Or.inl ⟨hvI, hvH⟩))
        · have h2 : (attachSet e v).card ≤ 2 := by
            rw [card_attachSet_m1 e v]; exact hle2 v hvH
          interval_cases hc : (attachSet e v).card
          · exact Or.inl (Or.inl (Or.inr ⟨hvI, hvH, rfl⟩))
          · exact Or.inl (Or.inr ⟨hvI, hvH, rfl⟩)
          · exact Or.inr ⟨hvI, hvH, rfl⟩
      · rintro (((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    have hd_HW : Disjoint (I ∩ H) (I ∩ W0) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).1).2 (Finset.mem_inter.mp h1).2
    have hd_HD : Disjoint (I ∩ H) (I ∩ D34) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).1).2 (Finset.mem_inter.mp h1).2
    have hd_HP : Disjoint (I ∩ H) (I ∩ P) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).1).2 (Finset.mem_inter.mp h1).2
    have hd_WD : Disjoint (I ∩ W0) (I ∩ D34) := Finset.disjoint_left.mpr fun v h1 h2 => by
      have h0 : attachSet e v = ∅ := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have h1' : (attachSet e v).card = 1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      rw [h0] at h1'; simp at h1'
    have hd_WP : Disjoint (I ∩ W0) (I ∩ P) := Finset.disjoint_left.mpr fun v h1 h2 => by
      have h0 : attachSet e v = ∅ := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have h2' : (attachSet e v).card = 2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      rw [h0] at h2'; simp at h2'
    have hd_DP : Disjoint (I ∩ D34) (I ∩ P) := Finset.disjoint_left.mpr fun v h1 h2 => by
      have h1' : (attachSet e v).card = 1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have h2' : (attachSet e v).card = 2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      omega
    conv_lhs => rw [hcov]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hd_HP, hd_WP⟩, hd_DP⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_HD, hd_WD⟩),
        Finset.card_union_of_disjoint hd_HW]
  -- 1. `|Sp| = 6`, `|Sq| = 6`, `Disjoint Sp Sq`
  have hSp6 : Sp.card = 6 := by
    have h := hpart4 (G.neighborFinset p)
    have hH2 : (G.neighborFinset p ∩ H).card = 2 := by
      rw [← card_attachSet_m1 e p]; exact (Finset.mem_filter.mp hp).2
    rw [hG.srg.deg p, hH2, hp_w0, hp_degP] at h
    change 14 = 2 + 5 + Sp.card + 1 at h; omega
  have hSq6 : Sq.card = 6 := by
    have h := hpart4 (G.neighborFinset q)
    have hH2 : (G.neighborFinset q ∩ H).card = 2 := by
      rw [← card_attachSet_m1 e q]; exact (Finset.mem_filter.mp hq).2
    rw [hG.srg.deg q, hH2, hq_w0, hq_degP] at h
    change 14 = 2 + 5 + Sq.card + 1 at h; omega
  have hDisjS : Disjoint Sp Sq := Finset.disjoint_left.mpr fun x h1 h2 => by
    have hm : x ∈ G.neighborFinset p ∩ G.neighborFinset q ∩ D34 :=
      Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩, (Finset.mem_inter.mp h1).2⟩
    rw [hcn_D34_zero] at hm; exact Finset.notMem_empty _ hm
  -- 2. `|C| + |attachSet e p ∩ attachSet e q| = 1`, hence `|A| = |B| = 4 + |attachSet e p ∩ attachSet e q|`
  have hC_card : C.card + (attachSet e p ∩ attachSet e q).card = 1 := by
    have h := hpart4 (G.neighborFinset p ∩ G.neighborFinset q)
    rw [hG.srg.adj_common hpq, cn_H_eq_attachSet_inter e p q, hcn_D34_zero, Finset.card_empty] at h
    have hP0 : (G.neighborFinset p ∩ G.neighborFinset q ∩ P).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun r hr => by
        obtain ⟨h12, hrP⟩ := Finset.mem_inter.mp hr
        have hr1 : r ∈ G.neighborFinset p ∩ P := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h12).1, hrP⟩
        rw [hp_nbP, Finset.mem_singleton] at hr1; subst hr1
        exact G.loopless.irrefl r ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp h12).2))
    rw [hP0] at h
    change 1 = (attachSet e p ∩ attachSet e q).card + C.card + 0 + 0 at h
    omega
  have hA_card : A.card = 4 + (attachSet e p ∩ attachSet e q).card := by
    have h := Finset.card_sdiff_add_card_inter (G.neighborFinset p ∩ W0) (G.neighborFinset q ∩ W0)
    have hI : (G.neighborFinset p ∩ W0) ∩ (G.neighborFinset q ∩ W0) = C := by
      ext v; simp only [Finset.mem_inter, C]; tauto
    rw [hI, hp_w0] at h
    change A.card + C.card = 5 at h; omega
  have hB_card : B.card = 4 + (attachSet e p ∩ attachSet e q).card := by
    have h := Finset.card_sdiff_add_card_inter (G.neighborFinset q ∩ W0) (G.neighborFinset p ∩ W0)
    have hI : (G.neighborFinset q ∩ W0) ∩ (G.neighborFinset p ∩ W0) = C := by
      ext v; simp only [Finset.mem_inter, C]; tauto
    rw [hI, hq_w0] at h
    change B.card + C.card = 5 at h; omega
  -- 3. Common neighbors of ANY `x ∈ Sp` with `q`: `|N(x) ∩ B| + |N(x) ∩ Sq| + |attachSet x ∩ attachSet q| = 1`
  have hx_cn : ∀ x ∈ Sp,
      (G.neighborFinset x ∩ B).card + (G.neighborFinset x ∩ Sq).card +
        (attachSet e x ∩ attachSet e q).card = 1 := by
    intro x hx
    obtain ⟨hpx, hxD⟩ := Finset.mem_inter.mp hx
    have hpx' : G.Adj p x := (SimpleGraph.mem_neighborFinset G _ _).mp hpx
    have hx_nq : ¬ G.Adj x q := fun hadj =>
      Finset.disjoint_left.mp hDisjS hx
        (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj.symm, hxD⟩)
    have hx_ne_q : x ≠ q := fun hEq => by
      have h1 := (Finset.mem_filter.mp hxD).2
      have h2 := (Finset.mem_filter.mp hq).2
      rw [hEq] at h1; omega
    have h4 := hpart4 (G.neighborFinset x ∩ G.neighborFinset q)
    rw [hG.srg.nonadj_common hx_ne_q hx_nq, cn_H_eq_attachSet_inter e x q] at h4
    -- `P`-part is `{p}`, size `1`
    have hP1 : G.neighborFinset x ∩ G.neighborFinset q ∩ P = {p} := by
      ext r; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hqr⟩, hrP⟩
        have hrq : r ∈ G.neighborFinset q ∩ P :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hqr, hrP⟩
        rw [hq_nbP, Finset.mem_singleton] at hrq; exact hrq
      · rintro rfl; exact ⟨⟨hpx'.symm, hpq.symm⟩, hp⟩
    -- `W0`-part equals `N(x) ∩ B` because `N(x) ∩ C = ∅` (triangle `{p, q, w}` saturates `λ = 1` on `p ~ w`!)
    have hW0_eq_B : G.neighborFinset x ∩ G.neighborFinset q ∩ W0 = G.neighborFinset x ∩ B := by
      ext w
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, B, g8915W0Only, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hxw, hqw⟩, hwW0⟩
        refine ⟨hxw, ⟨hqw, hwW0⟩, fun ⟨hpw, _⟩ => ?_⟩
        have hx_in : x ∈ G.neighborFinset p ∩ G.neighborFinset w :=
          Finset.mem_inter.mpr ⟨hpx, (SimpleGraph.mem_neighborFinset G _ _).mpr hxw.symm⟩
        have hq_in : q ∈ G.neighborFinset p ∩ G.neighborFinset w :=
          Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hpq,
             (SimpleGraph.mem_neighborFinset G _ _).mpr hqw.symm⟩
        exact hx_ne_q (Finset.card_le_one.mp (hG.srg.adj_common hpw).le x hx_in q hq_in)
      · rintro ⟨hxw, ⟨hqw, hwW0⟩, _⟩; exact ⟨⟨hxw, hqw⟩, hwW0⟩
    have hD_eq_Sq : G.neighborFinset x ∩ G.neighborFinset q ∩ D34 = G.neighborFinset x ∩ Sq := by
      ext y; simp only [Finset.mem_inter, Sq, g8915S]; tauto
    rw [hP1, Finset.card_singleton, hW0_eq_B, hD_eq_Sq] at h4
    omega
  -- 4. Split `hx_cn` into `Ssat` (`|inter| = 1`) and `Sopen` (`|inter| = 0`)
  have hSsat_zero : ∀ x ∈ Ssat, G.neighborFinset x ∩ B = ∅ ∧ G.neighborFinset x ∩ Sq = ∅ := by
    intro x hx
    obtain ⟨hxSp, hnd⟩ := Finset.mem_filter.mp hx
    have hpos : 0 < (attachSet e x ∩ attachSet e q).card :=
      Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd)
    have h1 := hx_cn x hxSp
    exact ⟨Finset.card_eq_zero.mp (by omega), Finset.card_eq_zero.mp (by omega)⟩
  have hSopen_one : ∀ x ∈ Sopen,
      (G.neighborFinset x ∩ B).card + (G.neighborFinset x ∩ Sq).card = 1 := by
    intro x hx
    obtain ⟨hxSp, hd⟩ := Finset.mem_filter.mp hx
    have h0 : (attachSet e x ∩ attachSet e q).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hd)
    have h1 := hx_cn x hxSp
    omega
  -- 5. Every `w ∈ B` has `|N(w) ∩ Sp| = 1` and `N(w) ∩ Sp = N(w) ∩ Sopen`
  have hB_one : ∀ w ∈ B, (G.neighborFinset w ∩ Sopen).card = 1 ∧
      G.neighborFinset w ∩ Sp = G.neighborFinset w ∩ Sopen := by
    intro w hw
    obtain ⟨hqw_W0, hnpw_W0⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hqw, hwW0⟩ := Finset.mem_inter.mp hqw_W0
    have hqw' : G.Adj q w := (SimpleGraph.mem_neighborFinset G _ _).mp hqw
    have hnw_p : ¬ G.Adj w p := fun hadj =>
      hnpw_W0 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj.symm, hwW0⟩)
    have hw_ne_p : w ≠ p := fun hEq => by
      have h0 := (Finset.mem_filter.mp hwW0).2
      have h2 := (Finset.mem_filter.mp hp).2
      rw [← hEq, h0] at h2; simp at h2
    have h4 := hpart4 (G.neighborFinset w ∩ G.neighborFinset p)
    rw [hG.srg.nonadj_common hw_ne_p hnw_p, cn_H_eq_attachSet_inter e w p] at h4
    have hH0 : (attachSet e w ∩ attachSet e p).card = 0 := by
      rw [(Finset.mem_filter.mp hwW0).2]; simp
    have hW0_zero : (G.neighborFinset w ∩ G.neighborFinset p ∩ W0).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
        hW0_indep w hwW0 z (Finset.mem_inter.mp hz).2
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1))
    have hP1 : G.neighborFinset w ∩ G.neighborFinset p ∩ P = {q} := by
      ext r; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hpr⟩, hrP⟩
        have hrp : r ∈ G.neighborFinset p ∩ P :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hpr, hrP⟩
        rw [hp_nbP, Finset.mem_singleton] at hrp; exact hrp
      · rintro rfl; exact ⟨⟨hqw'.symm, hpq⟩, hq⟩
    have hD_eq_Sp : G.neighborFinset w ∩ G.neighborFinset p ∩ D34 = G.neighborFinset w ∩ Sp := by
      ext x; simp only [Finset.mem_inter, Sp, g8915S]; tauto
    rw [hH0, hW0_zero, hP1, Finset.card_singleton, hD_eq_Sp] at h4
    have hSp_eq_Sopen : G.neighborFinset w ∩ Sp = G.neighborFinset w ∩ Sopen := by
      ext x
      simp only [Finset.mem_inter, Sopen, g8915SOpen, Finset.mem_filter]
      constructor
      · rintro ⟨hwx, hxSp⟩
        refine ⟨hwx, hxSp, ?_⟩
        by_contra hnd
        have hxSat : x ∈ Ssat := Finset.mem_filter.mpr ⟨hxSp, hnd⟩
        have hw_in : w ∈ G.neighborFinset x ∩ B :=
          Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
              ((SimpleGraph.mem_neighborFinset G _ _).mp hwx).symm, hw⟩
        rw [(hSsat_zero x hxSat).1] at hw_in
        exact Finset.notMem_empty _ hw_in
      · rintro ⟨hwx, hxSp, _⟩; exact ⟨hwx, hxSp⟩
    exact ⟨by rw [← hSp_eq_Sopen]; omega, hSp_eq_Sopen⟩
  exact ⟨hSp6, hSq6, hDisjS, hA_card, hB_card, hSsat_zero, hSopen_one, hB_one⟩

/-- **Master Wave 31 Double-Counting Lock (`conway99_g8915_sp_sq_cross_edge_lock`):**
For the unique `P`-edge `p ~ q` (`p, q ∈ g8915PSet H e`, `G.Adj p q`) under local no-`L₂(3)`:
1. `dirEdgeCount G (S_open p q) B = |B|`,
2. `dirEdgeCount G (S p) (S q) = dirEdgeCount G (S_open p q) (S_open q p)`,
3. **`dirEdgeCount G (S_open p q) (S_open q p) + |B| = |S_open p q|`**,
4. **`dirEdgeCount G (S_open p q) (S_open q p) = |S_open p q| − |B|`** (and identically in `ℤ`). -/
theorem conway99_g8915_sp_sq_cross_edge_lock (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    {p q : V} (hp : p ∈ g8915PSet H e) (hq : q ∈ g8915PSet H e) (hpq : G.Adj p q) :
    let Sp := g8915S G H e p
    let Sq := g8915S G H e q
    let SopenP := g8915SOpen G H e p q
    let SopenQ := g8915SOpen G H e q p
    let B := g8915W0Only G H e q p
    dirEdgeCount G SopenP B = B.card ∧
    dirEdgeCount G Sp Sq = dirEdgeCount G SopenP SopenQ ∧
    dirEdgeCount G SopenP SopenQ + B.card = SopenP.card ∧
    dirEdgeCount G SopenP SopenQ = SopenP.card - B.card ∧
    (dirEdgeCount G SopenP SopenQ : ℤ) = (SopenP.card : ℤ) - (B.card : ℤ) := by
  let Sp := g8915S G H e p
  let Sq := g8915S G H e q
  let SsatP := g8915SSat G H e p q
  let SopenP := g8915SOpen G H e p q
  let SsatQ := g8915SSat G H e q p
  let SopenQ := g8915SOpen G H e q p
  let B := g8915W0Only G H e q p
  obtain ⟨_, _, _, _, _, hSsatP, hSopenP, hB1⟩ :=
    conway99_g8915_sp_sq_pointwise_lock hG e hNoLocalL23 hp hq hpq
  obtain ⟨_, _, _, _, _, hSsatQ, _, _⟩ :=
    conway99_g8915_sp_sq_pointwise_lock hG e hNoLocalL23 hq hp hpq.symm
  -- 1. `dirEdgeCount G SopenP B = B.card`
  have hSB : dirEdgeCount G SopenP B = B.card := by
    rw [dirEdgeCount_comm]
    unfold dirEdgeCount
    rw [Finset.sum_congr rfl fun w hw => (hB1 w hw).1]
    simp [B]
  -- 2. `dirEdgeCount G Sp Sq = dirEdgeCount G SopenP Sq = dirEdgeCount G SopenP SopenQ`
  have hSp_split : SopenP ∪ SsatP = Sp := by
    ext x; simp only [SopenP, SsatP, g8915SOpen, g8915SSat, Finset.mem_union, Finset.mem_filter]; tauto
  have hSp_disj : Disjoint SopenP SsatP :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hSq_split : SopenQ ∪ SsatQ = Sq := by
    ext y; simp only [SopenQ, SsatQ, g8915SOpen, g8915SSat, Finset.mem_union, Finset.mem_filter]; tauto
  have hSq_disj : Disjoint SopenQ SsatQ :=
    Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hSpSq_eq_open : dirEdgeCount G Sp Sq = dirEdgeCount G SopenP Sq := by
    unfold dirEdgeCount
    rw [← hSp_split, Finset.sum_union hSp_disj]
    have h0 : ∑ x ∈ SsatP, (G.neighborFinset x ∩ Sq).card = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [(hSsatP x hx).2, Finset.card_empty]
    omega
  have hOpenSq_eq_openQ : dirEdgeCount G SopenP Sq = dirEdgeCount G SopenP SopenQ := by
    rw [dirEdgeCount_comm SopenP Sq, dirEdgeCount_comm SopenP SopenQ]
    unfold dirEdgeCount
    rw [← hSq_split, Finset.sum_union hSq_disj]
    have h0 : ∑ y ∈ SsatQ, (G.neighborFinset y ∩ SopenP).card = 0 :=
      Finset.sum_eq_zero fun y hy => Finset.card_eq_zero.mpr
        (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
          obtain ⟨hyx, hxO⟩ := Finset.mem_inter.mp hx
          have hxSp : x ∈ Sp := (Finset.mem_filter.mp hxO).1
          have hm : x ∈ G.neighborFinset y ∩ Sp := Finset.mem_inter.mpr ⟨hyx, hxSp⟩
          rw [(hSsatQ y hy).2] at hm; exact Finset.notMem_empty _ hm)
    omega
  have hEq : dirEdgeCount G Sp Sq = dirEdgeCount G SopenP SopenQ :=
    hSpSq_eq_open.trans hOpenSq_eq_openQ
  -- 3. Sum `|N(x) ∩ B| + |N(x) ∩ Sq| = 1` over `x ∈ SopenP`
  have hsum : dirEdgeCount G SopenP B + dirEdgeCount G SopenP Sq = SopenP.card := by
    unfold dirEdgeCount
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ x ∈ SopenP, (G.neighborFinset x ∩ B).card + (G.neighborFinset x ∩ Sq).card = 1 :=
      fun x hx => hSopenP x hx
    rw [Finset.sum_congr rfl hpt]
    simp
  have hlock : dirEdgeCount G SopenP SopenQ + B.card = SopenP.card := by
    rw [hSB, hOpenSq_eq_openQ] at hsum; omega
  have hsub : dirEdgeCount G SopenP SopenQ = SopenP.card - B.card := by omega
  refine ⟨hSB, hEq, hlock, hsub, ?_⟩
  zify at hlock
  linarith

end SpSqDoubleCounting

/-! ### Section 3: Exact Values Across All `7` Single-Edge Masks (`0` / `1` / `2`) & `mask 1` `K₂`-Mate Exclusion -/

section MaskEvaluationsAndExclusions

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma pEdgePair_subset_rim (j : Fin 7) :
    (pEdgePair j).1 ⊆ g8915Rim ∧ (pEdgePair j).2 ⊆ g8915Rim ∧
    (pEdgePair j).1.card = 2 ∧ (pEdgePair j).2.card = 2 := by
  revert j; decide

private lemma pEdgePair_sat_sum (j : Fin 7) :
    (∑ u ∈ (pEdgePair j).2,
      ((if u ∈ (pEdgePair j).1 then 1 else 2) -
        (g8915.neighborFinset u ∩ (pEdgePair j).1).card - 1)) =
      if j = 0 then 2 else 0 := by
  revert j; decide

private lemma pEdgePair_inter_card (j : Fin 7) :
    ((pEdgePair j).1 ∩ (pEdgePair j).2).card =
      if j ∈ ({1, 2, 5, 6} : Finset (Fin 7)) then 1 else 0 := by
  revert j; decide

private lemma pBit_singleBitMask (j : Fin 7) : pBit (pSingleBitMask j) j = 1 := by
  revert j; decide

private lemma singleBitMask_edge_adj (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    {j : Fin 7} (hmask : pGraphMask G H e = pSingleBitMask j)
    {p q : V} (hp : p ∈ attachClass H e (pEdgePair j).1)
    (hq : q ∈ attachClass H e (pEdgePair j).2) :
    p ∈ g8915PSet H e ∧ q ∈ g8915PSet H e ∧ G.Adj p q := by
  have hp_att : attachSet e p = (pEdgePair j).1 := (Finset.mem_filter.mp hp).2
  have hq_att : attachSet e q = (pEdgePair j).2 := (Finset.mem_filter.mp hq).2
  have hpP : p ∈ g8915PSet H e :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hp_att.symm ▸ (pEdgePair_subset_rim j).2.2.1⟩
  have hqP : q ∈ g8915PSet H e :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, hq_att.symm ▸ (pEdgePair_subset_rim j).2.2.2⟩
  have hcard_p : (attachClass H e (pEdgePair j).1).card = 1 := by
    fin_cases j
    · exact pair6_card1_local hG e hNoLocalL23 0
    · exact pair6_card1_local hG e hNoLocalL23 2
    · exact pair6_card1_local hG e hNoLocalL23 2
    · exact pair6_card1_local hG e hNoLocalL23 2
    · exact pair6_card1_local hG e hNoLocalL23 3
    · exact pair6_card1_local hG e hNoLocalL23 3
    · exact pair6_card1_local hG e hNoLocalL23 4
  have hcard_q : (attachClass H e (pEdgePair j).2).card = 1 := by
    fin_cases j
    · exact pair6_card1_local hG e hNoLocalL23 1
    · exact pair6_card1_local hG e hNoLocalL23 3
    · exact pair6_card1_local hG e hNoLocalL23 4
    · exact pair6_card1_local hG e hNoLocalL23 5
    · exact pair6_card1_local hG e hNoLocalL23 4
    · exact pair6_card1_local hG e hNoLocalL23 5
    · exact pair6_card1_local hG e hNoLocalL23 5
  have hcp : attachClass H e (pEdgePair j).1 = {p} := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard_p
    rw [hz, Finset.mem_singleton] at hp; subst hp; exact hz
  have hcq : attachClass H e (pEdgePair j).2 = {q} := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard_q
    rw [hz, Finset.mem_singleton] at hq; subst hq; exact hz
  have hbit1 : pEdgeBit G H e j = 1 := by
    rw [← pBit_pGraphMask_m1 H e j, hmask]; exact pBit_singleBitMask j
  have hne0 : dirEdgeCount G (attachClass H e (pEdgePair j).1) (attachClass H e (pEdgePair j).2) ≠ 0 := by
    intro h0; unfold pEdgeBit at hbit1; rw [h0] at hbit1; simp at hbit1
  rw [hcp, hcq] at hne0
  unfold dirEdgeCount at hne0
  rw [Finset.sum_singleton] at hne0
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
  obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
  rw [Finset.mem_singleton] at h2; subst h2
  exact ⟨hpP, hqP, (SimpleGraph.mem_neighborFinset G _ _).mp h1⟩

private lemma card_sSat_of_unique_edge (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    {p q : V} (hp : p ∈ g8915PSet H e) (hq : q ∈ g8915PSet H e) (hpq : G.Adj p q) :
    (g8915SSat G H e p q).card =
      ∑ u ∈ attachSet e q,
        ((if u ∈ attachSet e p then 1 else 2) -
          (g8915.neighborFinset u ∩ attachSet e p).card - 1) := by
  have hle2 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).1
  obtain ⟨hp_nbP, _⟩ := unique_p_edge_nbhdP hG e hNoLocalL23 hp hq hpq
  have hpH : p ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2
  -- `g8915SSat G H e p q = (attachSet e q).biUnion fun u => G.neighborFinset p ∩ attachClass H e {u}`
  have hbi : g8915SSat G H e p q =
      (attachSet e q).biUnion fun u => G.neighborFinset p ∩ attachClass H e {u} := by
    ext x
    simp only [g8915SSat, g8915S, g8915D34, attachClass, Finset.mem_filter, Finset.mem_inter,
      Finset.mem_biUnion, Finset.not_disjoint_iff]
    constructor
    · rintro ⟨⟨hpx, hxOut, hcard1⟩, u, hux, huq⟩
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
      rw [hv, Finset.mem_singleton] at hux; subst hux
      exact ⟨u, huq, hpx, hxOut, hv⟩
    · rintro ⟨u, huq, hpx, hxOut, hEq⟩
      exact ⟨⟨hpx, hxOut, by rw [hEq, Finset.card_singleton]⟩, u, by rw [hEq]; simp, huq⟩
  have hdisj_u : ∀ u₁ ∈ attachSet e q, ∀ u₂ ∈ attachSet e q, u₁ ≠ u₂ →
      Disjoint (G.neighborFinset p ∩ attachClass H e {u₁})
        (G.neighborFinset p ∩ attachClass H e {u₂}) := fun u₁ _ u₂ _ hne =>
    Finset.disjoint_left.mpr fun x h1 h2 =>
      hne (Finset.singleton_injective
        ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2))
  rw [hbi, Finset.card_biUnion hdisj_u]
  refine Finset.sum_congr rfl fun u hu => ?_
  -- Split `((G.neighborFinset p \ H).filter (u ∈ attachSet e ·))` into `G.neighborFinset p ∩ attachClass H e {u}` and `{q}`
  have hflt : (G.neighborFinset p \ H).filter (fun v => u ∈ attachSet e v) =
      insert q (G.neighborFinset p ∩ attachClass H e {u}) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter,
      attachClass]
    constructor
    · rintro ⟨⟨hpv, hvH⟩, huv⟩
      have h2 : (attachSet e v).card ≤ 2 := by rw [card_attachSet_m1 e v]; exact hle2 v hvH
      have hpos : 0 < (attachSet e v).card := Finset.card_pos.mpr ⟨u, huv⟩
      interval_cases hcv : (attachSet e v).card
      · obtain ⟨u', hu'⟩ := Finset.card_eq_one.mp hcv
        rw [hu', Finset.mem_singleton] at huv; subst huv
        exact Or.inr ⟨hpv, ⟨Finset.mem_univ _, hvH⟩, hu'⟩
      · have hvP : v ∈ G.neighborFinset p ∩ g8915PSet H e :=
          Finset.mem_inter.mpr ⟨hpv, Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvH⟩, hcv⟩⟩
        rw [hp_nbP, Finset.mem_singleton] at hvP
        exact Or.inl hvP
    · rintro (rfl | ⟨hpv, hvOut, hvS⟩)
      · exact ⟨⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hpq,
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2⟩, hu⟩
      · exact ⟨⟨hpv, hvOut.2⟩, by rw [hvS]; simp⟩
  have hq_not_in : q ∉ G.neighborFinset p ∩ attachClass H e {u} := fun hm => by
    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).2).2
    have h2 := (Finset.mem_filter.mp hq).2
    rw [h1, Finset.card_singleton] at h2; omega
  have hcn := outer_cn_single_u_m1 hG e hpH u
  rw [hflt, Finset.card_insert_of_notMem hq_not_in] at hcn
  omega

/-- **Exact Cross-Edge Count Across All `7` Single-Edge Masks (`conway99_g8915_sp_sq_exact_by_mask`):**
Under local no-`L₂(3)` alone, for EVERY single-edge mask `j : Fin 7` (`pGraphMask G H e = pSingleBitMask j`),
with unique `p ∈ attachClass H e (pEdgePair j).1` and `q ∈ attachClass H e (pEdgePair j).2`:
- **`j = 0` (`mask 1`)**: `|S_sat| = 2`, `|S_open| = 4`, `|B| = 4`, **`e(S(p), S(q)) = 0`**;
- **`j ∈ {1, 2, 5, 6}` (`mask ∈ {2, 4, 32, 64}`)**: `S_sat = ∅`, `|S_open| = 6`, `|B| = 5`, **`e(S(p), S(q)) = 1`**;
- **`j ∈ {3, 4}` (`mask ∈ {8, 16}`)**: `S_sat = ∅`, `|S_open| = 6`, `|B| = 4`, **`e(S(p), S(q)) = 2`**. -/
theorem conway99_g8915_sp_sq_exact_by_mask (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    {j : Fin 7} (hmask : pGraphMask G H e = pSingleBitMask j)
    {p q : V} (hp : p ∈ attachClass H e (pEdgePair j).1)
    (hq : q ∈ attachClass H e (pEdgePair j).2) :
    let Sp := g8915S G H e p
    let Sq := g8915S G H e q
    let Ssat := g8915SSat G H e p q
    let Sopen := g8915SOpen G H e p q
    let B := g8915W0Only G H e q p
    G.Adj p q ∧
    (j = 0 → Ssat.card = 2 ∧ Sopen.card = 4 ∧ B.card = 4 ∧ dirEdgeCount G Sp Sq = 0) ∧
    (j ∈ ({1, 2, 5, 6} : Finset (Fin 7)) →
      Ssat = ∅ ∧ Sopen = Sp ∧ Sopen.card = 6 ∧ B.card = 5 ∧ dirEdgeCount G Sp Sq = 1) ∧
    (j ∈ ({3, 4} : Finset (Fin 7)) →
      Ssat = ∅ ∧ Sopen = Sp ∧ Sopen.card = 6 ∧ B.card = 4 ∧ dirEdgeCount G Sp Sq = 2) := by
  obtain ⟨hpP, hqP, hpq⟩ := singleBitMask_edge_adj hG e hNoLocalL23 hmask hp hq
  obtain ⟨hSp6, _, _, _, hB_card, _, _, _⟩ :=
    conway99_g8915_sp_sq_pointwise_lock hG e hNoLocalL23 hpP hqP hpq
  obtain ⟨_, hEq, hlock, _, _⟩ :=
    conway99_g8915_sp_sq_cross_edge_lock hG e hNoLocalL23 hpP hqP hpq
  have hp_att : attachSet e p = (pEdgePair j).1 := (Finset.mem_filter.mp hp).2
  have hq_att : attachSet e q = (pEdgePair j).2 := (Finset.mem_filter.mp hq).2
  have hSsat_card : (g8915SSat G H e p q).card = if j = 0 then 2 else 0 := by
    rw [card_sSat_of_unique_edge hG e hNoLocalL23 hpP hqP hpq, hp_att, hq_att]
    exact pEdgePair_sat_sum j
  have hSplit : (g8915SOpen G H e p q).card + (g8915SSat G H e p q).card = 6 := by
    have hd : Disjoint (g8915SOpen G H e p q) (g8915SSat G H e p q) :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hU : g8915SOpen G H e p q ∪ g8915SSat G H e p q = g8915S G H e p := by
      ext x; simp only [g8915SOpen, g8915SSat, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hd, hU, hSp6]
  have hB_exact : (g8915W0Only G H e q p).card =
      4 + if j ∈ ({1, 2, 5, 6} : Finset (Fin 7)) then 1 else 0 := by
    rw [hB_card, hp_att, hq_att, pEdgePair_inter_card j]
  refine ⟨hpq, ?_, ?_, ?_⟩
  · intro hj0
    subst hj0
    have hsat2 : (g8915SSat G H e p q).card = 2 := by simpa using hSsat_card
    have hB4 : (g8915W0Only G H e q p).card = 4 := by
      have : ((0 : Fin 7) ∉ ({1, 2, 5, 6} : Finset (Fin 7))) := by decide
      simpa [this] using hB_exact
    exact ⟨hsat2, by omega, hB4, by omega⟩
  · intro hjC4
    have hjne0 : j ≠ 0 := fun h => by subst h; revert hjC4; decide
    have hsat0 : (g8915SSat G H e p q).card = 0 := by simpa [hjne0] using hSsat_card
    have hsatE : g8915SSat G H e p q = ∅ := Finset.card_eq_zero.mp hsat0
    have hopenEq : g8915SOpen G H e p q = g8915S G H e p :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hB5 : (g8915W0Only G H e q p).card = 5 := by simpa [hjC4] using hB_exact
    exact ⟨hsatE, hopenEq, by omega, hB5, by omega⟩
  · intro hjDiag
    have hjne0 : j ≠ 0 :=
      (by decide : ∀ k : Fin 7, k ∈ ({3, 4} : Finset (Fin 7)) → k ≠ 0) j hjDiag
    have hjnotC4 : j ∉ ({1, 2, 5, 6} : Finset (Fin 7)) :=
      (by decide : ∀ k : Fin 7, k ∈ ({3, 4} : Finset (Fin 7)) → k ∉ ({1, 2, 5, 6} : Finset (Fin 7))) j hjDiag
    have hsat0 : (g8915SSat G H e p q).card = 0 := by simpa [hjne0] using hSsat_card
    have hsatE : g8915SSat G H e p q = ∅ := Finset.card_eq_zero.mp hsat0
    have hopenEq : g8915SOpen G H e p q = g8915S G H e p :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hB4 : (g8915W0Only G H e q p).card = 4 := by simpa [hjnotC4] using hB_exact
    exact ⟨hsatE, hopenEq, by omega, hB4, by omega⟩

/-- **Exact Cross-Edge Counts on the `3` Canonical Orbits (`mask 1` → `0`, `mask 2` → `1`, `mask 8` → `2`):**
Direct specialization of `conway99_g8915_sp_sq_exact_by_mask` to the three canonical `P`-graph
orbit representatives `mask ∈ {1, 2, 8}`. -/
theorem conway99_g8915_sp_sq_exact_three_canonical_masks (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H)) :
    (pGraphMask G H e = 1 → ∀ p ∈ attachClass H e {0, 1}, ∀ q ∈ attachClass H e {2, 5},
      dirEdgeCount G (g8915S G H e p) (g8915S G H e q) = 0) ∧
    (pGraphMask G H e = 2 → ∀ p ∈ attachClass H e {0, 2}, ∀ q ∈ attachClass H e {1, 2},
      dirEdgeCount G (g8915S G H e p) (g8915S G H e q) = 1) ∧
    (pGraphMask G H e = 8 → ∀ p ∈ attachClass H e {0, 2}, ∀ q ∈ attachClass H e {1, 5},
      dirEdgeCount G (g8915S G H e p) (g8915S G H e q) = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hm p hp q hq
    have hm' : pGraphMask G H e = pSingleBitMask 0 := hm
    exact ((conway99_g8915_sp_sq_exact_by_mask hG e hNoLocalL23 hm' hp hq).2.1 rfl).2.2.2
  · intro hm p hp q hq
    have hm' : pGraphMask G H e = pSingleBitMask 1 := hm
    exact ((conway99_g8915_sp_sq_exact_by_mask hG e hNoLocalL23 hm' hp hq).2.2.1
      (by decide)).2.2.2.2
  · intro hm p hp q hq
    have hm' : pGraphMask G H e = pSingleBitMask 3 := hm
    exact ((conway99_g8915_sp_sq_exact_by_mask hG e hNoLocalL23 hm' hp hq).2.2.2
      (by decide)).2.2.2.2

/-- **`mask 1` Zero Cross-Edges & Exact `S_open = S ∩ D₄` / `S_sat = S ∩ D₃` Structure
(`conway99_g8915_mask1_no_sp_sq_edges`):**
Under local no-`L₂(3)` and `pGraphMask G H e = 1`, for `p₀ ∈ attachClass H e {0, 1}` and
`p₅ ∈ attachClass H e {2, 5}`:
1. `dirEdgeCount G (S p₀) (S p₅) = 0` — **ALL `36` cross-edges between `S(p₀)` and `S(p₅)` are `FALSE`**;
2. `S_open(p₀, p₅) = N(p₀) ∩ D₄` (size `4`, with exact `1` neighbor in each core cell `D₄(c)`, `c ∈ {3, 4, 6, 7}`),
   and `S_sat(p₀, p₅) = N(p₀) ∩ D₃` (size `2`: `1` in `R₂`, `1` in `R₅`);
3. Symmetrically, `S_open(p₅, p₀) = N(p₅) ∩ D₄` (size `4`, `1` per core cell) and
   `S_sat(p₅, p₀) = N(p₅) ∩ D₃` (size `2`: `1` in `R₀`, `1` in `R₁`). -/
theorem conway99_g8915_mask1_no_sp_sq_edges (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    (hmask : pGraphMask G H e = 1)
    {p₀ p₅ : V} (hp₀ : p₀ ∈ attachClass H e {0, 1}) (hp₅ : p₅ ∈ attachClass H e {2, 5}) :
    dirEdgeCount G (g8915S G H e p₀) (g8915S G H e p₅) = 0 ∧
    (∀ x ∈ g8915S G H e p₀, ∀ y ∈ g8915S G H e p₅, ¬ G.Adj x y) ∧
    g8915SOpen G H e p₀ p₅ = G.neighborFinset p₀ ∩ g8915D4 H e ∧
    g8915SSat G H e p₀ p₅ = G.neighborFinset p₀ ∩ g8915D3 H e ∧
    g8915SOpen G H e p₅ p₀ = G.neighborFinset p₅ ∩ g8915D4 H e ∧
    g8915SSat G H e p₅ p₀ = G.neighborFinset p₅ ∩ g8915D3 H e ∧
    (∀ c ∈ g8915Core, (G.neighborFinset p₀ ∩ attachClass H e {c}).card = 1 ∧
      (G.neighborFinset p₅ ∩ attachClass H e {c}).card = 1) := by
  have hm0 : pGraphMask G H e = pSingleBitMask 0 := hmask
  obtain ⟨hp0P, hp5P, hp05⟩ := singleBitMask_edge_adj hG e hNoLocalL23 hm0 hp₀ hp₅
  have hzero : dirEdgeCount G (g8915S G H e p₀) (g8915S G H e p₅) = 0 :=
    ((conway99_g8915_sp_sq_exact_by_mask hG e hNoLocalL23 hm0 hp₀ hp₅).2.1 rfl).2.2.2
  have hno_adj : ∀ x ∈ g8915S G H e p₀, ∀ y ∈ g8915S G H e p₅, ¬ G.Adj x y := by
    intro x hx y hy hadj
    have hpos : 0 < (G.neighborFinset x ∩ g8915S G H e p₅).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hy⟩⟩
    have hle : (G.neighborFinset x ∩ g8915S G H e p₅).card ≤
        dirEdgeCount G (g8915S G H e p₀) (g8915S G H e p₅) :=
      Finset.single_le_sum (f := fun z => (G.neighborFinset z ∩ g8915S G H e p₅).card)
        (fun _ _ => Nat.zero_le _) hx
    omega
  have hp0_att : attachSet e p₀ = {0, 1} := (Finset.mem_filter.mp hp₀).2
  have hp5_att : attachSet e p₅ = {2, 5} := (Finset.mem_filter.mp hp₅).2
  have hp0H : p₀ ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp₀).1).2
  have hp5H : p₅ ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp₅).1).2
  have hle2 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).1
  obtain ⟨hp0_nbP, hp5_nbP⟩ := unique_p_edge_nbhdP hG e hNoLocalL23 hp0P hp5P hp05
  -- Helper: `p₀` has zero neighbors in `R₀, R₁` (since `0 ~ 1`) and `p₅` has zero in `R₂, R₅` (since `2 ~ 5`)
  have hp0_no01 : ∀ x ∈ g8915S G H e p₀, (0 : Fin 8) ∉ attachSet e x ∧ (1 : Fin 8) ∉ attachSet e x := by
    intro x hx
    obtain ⟨hpx, hxD⟩ := Finset.mem_inter.mp hx
    have hxH : x ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxD).1).2
    have hpx' : G.Adj p₀ x := (SimpleGraph.mem_neighborFinset G _ _).mp hpx
    refine ⟨fun h0 => no_adj_of_shared_adj_rim_m1 hG e (by decide : g8915.Adj 0 1) hp₀ hxH h0 hpx',
            fun h1 => ?_⟩
    have hp₀' : p₀ ∈ attachClass H e {1, 0} := by simpa only [Finset.pair_comm] using hp₀
    exact no_adj_of_shared_adj_rim_m1 hG e (by decide : g8915.Adj 1 0) hp₀' hxH h1 hpx'
  have hp5_no25 : ∀ y ∈ g8915S G H e p₅, (2 : Fin 8) ∉ attachSet e y ∧ (5 : Fin 8) ∉ attachSet e y := by
    intro y hy
    obtain ⟨hpy, hyD⟩ := Finset.mem_inter.mp hy
    have hyH : y ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyD).1).2
    have hpy' : G.Adj p₅ y := (SimpleGraph.mem_neighborFinset G _ _).mp hpy
    refine ⟨fun h2 => no_adj_of_shared_adj_rim_m1 hG e (by decide : g8915.Adj 2 5) hp₅ hyH h2 hpy',
            fun h5 => ?_⟩
    have hp₅' : p₅ ∈ attachClass H e {5, 2} := by simpa only [Finset.pair_comm] using hp₅
    exact no_adj_of_shared_adj_rim_m1 hG e (by decide : g8915.Adj 5 2) hp₅' hyH h5 hpy'
  have hrim_core_part : ∀ u : Fin 8, (u ∈ g8915Core ↔ u ∉ g8915Rim) ∧
      (u ∈ g8915Rim ↔ u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 5) := by decide
  have hSopen0 : g8915SOpen G H e p₀ p₅ = G.neighborFinset p₀ ∩ g8915D4 H e := by
    ext x
    simp only [g8915SOpen, g8915S, g8915D34, g8915D4, attachClass, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_biUnion, hp5_att]
    constructor
    · rintro ⟨⟨hpx, hxOut, h1⟩, hd⟩
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
      have hno01 := hp0_no01 x (Finset.mem_inter.mpr ⟨hpx, Finset.mem_filter.mpr ⟨hxOut, h1⟩⟩)
      rw [hu] at hd hno01
      have huC : u ∈ g8915Core := by
        rw [(hrim_core_part u).1, (hrim_core_part u).2]
        rintro (rfl | rfl | rfl | rfl)
        · exact hno01.1 (by simp)
        · exact hno01.2 (by simp)
        · exact Finset.disjoint_left.mp hd (by simp : (2 : Fin 8) ∈ ({2} : Finset (Fin 8))) (by decide)
        · exact Finset.disjoint_left.mp hd (by simp : (5 : Fin 8) ∈ ({5} : Finset (Fin 8))) (by decide)
      exact ⟨hpx, u, huC, hxOut, hu⟩
    · rintro ⟨hpx, c, hcC, hxOut, hu⟩
      refine ⟨⟨hpx, hxOut, by rw [hu, Finset.card_singleton]⟩, ?_⟩
      rw [hu]
      exact (by decide : ∀ t : Fin 8, t ∈ g8915Core → Disjoint ({t} : Finset (Fin 8)) {2, 5}) c hcC
  have hSsat0 : g8915SSat G H e p₀ p₅ = G.neighborFinset p₀ ∩ g8915D3 H e := by
    ext x
    simp only [g8915SSat, g8915S, g8915D34, g8915D3, attachClass, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_biUnion, hp5_att, Finset.not_disjoint_iff]
    constructor
    · rintro ⟨⟨hpx, hxOut, h1⟩, u, hux, hu25⟩
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      rw [hv, Finset.mem_singleton] at hux; subst hux
      have huR : u ∈ g8915Rim :=
        (by decide : ∀ t : Fin 8, t ∈ ({2, 5} : Finset (Fin 8)) → t ∈ g8915Rim) u hu25
      exact ⟨hpx, u, huR, hxOut, hv⟩
    · rintro ⟨hpx, r, hrR, hxOut, hu⟩
      have hxS : x ∈ g8915S G H e p₀ :=
        Finset.mem_inter.mpr ⟨hpx, Finset.mem_filter.mpr ⟨hxOut, by rw [hu, Finset.card_singleton]⟩⟩
      have hno01 := hp0_no01 x hxS
      rw [hu] at hno01
      have hr25 : r ∈ ({2, 5} : Finset (Fin 8)) := by
        rcases (hrim_core_part r).2.mp hrR with rfl | rfl | rfl | rfl
        · exact (hno01.1 (by simp)).elim
        · exact (hno01.2 (by simp)).elim
        · decide
        · decide
      exact ⟨⟨hpx, hxOut, by rw [hu, Finset.card_singleton]⟩, r, by rw [hu]; simp, hr25⟩
  have hSopen5 : g8915SOpen G H e p₅ p₀ = G.neighborFinset p₅ ∩ g8915D4 H e := by
    ext y
    simp only [g8915SOpen, g8915S, g8915D34, g8915D4, attachClass, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_biUnion, hp0_att]
    constructor
    · rintro ⟨⟨hpy, hyOut, h1⟩, hd⟩
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
      have hno25 := hp5_no25 y (Finset.mem_inter.mpr ⟨hpy, Finset.mem_filter.mpr ⟨hyOut, h1⟩⟩)
      rw [hu] at hd hno25
      have huC : u ∈ g8915Core := by
        rw [(hrim_core_part u).1, (hrim_core_part u).2]
        rintro (rfl | rfl | rfl | rfl)
        · exact Finset.disjoint_left.mp hd (by simp : (0 : Fin 8) ∈ ({0} : Finset (Fin 8))) (by decide)
        · exact Finset.disjoint_left.mp hd (by simp : (1 : Fin 8) ∈ ({1} : Finset (Fin 8))) (by decide)
        · exact hno25.1 (by simp)
        · exact hno25.2 (by simp)
      exact ⟨hpy, u, huC, hyOut, hu⟩
    · rintro ⟨hpy, c, hcC, hyOut, hu⟩
      refine ⟨⟨hpy, hyOut, by rw [hu, Finset.card_singleton]⟩, ?_⟩
      rw [hu]
      exact (by decide : ∀ t : Fin 8, t ∈ g8915Core → Disjoint ({t} : Finset (Fin 8)) {0, 1}) c hcC
  have hSsat5 : g8915SSat G H e p₅ p₀ = G.neighborFinset p₅ ∩ g8915D3 H e := by
    ext y
    simp only [g8915SSat, g8915S, g8915D34, g8915D3, attachClass, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_biUnion, hp0_att, Finset.not_disjoint_iff]
    constructor
    · rintro ⟨⟨hpy, hyOut, h1⟩, u, huy, hu01⟩
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      rw [hv, Finset.mem_singleton] at huy; subst huy
      have huR : u ∈ g8915Rim :=
        (by decide : ∀ t : Fin 8, t ∈ ({0, 1} : Finset (Fin 8)) → t ∈ g8915Rim) u hu01
      exact ⟨hpy, u, huR, hyOut, hv⟩
    · rintro ⟨hpy, r, hrR, hyOut, hu⟩
      have hyS : y ∈ g8915S G H e p₅ :=
        Finset.mem_inter.mpr ⟨hpy, Finset.mem_filter.mpr ⟨hyOut, by rw [hu, Finset.card_singleton]⟩⟩
      have hno25 := hp5_no25 y hyS
      rw [hu] at hno25
      have hr01 : r ∈ ({0, 1} : Finset (Fin 8)) := by
        rcases (hrim_core_part r).2.mp hrR with rfl | rfl | rfl | rfl
        · decide
        · decide
        · exact (hno25.1 (by simp)).elim
        · exact (hno25.2 (by simp)).elim
      exact ⟨⟨hpy, hyOut, by rw [hu, Finset.card_singleton]⟩, r, by rw [hu]; simp, hr01⟩
  -- Core cell degree = `1` for both `p₀` and `p₅`
  have hcore1 : ∀ c ∈ g8915Core, (G.neighborFinset p₀ ∩ attachClass H e {c}).card = 1 ∧
      (G.neighborFinset p₅ ∩ attachClass H e {c}).card = 1 := by
    intro c hc
    have hc_not01 : c ∉ ({0, 1} : Finset (Fin 8)) :=
      (by decide : ∀ t : Fin 8, t ∈ g8915Core → t ∉ ({0, 1} : Finset (Fin 8))) c hc
    have hc_not25 : c ∉ ({2, 5} : Finset (Fin 8)) :=
      (by decide : ∀ t : Fin 8, t ∈ g8915Core → t ∉ ({2, 5} : Finset (Fin 8))) c hc
    have hflt0 : (G.neighborFinset p₀ \ H).filter (fun v => c ∈ attachSet e v) =
        G.neighborFinset p₀ ∩ attachClass H e {c} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, attachClass]
      constructor
      · rintro ⟨⟨hpv, hvH⟩, hcv⟩
        have h2 : (attachSet e v).card ≤ 2 := by rw [card_attachSet_m1 e v]; exact hle2 v hvH
        have hpos : 0 < (attachSet e v).card := Finset.card_pos.mpr ⟨c, hcv⟩
        interval_cases hcv' : (attachSet e v).card
        · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcv'
          rw [hu, Finset.mem_singleton] at hcv; subst hcv
          exact ⟨hpv, ⟨Finset.mem_univ _, hvH⟩, hu⟩
        · have hvP : v ∈ G.neighborFinset p₀ ∩ g8915PSet H e :=
            Finset.mem_inter.mpr ⟨hpv, Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvH⟩, hcv'⟩⟩
          rw [hp0_nbP, Finset.mem_singleton] at hvP; subst hvP
          rw [hp5_att] at hcv; exact (hc_not25 hcv).elim
      · rintro ⟨hpv, hvOut, hvS⟩; exact ⟨⟨hpv, hvOut.2⟩, by rw [hvS]; simp⟩
    have hflt5 : (G.neighborFinset p₅ \ H).filter (fun v => c ∈ attachSet e v) =
        G.neighborFinset p₅ ∩ attachClass H e {c} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, attachClass]
      constructor
      · rintro ⟨⟨hpv, hvH⟩, hcv⟩
        have h2 : (attachSet e v).card ≤ 2 := by rw [card_attachSet_m1 e v]; exact hle2 v hvH
        have hpos : 0 < (attachSet e v).card := Finset.card_pos.mpr ⟨c, hcv⟩
        interval_cases hcv' : (attachSet e v).card
        · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcv'
          rw [hu, Finset.mem_singleton] at hcv; subst hcv
          exact ⟨hpv, ⟨Finset.mem_univ _, hvH⟩, hu⟩
        · have hvP : v ∈ G.neighborFinset p₅ ∩ g8915PSet H e :=
            Finset.mem_inter.mpr ⟨hpv, Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvH⟩, hcv'⟩⟩
          rw [hp5_nbP, Finset.mem_singleton] at hvP; subst hvP
          rw [hp0_att] at hcv; exact (hc_not01 hcv).elim
      · rintro ⟨hpv, hvOut, hvS⟩; exact ⟨⟨hpv, hvOut.2⟩, by rw [hvS]; simp⟩
    have hc0 := outer_cn_single_u_m1 hG e hp0H c
    have hc5 := outer_cn_single_u_m1 hG e hp5H c
    rw [hflt0, hp0_att] at hc0
    rw [hflt5, hp5_att] at hc5
    have hval0 : (if c ∈ ({0, 1} : Finset (Fin 8)) then 1 else 2) -
        (g8915.neighborFinset c ∩ {0, 1}).card = 1 :=
      (by decide : ∀ t : Fin 8, t ∈ g8915Core →
        (if t ∈ ({0, 1} : Finset (Fin 8)) then 1 else 2) -
          (g8915.neighborFinset t ∩ {0, 1}).card = 1) c hc
    have hval5 : (if c ∈ ({2, 5} : Finset (Fin 8)) then 1 else 2) -
        (g8915.neighborFinset c ∩ {2, 5}).card = 1 :=
      (by decide : ∀ t : Fin 8, t ∈ g8915Core →
        (if t ∈ ({2, 5} : Finset (Fin 8)) then 1 else 2) -
          (g8915.neighborFinset t ∩ {2, 5}).card = 1) c hc
    exact ⟨hc0.trans hval0, hc5.trans hval5⟩
  exact ⟨hzero, hno_adj, hSopen0, hSsat0, hSopen5, hSsat5, hcore1⟩

/-- **Unconditional Zero-Computer Exclusion of ALL `45/48` `mask 1` `D₄` `K₂`-Mates
(`conway99_g8915_mask1_d4_k2_mate_exclusion`):**
In ANY Conway-99 graph (NO global `#L₂(3) = 0`, NO symmetry assumption, ZERO computer),
if `H ≅ g8[915]` does not locally extend to an `L₂(3)` and has `pGraphMask G H e = 1`, then for
the unique vertices `p₀ ∈ attachClass H e {0, 1}` and `p₅ ∈ attachClass H e {2, 5}`:
1. For EVERY singleton cell `attachClass H e {u}` (`u : Fin 8`, in particular every core cell
   `c ∈ g8915Core = {3, 4, 6, 7}`) and EVERY adjacent pair `x ~ y`, **`¬ (G.Adj x p₀ ∧ G.Adj y p₅)`**;
2. For EVERY core cell `c ∈ g8915Core = {3, 4, 6, 7}`, there exist unique `x ∈ attachClass H e {c}`
   adjacent to `p₀` and unique `y ∈ attachClass H e {c}` adjacent to `p₅`, and they are
   **distinct and non-adjacent** (`x ≠ y ∧ ¬ G.Adj x y`), uniquely pinning the `3f_4f_6f_7f`
   non-mate configuration (`1/16` surviving branch per orbit, ruling out all `15/16` = `45/48`
   `mask 1` `D₄` `K₂`-mate branches). -/
theorem conway99_g8915_mask1_d4_k2_mate_exclusion (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    (hmask : pGraphMask G H e = 1)
    {p₀ p₅ : V} (hp₀ : p₀ ∈ attachClass H e {0, 1}) (hp₅ : p₅ ∈ attachClass H e {2, 5}) :
    (∀ u : Fin 8, ∀ x ∈ attachClass H e {u}, ∀ y ∈ attachClass H e {u},
      G.Adj x y → ¬ (G.Adj x p₀ ∧ G.Adj y p₅)) ∧
    (∀ c ∈ g8915Core, ∃ x ∈ attachClass H e {c}, ∃ y ∈ attachClass H e {c},
      G.neighborFinset p₀ ∩ attachClass H e {c} = {x} ∧
      G.neighborFinset p₅ ∩ attachClass H e {c} = {y} ∧
      x ≠ y ∧ ¬ G.Adj x y) := by
  have hm0 : pGraphMask G H e = pSingleBitMask 0 := hmask
  obtain ⟨hp0P, hp5P, hp05⟩ := singleBitMask_edge_adj hG e hNoLocalL23 hm0 hp₀ hp₅
  obtain ⟨_, hno_adj, _, _, _, _, hcore1⟩ :=
    conway99_g8915_mask1_no_sp_sq_edges hG e hNoLocalL23 hmask hp₀ hp₅
  obtain ⟨_, _, hDisjS, _, _, _, _, _⟩ :=
    conway99_g8915_sp_sq_pointwise_lock hG e hNoLocalL23 hp0P hp5P hp05
  refine ⟨?_, ?_⟩
  · intro u x hx y hy hxy ⟨hxp0, hyp5⟩
    have hxD : x ∈ g8915D34 H e :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, by rw [(Finset.mem_filter.mp hx).2, Finset.card_singleton]⟩
    have hyD : y ∈ g8915D34 H e :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, by rw [(Finset.mem_filter.mp hy).2, Finset.card_singleton]⟩
    have hxS : x ∈ g8915S G H e p₀ :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxp0.symm, hxD⟩
    have hyS : y ∈ g8915S G H e p₅ :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hyp5.symm, hyD⟩
    exact hno_adj x hxS y hyS hxy
  · intro c hc
    obtain ⟨hc0, hc5⟩ := hcore1 c hc
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc0
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hc5
    have hx_mem : x ∈ G.neighborFinset p₀ ∩ attachClass H e {c} := by rw [hx_eq]; simp
    have hy_mem : y ∈ G.neighborFinset p₅ ∩ attachClass H e {c} := by rw [hy_eq]; simp
    obtain ⟨hp0x, hxc⟩ := Finset.mem_inter.mp hx_mem
    obtain ⟨hp5y, hyc⟩ := Finset.mem_inter.mp hy_mem
    have hxS : x ∈ g8915S G H e p₀ := Finset.mem_inter.mpr
      ⟨hp0x, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxc).1, by rw [(Finset.mem_filter.mp hxc).2, Finset.card_singleton]⟩⟩
    have hyS : y ∈ g8915S G H e p₅ := Finset.mem_inter.mpr
      ⟨hp5y, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyc).1, by rw [(Finset.mem_filter.mp hyc).2, Finset.card_singleton]⟩⟩
    have hxy_ne : x ≠ y := fun h => Finset.disjoint_left.mp hDisjS hxS (h ▸ hyS)
    exact ⟨x, hxc, y, hyc, hx_eq, hy_eq, hxy_ne, hno_adj x hxS y hyS⟩

/-- **`mask 1` Exact `4 × 4` Perfect Matchings (`conway99_g8915_mask1_open_w0_perfect_matching`):**
On `mask 1`, `E(S_open(p₀, p₅), B)` (`N(p₀) ∩ D₄ ↔ (N(p₅) \ N(p₀)) ∩ W₀`) and
`E(S_open(p₅, p₀), A)` (`N(p₅) ∩ D₄ ↔ (N(p₀) \ N(p₅)) ∩ W₀`) are exact `4 × 4` perfect matchings. -/
theorem conway99_g8915_mask1_open_w0_perfect_matching (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    (hmask : pGraphMask G H e = 1)
    {p₀ p₅ : V} (hp₀ : p₀ ∈ attachClass H e {0, 1}) (hp₅ : p₅ ∈ attachClass H e {2, 5}) :
    let Open0 := g8915SOpen G H e p₀ p₅
    let Open5 := g8915SOpen G H e p₅ p₀
    let A := g8915W0Only G H e p₀ p₅
    let B := g8915W0Only G H e p₅ p₀
    Open0.card = 4 ∧ B.card = 4 ∧ Open5.card = 4 ∧ A.card = 4 ∧
    (∀ x ∈ Open0, (G.neighborFinset x ∩ B).card = 1) ∧
    (∀ w ∈ B, (G.neighborFinset w ∩ Open0).card = 1) ∧
    (∀ y ∈ Open5, (G.neighborFinset y ∩ A).card = 1) ∧
    (∀ w ∈ A, (G.neighborFinset w ∩ Open5).card = 1) := by
  have hm0 : pGraphMask G H e = pSingleBitMask 0 := hmask
  obtain ⟨hp0P, hp5P, hp05⟩ := singleBitMask_edge_adj hG e hNoLocalL23 hm0 hp₀ hp₅
  obtain ⟨_, hno_adj, _, _, _, _, _⟩ :=
    conway99_g8915_mask1_no_sp_sq_edges hG e hNoLocalL23 hmask hp₀ hp₅
  obtain ⟨_, hOpen0_4, hB4, _⟩ :=
    (conway99_g8915_sp_sq_exact_by_mask hG e hNoLocalL23 hm0 hp₀ hp₅).2.1 rfl
  obtain ⟨_, _, _, hA_card, _, _, hOpen0_pt, hB_pt⟩ :=
    conway99_g8915_sp_sq_pointwise_lock hG e hNoLocalL23 hp0P hp5P hp05
  obtain ⟨_, _, _, _, _, _, hOpen5_pt, hA_pt⟩ :=
    conway99_g8915_sp_sq_pointwise_lock hG e hNoLocalL23 hp5P hp0P hp05.symm
  obtain ⟨_, hEq50, hlock50, _, _⟩ :=
    conway99_g8915_sp_sq_cross_edge_lock hG e hNoLocalL23 hp5P hp0P hp05.symm
  have hA4 : (g8915W0Only G H e p₀ p₅).card = 4 := by
    rw [hA_card, (Finset.mem_filter.mp hp₀).2, (Finset.mem_filter.mp hp₅).2]; decide
  have hzero50 : dirEdgeCount G (g8915S G H e p₅) (g8915S G H e p₀) = 0 := by
    rw [dirEdgeCount_comm]
    exact ((conway99_g8915_sp_sq_exact_by_mask hG e hNoLocalL23 hm0 hp₀ hp₅).2.1 rfl).2.2.2
  have hOpen5_4 : (g8915SOpen G H e p₅ p₀).card = 4 := by omega
  refine ⟨hOpen0_4, hB4, hOpen5_4, hA4, ?_, fun w hw => (hB_pt w hw).1, ?_, fun w hw => (hA_pt w hw).1⟩
  · intro x hx
    have hxS : x ∈ g8915S G H e p₀ := (Finset.mem_filter.mp hx).1
    have h0 : (G.neighborFinset x ∩ g8915S G H e p₅).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
        hno_adj x hxS y (Finset.mem_inter.mp hy).2
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hy).1))
    have h1 := hOpen0_pt x hx
    omega
  · intro y hy
    have hyS : y ∈ g8915S G H e p₅ := (Finset.mem_filter.mp hy).1
    have h0 : (G.neighborFinset y ∩ g8915S G H e p₀).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
        hno_adj x (Finset.mem_inter.mp hx).2 y hyS
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hx).1).symm)
    have h1 := hOpen5_pt y hy
    omega

/-- **`mask 2` Orbit (`{2, 4, 32, 64}`) Unique Cross-Edge Saturation & `5 × 5` Perfect Matchings
(`conway99_g8915_mask2_unique_cross_edge_saturation`):**
On every `C₄`-edge mask `j ∈ {1, 2, 5, 6}`, there exists a **unique** edge `(x₀, y₀) ∈ S(p) × S(q)`
(`G.Adj x₀ y₀`); every other pair in `S(p) × S(q)` is non-adjacent (forcing all `25` edges between
`S(p) \ {x₀}` and `S(q) \ {y₀}` to be `FALSE`), and `E(S(p) \ {x₀}, B)` and `E(S(q) \ {y₀}, A)` are
exact `5 × 5` perfect matchings. -/
theorem conway99_g8915_mask2_unique_cross_edge_saturation (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    {j : Fin 7} (hj : j ∈ ({1, 2, 5, 6} : Finset (Fin 7)))
    (hmask : pGraphMask G H e = pSingleBitMask j)
    {p q : V} (hp : p ∈ attachClass H e (pEdgePair j).1)
    (hq : q ∈ attachClass H e (pEdgePair j).2) :
    let Sp := g8915S G H e p
    let Sq := g8915S G H e q
    let A := g8915W0Only G H e p q
    let B := g8915W0Only G H e q p
    ∃ x₀ ∈ Sp, ∃ y₀ ∈ Sq,
      G.Adj x₀ y₀ ∧
      (∀ x ∈ Sp, ∀ y ∈ Sq, G.Adj x y ↔ x = x₀ ∧ y = y₀) ∧
      (∀ x ∈ Sp.erase x₀, (G.neighborFinset x ∩ B).card = 1) ∧
      (∀ w ∈ B, (G.neighborFinset w ∩ Sp.erase x₀).card = 1) ∧
      (∀ y ∈ Sq.erase y₀, (G.neighborFinset y ∩ A).card = 1) ∧
      (∀ w ∈ A, (G.neighborFinset w ∩ Sq.erase y₀).card = 1) := by
  let Sp := g8915S G H e p
  let Sq := g8915S G H e q
  let A := g8915W0Only G H e p q
  let B := g8915W0Only G H e q p
  obtain ⟨hpP, hqP, hpq⟩ := singleBitMask_edge_adj hG e hNoLocalL23 hmask hp hq
  obtain ⟨_, hOpenP_eq, _, _, hdir1⟩ :=
    (conway99_g8915_sp_sq_exact_by_mask hG e hNoLocalL23 hmask hp hq).2.2.1 hj
  obtain ⟨_, hSq6, _, hA_card, _, _, hOpenP_pt, hB_pt⟩ :=
    conway99_g8915_sp_sq_pointwise_lock hG e hNoLocalL23 hpP hqP hpq
  obtain ⟨_, _, _, _, _, _, hOpenQ_pt, hA_pt⟩ :=
    conway99_g8915_sp_sq_pointwise_lock hG e hNoLocalL23 hqP hpP hpq.symm
  obtain ⟨_, hEqQP, hlockQP, _, _⟩ :=
    conway99_g8915_sp_sq_cross_edge_lock hG e hNoLocalL23 hqP hpP hpq.symm
  change g8915SOpen G H e p q = Sp at hOpenP_eq
  change dirEdgeCount G Sp Sq = 1 at hdir1
  change Sq.card = 6 at hSq6
  change A.card = 4 + (attachSet e p ∩ attachSet e q).card at hA_card
  change ∀ x ∈ g8915SOpen G H e p q, (G.neighborFinset x ∩ B).card + (G.neighborFinset x ∩ Sq).card = 1 at hOpenP_pt
  change ∀ y ∈ g8915SOpen G H e q p, (G.neighborFinset y ∩ A).card + (G.neighborFinset y ∩ Sp).card = 1 at hOpenQ_pt
  change dirEdgeCount G Sq Sp = dirEdgeCount G (g8915SOpen G H e q p) (g8915SOpen G H e p q) at hEqQP
  change dirEdgeCount G (g8915SOpen G H e q p) (g8915SOpen G H e p q) + A.card =
    (g8915SOpen G H e q p).card at hlockQP
  have hA5 : A.card = 5 := by
    rw [hA_card, (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2, pEdgePair_inter_card j]
    simp [hj]
  have hdir1_qp : dirEdgeCount G Sq Sp = 1 := by rw [dirEdgeCount_comm]; exact hdir1
  have hOpenQ_eq : g8915SOpen G H e q p = Sq :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hpos : 0 < ∑ x ∈ Sp, (G.neighborFinset x ∩ Sq).card := by change 0 < dirEdgeCount G Sp Sq; omega
  obtain ⟨x₀, hx₀, hx₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
  obtain ⟨y₀, hy₀N⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hx₀_pos)
  obtain ⟨hx₀y₀, hy₀⟩ := Finset.mem_inter.mp hy₀N
  have hx₀y₀' : G.Adj x₀ y₀ := (SimpleGraph.mem_neighborFinset G _ _).mp hx₀y₀
  have huniq : ∀ x ∈ Sp, ∀ y ∈ Sq, G.Adj x y ↔ x = x₀ ∧ y = y₀ := by
    intro x hx y hy
    constructor
    · intro hxy
      have hxs : 1 ≤ (G.neighborFinset x ∩ Sq).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxy, hy⟩⟩
      have hx_eq : x = x₀ := by
        by_contra hne
        have hsub2 : ({x, x₀} : Finset V) ⊆ Sp := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset (f := fun z => (G.neighborFinset z ∩ Sq).card) hsub2
        rw [Finset.sum_pair hne] at hle
        change _ ≤ dirEdgeCount G Sp Sq at hle
        omega
      subst hx_eq
      have hle1 : (G.neighborFinset x ∩ Sq).card ≤ 1 := by
        have h1 := hOpenP_pt x (hOpenP_eq.symm ▸ hx); omega
      have hy_eq : y = y₀ := Finset.card_le_one.mp hle1 y
        (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxy, hy⟩) y₀ hy₀N
      exact ⟨rfl, hy_eq⟩
    · rintro ⟨rfl, rfl⟩; exact hx₀y₀'
  have hx₀B0 : (G.neighborFinset x₀ ∩ B).card = 0 := by
    have h1 := hOpenP_pt x₀ (hOpenP_eq.symm ▸ hx₀)
    have hge1 : 1 ≤ (G.neighborFinset x₀ ∩ Sq).card :=
      Finset.card_pos.mpr ⟨y₀, hy₀N⟩
    omega
  have hy₀A0 : (G.neighborFinset y₀ ∩ A).card = 0 := by
    have h1 := hOpenQ_pt y₀ (hOpenQ_eq.symm ▸ hy₀)
    have hge1 : 1 ≤ (G.neighborFinset y₀ ∩ Sp).card :=
      Finset.card_pos.mpr ⟨x₀, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hx₀y₀'.symm, hx₀⟩⟩
    omega
  refine ⟨x₀, hx₀, y₀, hy₀, hx₀y₀', huniq, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hne, hxSp⟩ := Finset.mem_erase.mp hx
    have h0 : (G.neighborFinset x ∩ Sq).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
        hne (((huniq x hxSp y (Finset.mem_inter.mp hy).2).mp
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hy).1)).1))
    have h1 := hOpenP_pt x (hOpenP_eq.symm ▸ hxSp)
    change (G.neighborFinset x ∩ B).card = 1
    omega
  · intro w hw
    have hnot : x₀ ∉ G.neighborFinset w ∩ Sp := fun hm => by
      have hw_in : w ∈ G.neighborFinset x₀ ∩ B :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hm).1).symm, hw⟩
      rw [Finset.card_eq_zero.mp hx₀B0] at hw_in; exact Finset.notMem_empty _ hw_in
    have hEqE : G.neighborFinset w ∩ Sp.erase x₀ = G.neighborFinset w ∩ Sp := by
      ext z; simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => hnot (h ▸ Finset.mem_inter.mpr ⟨h1, h2⟩), h2⟩⟩
    rw [hEqE, (hB_pt w hw).2]; exact (hB_pt w hw).1
  · intro y hy
    obtain ⟨hne, hySq⟩ := Finset.mem_erase.mp hy
    have h0 : (G.neighborFinset y ∩ Sp).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
        hne (((huniq x (Finset.mem_inter.mp hx).2 y hySq).mp
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hx).1).symm).2))
    have h1 := hOpenQ_pt y (hOpenQ_eq.symm ▸ hySq)
    change (G.neighborFinset y ∩ A).card = 1
    omega
  · intro w hw
    have hnot : y₀ ∉ G.neighborFinset w ∩ Sq := fun hm => by
      have hw_in : w ∈ G.neighborFinset y₀ ∩ A :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hm).1).symm, hw⟩
      rw [Finset.card_eq_zero.mp hy₀A0] at hw_in; exact Finset.notMem_empty _ hw_in
    have hEqE : G.neighborFinset w ∩ Sq.erase y₀ = G.neighborFinset w ∩ Sq := by
      ext z; simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => hnot (h ▸ Finset.mem_inter.mpr ⟨h1, h2⟩), h2⟩⟩
    rw [hEqE, (hA_pt w hw).2]; exact (hA_pt w hw).1

/-- **`mask 8` Orbit (`{8, 16}`) Two-Edge Saturation & `4 × 4` Perfect Matchings
(`conway99_g8915_mask8_two_cross_edges_saturation`):**
On every diagonal-edge mask `j ∈ {3, 4}`, `e(S(p), S(q)) = 2`. Whenever two vertex-disjoint
cross-edges `x₁ ~ y₁` and `x₂ ~ y₂` occur (`x₁ ≠ x₂ ∈ S(p)`, `y₁ ≠ y₂ ∈ S(q)` — e.g. two `D₄`
`K₂`-mates as in `mask8 C4m_C6m`), they saturate `e = 2`, forcing every other pair in
`S(p) × S(q)` (including all `16` cross-edges between `S(p) \ {x₁, x₂}` and `S(q) \ {y₁, y₂}`) to
be non-adjacent and forcing exact `4 × 4` perfect matchings `S(p) \ {x₁, x₂} ↔ B` and
`S(q) \ {y₁, y₂} ↔ A`. -/
theorem conway99_g8915_mask8_two_cross_edges_saturation (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    {j : Fin 7} (hj : j ∈ ({3, 4} : Finset (Fin 7)))
    (hmask : pGraphMask G H e = pSingleBitMask j)
    {p q : V} (hp : p ∈ attachClass H e (pEdgePair j).1)
    (hq : q ∈ attachClass H e (pEdgePair j).2)
    {x₁ x₂ y₁ y₂ : V} (hx₁ : x₁ ∈ g8915S G H e p) (hx₂ : x₂ ∈ g8915S G H e p) (hx12 : x₁ ≠ x₂)
    (hy₁ : y₁ ∈ g8915S G H e q) (hy₂ : y₂ ∈ g8915S G H e q)
    (he1 : G.Adj x₁ y₁) (he2 : G.Adj x₂ y₂) :
    let Sp := g8915S G H e p
    let Sq := g8915S G H e q
    let A := g8915W0Only G H e p q
    let B := g8915W0Only G H e q p
    dirEdgeCount G Sp Sq = 2 ∧
    y₁ ≠ y₂ ∧
    (∀ x ∈ Sp, ∀ y ∈ Sq, G.Adj x y ↔ (x = x₁ ∧ y = y₁) ∨ (x = x₂ ∧ y = y₂)) ∧
    (∀ x ∈ (Sp.erase x₁).erase x₂, (G.neighborFinset x ∩ B).card = 1) ∧
    (∀ w ∈ B, (G.neighborFinset w ∩ (Sp.erase x₁).erase x₂).card = 1) ∧
    (∀ y ∈ (Sq.erase y₁).erase y₂, (G.neighborFinset y ∩ A).card = 1) ∧
    (∀ w ∈ A, (G.neighborFinset w ∩ (Sq.erase y₁).erase y₂).card = 1) := by
  let Sp := g8915S G H e p
  let Sq := g8915S G H e q
  let A := g8915W0Only G H e p q
  let B := g8915W0Only G H e q p
  obtain ⟨hpP, hqP, hpq⟩ := singleBitMask_edge_adj hG e hNoLocalL23 hmask hp hq
  obtain ⟨_, hOpenP_eq, _, _, hdir2⟩ :=
    (conway99_g8915_sp_sq_exact_by_mask hG e hNoLocalL23 hmask hp hq).2.2.2 hj
  obtain ⟨_, hSq6, _, hA_card, _, _, hOpenP_pt, hB_pt⟩ :=
    conway99_g8915_sp_sq_pointwise_lock hG e hNoLocalL23 hpP hqP hpq
  obtain ⟨_, _, _, _, _, _, hOpenQ_pt, hA_pt⟩ :=
    conway99_g8915_sp_sq_pointwise_lock hG e hNoLocalL23 hqP hpP hpq.symm
  obtain ⟨_, hEqQP, hlockQP, _, _⟩ :=
    conway99_g8915_sp_sq_cross_edge_lock hG e hNoLocalL23 hqP hpP hpq.symm
  change g8915SOpen G H e p q = Sp at hOpenP_eq
  change dirEdgeCount G Sp Sq = 2 at hdir2
  change Sq.card = 6 at hSq6
  change A.card = 4 + (attachSet e p ∩ attachSet e q).card at hA_card
  change ∀ x ∈ g8915SOpen G H e p q, (G.neighborFinset x ∩ B).card + (G.neighborFinset x ∩ Sq).card = 1 at hOpenP_pt
  change ∀ y ∈ g8915SOpen G H e q p, (G.neighborFinset y ∩ A).card + (G.neighborFinset y ∩ Sp).card = 1 at hOpenQ_pt
  change dirEdgeCount G Sq Sp = dirEdgeCount G (g8915SOpen G H e q p) (g8915SOpen G H e p q) at hEqQP
  change dirEdgeCount G (g8915SOpen G H e q p) (g8915SOpen G H e p q) + A.card =
    (g8915SOpen G H e q p).card at hlockQP
  have hjnotC4 : j ∉ ({1, 2, 5, 6} : Finset (Fin 7)) :=
    (by decide : ∀ k : Fin 7, k ∈ ({3, 4} : Finset (Fin 7)) → k ∉ ({1, 2, 5, 6} : Finset (Fin 7))) j hj
  have hA4 : A.card = 4 := by
    rw [hA_card, (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2, pEdgePair_inter_card j]
    simp [hjnotC4]
  have hdir2_qp : dirEdgeCount G Sq Sp = 2 := by rw [dirEdgeCount_comm]; exact hdir2
  have hOpenQ_eq : g8915SOpen G H e q p = Sq :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hx1_ge : 1 ≤ (G.neighborFinset x₁ ∩ Sq).card :=
    Finset.card_pos.mpr ⟨y₁, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr he1, hy₁⟩⟩
  have hx2_ge : 1 ≤ (G.neighborFinset x₂ ∩ Sq).card :=
    Finset.card_pos.mpr ⟨y₂, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr he2, hy₂⟩⟩
  have huniq : ∀ x ∈ Sp, ∀ y ∈ Sq, G.Adj x y ↔ (x = x₁ ∧ y = y₁) ∨ (x = x₂ ∧ y = y₂) := by
    intro x hx y hy
    constructor
    · intro hxy
      have hxs : 1 ≤ (G.neighborFinset x ∩ Sq).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxy, hy⟩⟩
      have hx_or : x = x₁ ∨ x = x₂ := by
        by_contra hneither
        push Not at hneither
        have hsub3 : ({x, x₁, x₂} : Finset V) ⊆ Sp := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset (f := fun z => (G.neighborFinset z ∩ Sq).card) hsub3
        have hnx : x ∉ ({x₁, x₂} : Finset V) := by simp [hneither.1, hneither.2]
        rw [Finset.sum_insert hnx, Finset.sum_pair hx12] at hle
        change _ ≤ dirEdgeCount G Sp Sq at hle
        omega
      rcases hx_or with rfl | rfl
      · have hle1 : (G.neighborFinset x ∩ Sq).card ≤ 1 := by
          have h1 := hOpenP_pt x (hOpenP_eq.symm ▸ hx); omega
        have hy_eq : y = y₁ := Finset.card_le_one.mp hle1 y
          (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxy, hy⟩) y₁
          (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr he1, hy₁⟩)
        exact Or.inl ⟨rfl, hy_eq⟩
      · have hle1 : (G.neighborFinset x ∩ Sq).card ≤ 1 := by
          have h1 := hOpenP_pt x (hOpenP_eq.symm ▸ hx); omega
        have hy_eq : y = y₂ := Finset.card_le_one.mp hle1 y
          (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxy, hy⟩) y₂
          (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr he2, hy₂⟩)
        exact Or.inr ⟨rfl, hy_eq⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact he1
      · exact he2
  have hx1B0 : (G.neighborFinset x₁ ∩ B).card = 0 := by
    have h1 := hOpenP_pt x₁ (hOpenP_eq.symm ▸ hx₁); omega
  have hx2B0 : (G.neighborFinset x₂ ∩ B).card = 0 := by
    have h1 := hOpenP_pt x₂ (hOpenP_eq.symm ▸ hx₂); omega
  have hy1A0 : (G.neighborFinset y₁ ∩ A).card = 0 := by
    have h1 := hOpenQ_pt y₁ (hOpenQ_eq.symm ▸ hy₁)
    have hge1 : 1 ≤ (G.neighborFinset y₁ ∩ Sp).card :=
      Finset.card_pos.mpr ⟨x₁, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr he1.symm, hx₁⟩⟩
    omega
  have hy2A0 : (G.neighborFinset y₂ ∩ A).card = 0 := by
    have h1 := hOpenQ_pt y₂ (hOpenQ_eq.symm ▸ hy₂)
    have hge1 : 1 ≤ (G.neighborFinset y₂ ∩ Sp).card :=
      Finset.card_pos.mpr ⟨x₂, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr he2.symm, hx₂⟩⟩
    omega
  have hy12 : y₁ ≠ y₂ := by
    rintro rfl
    have hle1 : (G.neighborFinset y₁ ∩ Sp).card ≤ 1 := by
      have h1 := hOpenQ_pt y₁ (hOpenQ_eq.symm ▸ hy₁); omega
    exact hx12 (Finset.card_le_one.mp hle1 x₁
      (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr he1.symm, hx₁⟩) x₂
      (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr he2.symm, hx₂⟩))
  refine ⟨hdir2, hy12, huniq, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hne2, hx'⟩ := Finset.mem_erase.mp hx
    obtain ⟨hne1, hxSp⟩ := Finset.mem_erase.mp hx'
    have h0 : (G.neighborFinset x ∩ Sq).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy => by
        rcases (huniq x hxSp y (Finset.mem_inter.mp hy).2).mp
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hy).1) with ⟨h, _⟩ | ⟨h, _⟩
        · exact hne1 h
        · exact hne2 h)
    have h1 := hOpenP_pt x (hOpenP_eq.symm ▸ hxSp)
    change (G.neighborFinset x ∩ B).card = 1
    omega
  · intro w hw
    have hnot1 : x₁ ∉ G.neighborFinset w ∩ Sp := fun hm => by
      have hw_in : w ∈ G.neighborFinset x₁ ∩ B :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hm).1).symm, hw⟩
      rw [Finset.card_eq_zero.mp hx1B0] at hw_in; exact Finset.notMem_empty _ hw_in
    have hnot2 : x₂ ∉ G.neighborFinset w ∩ Sp := fun hm => by
      have hw_in : w ∈ G.neighborFinset x₂ ∩ B :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hm).1).symm, hw⟩
      rw [Finset.card_eq_zero.mp hx2B0] at hw_in; exact Finset.notMem_empty _ hw_in
    have hEqE : G.neighborFinset w ∩ (Sp.erase x₁).erase x₂ = G.neighborFinset w ∩ Sp := by
      ext z; simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨h1, _, _, h2⟩ => ⟨h1, h2⟩,
             fun ⟨h1, h2⟩ => ⟨h1, fun h => hnot2 (h ▸ Finset.mem_inter.mpr ⟨h1, h2⟩),
               fun h => hnot1 (h ▸ Finset.mem_inter.mpr ⟨h1, h2⟩), h2⟩⟩
    rw [hEqE, (hB_pt w hw).2]; exact (hB_pt w hw).1
  · intro y hy
    obtain ⟨hne2, hy'⟩ := Finset.mem_erase.mp hy
    obtain ⟨hne1, hySq⟩ := Finset.mem_erase.mp hy'
    have h0 : (G.neighborFinset y ∩ Sp).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
        rcases (huniq x (Finset.mem_inter.mp hx).2 y hySq).mp
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hx).1).symm with ⟨_, h⟩ | ⟨_, h⟩
        · exact hne1 h
        · exact hne2 h)
    have h1 := hOpenQ_pt y (hOpenQ_eq.symm ▸ hySq)
    change (G.neighborFinset y ∩ A).card = 1
    omega
  · intro w hw
    have hnot1 : y₁ ∉ G.neighborFinset w ∩ Sq := fun hm => by
      have hw_in : w ∈ G.neighborFinset y₁ ∩ A :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hm).1).symm, hw⟩
      rw [Finset.card_eq_zero.mp hy1A0] at hw_in; exact Finset.notMem_empty _ hw_in
    have hnot2 : y₂ ∉ G.neighborFinset w ∩ Sq := fun hm => by
      have hw_in : w ∈ G.neighborFinset y₂ ∩ A :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hm).1).symm, hw⟩
      rw [Finset.card_eq_zero.mp hy2A0] at hw_in; exact Finset.notMem_empty _ hw_in
    have hEqE : G.neighborFinset w ∩ (Sq.erase y₁).erase y₂ = G.neighborFinset w ∩ Sq := by
      ext z; simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨h1, _, _, h2⟩ => ⟨h1, h2⟩,
             fun ⟨h1, h2⟩ => ⟨h1, fun h => hnot2 (h ▸ Finset.mem_inter.mpr ⟨h1, h2⟩),
               fun h => hnot1 (h ▸ Finset.mem_inter.mpr ⟨h1, h2⟩), h2⟩⟩
    rw [hEqE, (hA_pt w hw).2]; exact (hA_pt w hw).1

end MaskEvaluationsAndExclusions

end Graphs.Conway99
