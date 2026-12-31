import Graphs.Conway99.G8915Profile1

/-!
# 4-Line Pure-Integer Collapse of `g8[915]` Profile 1: `|E(P)| = 1`, `W₀ = 13 K₁`, & `3` Orbits

Building on `Graphs.Conway99.G8915Profile1`, this module formalizes the Wave-30 / `IDEAS.md` v3
4-line pure-integer theorem (`conway99_g8915_unique_p_edge_and_w0_indep`) — requiring **ZERO
Rayleigh inequality, ZERO floating point, and ZERO automorphism-group assumption**:

**In ANY Conway-99 graph `G = srg(99, 14, 1, 2)` with `#L₂(3) = 0`, every induced
`H ≅ g8[915] = L₂(3) − v` satisfies:**
1. **Pointwise `W₀` degree identity (`g8915_w0_pdeg_eq_two_add_w0deg`):**
   For every `w ∈ W₀ = attachClass H e ∅` (`|W₀| = 13`), `d_P(w) = 2 + d_{W₀}(w)`.
2. **4-line Cauchy–Schwarz collapse (`conway99_g8915_unique_p_edge_and_w0_indep`):**
   Double-counting ordered distinct pairs `(p, q)` in `P` (`|P| = 6`) with common neighbor `w ∈ W₀`
   using `d_P(w)(d_P(w) − 1) = 2 + 4 d_{W₀}(w) + d_{W₀}(w)(d_{W₀}(w) − 1)` and
   `∑_{w ∈ W₀} d_{W₀}(w) = 2 |E(P)| − 2` yields:
   `18 + 8 |E(P)| + ∑_{w ∈ W₀} d_{W₀}(w)(d_{W₀}(w) − 1) ≤ 60 − 24 − 2 |E(P)| = 36 − 2 |E(P)|`,
   i.e., **`5 |E(P)| + ∑_{w ∈ W₀} C(d_{W₀}(w), 2) ≤ 9`**.
   Combined with `1 ≤ |E(P)|`, this forces unconditionally:
   - **`|E(P)| = 1`** (unique edge in `P`),
   - **`e(W₀, W₀) = 0`** (`W₀` is an **independent set of size `13`**!), and
   - **`|N(w) ∩ P| = 2`** for EVERY `w ∈ W₀`.
3. **Collapse from `11` orbits (`27 / 128`) to `3` orbits (`7 / 128`: `mask ∈ {1, 2, 8}`)**
   (`pGraph_unique_edge_masks_counts`, `conway99_g8915_pgraph_three_orbits`).
4. **Exact `P` common-neighbor law in `D₃ ∪ D₄` (`conway99_g8915_p_common_neighbors_in_singletons`):**
   For every `p ∈ P`, `∑_{q ∈ P \ {p}} |N(p) ∩ N(q) ∩ (D₃ ∪ D₄)| = 2 − 2 deg_P(p)`.
   In particular, the two endpoints `p*, q*` of the unique edge of `P` share **ZERO** common
   neighbors with ANY other `P`-vertex across all `72` singletons `D₃ ∪ D₄`!
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Pure `Fin 128` Combinatorics of the `7` Unique-Edge Masks (`3` Orbits) -/

section G8915UniquePEdgeComb

/-- The exact `7` single-edge `P`-graph masks (`|E(P)| = 1`): `{1, 2, 4, 8, 16, 32, 64}`. -/
def uniquePEdgeMasks7 : Finset (Fin 128) :=
  {1, 2, 4, 8, 16, 32, 64}

/-- The exact `3` surviving `Aut(g8[915])`-orbits of `P`-graphs (`mask ∈ {1, 2, 8}`):
- `1`: `({0, 1}, {2, 5})` (`1` graph),
- `2`: `({0, 2}, {1, 2})` (`4` `C₄`-edge graphs),
- `8`: `({0, 2}, {1, 5})` (`2` diagonal-edge graphs). -/
def uniquePEdgeOrbits3 : Finset (Fin 128) :=
  {1, 2, 8}

private def maskOfBits' (b0 b1 b2 b3 b4 b5 b6 : Bool) : Fin 128 :=
  ⟨(if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0) +
   8 * (if b3 then 1 else 0) + 16 * (if b4 then 1 else 0) + 32 * (if b5 then 1 else 0) +
   64 * (if b6 then 1 else 0), by
    have h : ∀ b : Bool, (if b then 1 else 0) ≤ 1 := fun b => by cases b <;> decide
    have h0 := h b0; have h1 := h b1; have h2 := h b2; have h3 := h b3
    have h4 := h b4; have h5 := h b5; have h6 := h b6
    omega⟩

private lemma forall_fin128_iff' (P : Fin 128 → Prop) :
    (∀ m : Fin 128, P m) ↔
      ∀ b0 b1 b2 b3 b4 b5 b6 : Bool, P (maskOfBits' b0 b1 b2 b3 b4 b5 b6) := by
  constructor
  · intro h b0 b1 b2 b3 b4 b5 b6; exact h _
  · intro h m
    have heq : m = maskOfBits' (decide (m.val % 2 = 1)) (decide ((m.val / 2) % 2 = 1))
        (decide ((m.val / 4) % 2 = 1)) (decide ((m.val / 8) % 2 = 1))
        (decide ((m.val / 16) % 2 = 1)) (decide ((m.val / 32) % 2 = 1))
        (decide ((m.val / 64) % 2 = 1)) := by
      apply Fin.ext
      dsimp only [maskOfBits']
      have hbit : ∀ k : ℕ, (if decide (k % 2 = 1) = true then 1 else 0) = k % 2 := fun k => by
        by_cases hk : k % 2 = 1
        · simp [hk]
        · simp [hk]; omega
      rw [hbit m.val, hbit (m.val / 2), hbit (m.val / 4), hbit (m.val / 8),
          hbit (m.val / 16), hbit (m.val / 32), hbit (m.val / 64)]
      have hm : m.val < 128 := m.isLt
      omega
    rw [heq]; exact h _ _ _ _ _ _ _

/-- **Exact Combinatorial Classification of `|E(P)| = 1` Masks (`7 / 128`, `3` Orbits):**
The masks with `pEdgeCount m = 1` are precisely `uniquePEdgeMasks7` (`card = 7`), falling into
exact `3` `Aut(g8[915])`-orbits `uniquePEdgeOrbits3 = {1, 2, 8}`. -/
theorem pGraph_unique_edge_masks_counts :
    (Finset.univ.filter fun m : Fin 128 => pEdgeCount m = 1) = uniquePEdgeMasks7 ∧
    uniquePEdgeMasks7.card = 7 ∧
    uniquePEdgeMasks7.image pMaskOrbMin = uniquePEdgeOrbits3 ∧
    uniquePEdgeOrbits3.card = 3 ∧
    ∀ m ∈ uniquePEdgeMasks7, ∃ g : Fin 8, pullPMask g m ∈ uniquePEdgeOrbits3 := by
  have heq : (Finset.univ.filter fun m : Fin 128 => pEdgeCount m = 1) = uniquePEdgeMasks7 := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    revert m; rw [forall_fin128_iff']; decide
  exact ⟨heq, by decide, by decide, by decide, by decide⟩

/-- Indexed `6` rim-pair subsets of `g8[915]`. -/
private def g8915Pair6 (k : Fin 6) : Finset (Fin 8) :=
  match k.val with
  | 0 => {0, 1}
  | 1 => {2, 5}
  | 2 => {0, 2}
  | 3 => {1, 2}
  | 4 => {0, 5}
  | _ => {1, 5}

private lemma g8915Pair6_inj : Function.Injective g8915Pair6 := by
  intro a b h; revert a b h; decide

private lemma g8915Pair6_card2 (k : Fin 6) : (g8915Pair6 k).card = 2 := by
  revert k; decide

private lemma g8915Pair6_row_inter_sum (k : Fin 6) :
    ∑ j ∈ (Finset.univ : Finset (Fin 6)).erase k, (g8915Pair6 k ∩ g8915Pair6 j).card = 4 := by
  revert k; decide

private lemma aut_image_pEdgePair' (g : Fin 8) (j : Fin 7) :
    ((pEdgePair j).1.image (g8915Aut g) = (pEdgePair (autBitPull g j)).1 ∧
     (pEdgePair j).2.image (g8915Aut g) = (pEdgePair (autBitPull g j)).2) ∨
    ((pEdgePair j).1.image (g8915Aut g) = (pEdgePair (autBitPull g j)).2 ∧
     (pEdgePair j).2.image (g8915Aut g) = (pEdgePair (autBitPull g j)).1) := by
  revert g j; decide

private lemma sum_fin6 {α : Type*} [AddCommMonoid α] (f : Fin 6 → α) :
    ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [add_assoc]

private lemma pEdgeMatrix12_sub6_sum (m : Fin 128) :
    (∑ i : Fin 6, ∑ j : Fin 6,
      pEdgeMatrix12 m ⟨i.val + 6, by omega⟩ ⟨j.val + 6, by omega⟩) =
    2 * (pEdgeCount m : ℤ) := by
  have h0 : ∑ j : Fin 6, pEdgeMatrix12 m ⟨(0 : Fin 6).val + 6, by omega⟩ ⟨j.val + 6, by omega⟩ =
      (pBit m 0 : ℤ) := by
    rw [sum_fin6]
    change (0 : ℤ) + (pBit m 0 : ℤ) + 0 + 0 + 0 + 0 = _; ring
  have h1 : ∑ j : Fin 6, pEdgeMatrix12 m ⟨(1 : Fin 6).val + 6, by omega⟩ ⟨j.val + 6, by omega⟩ =
      (pBit m 0 : ℤ) := by
    rw [sum_fin6]
    change (pBit m 0 : ℤ) + 0 + 0 + 0 + 0 + 0 = _; ring
  have h2 : ∑ j : Fin 6, pEdgeMatrix12 m ⟨(2 : Fin 6).val + 6, by omega⟩ ⟨j.val + 6, by omega⟩ =
      (pBit m 1 : ℤ) + (pBit m 2 : ℤ) + (pBit m 3 : ℤ) := by
    rw [sum_fin6]
    change (0 : ℤ) + 0 + 0 + (pBit m 1 : ℤ) + (pBit m 2 : ℤ) + (pBit m 3 : ℤ) = _; ring
  have h3 : ∑ j : Fin 6, pEdgeMatrix12 m ⟨(3 : Fin 6).val + 6, by omega⟩ ⟨j.val + 6, by omega⟩ =
      (pBit m 1 : ℤ) + (pBit m 4 : ℤ) + (pBit m 5 : ℤ) := by
    rw [sum_fin6]
    change (0 : ℤ) + 0 + (pBit m 1 : ℤ) + 0 + (pBit m 4 : ℤ) + (pBit m 5 : ℤ) = _; ring
  have h4 : ∑ j : Fin 6, pEdgeMatrix12 m ⟨(4 : Fin 6).val + 6, by omega⟩ ⟨j.val + 6, by omega⟩ =
      (pBit m 2 : ℤ) + (pBit m 4 : ℤ) + (pBit m 6 : ℤ) := by
    rw [sum_fin6]
    change (0 : ℤ) + 0 + (pBit m 2 : ℤ) + (pBit m 4 : ℤ) + 0 + (pBit m 6 : ℤ) = _; ring
  have h5 : ∑ j : Fin 6, pEdgeMatrix12 m ⟨(5 : Fin 6).val + 6, by omega⟩ ⟨j.val + 6, by omega⟩ =
      (pBit m 3 : ℤ) + (pBit m 5 : ℤ) + (pBit m 6 : ℤ) := by
    rw [sum_fin6]
    change (0 : ℤ) + 0 + (pBit m 3 : ℤ) + (pBit m 5 : ℤ) + (pBit m 6 : ℤ) + 0 = _; ring
  rw [sum_fin6, h0, h1, h2, h3, h4, h5]
  dsimp only [pEdgeCount]
  push_cast
  ring

end G8915UniquePEdgeComb

/-! ### Section 2: 4-Line Pure-Integer Proof of `|E(P)| = 1`, `W₀ = 13 K₁`, & `D₃ ∪ D₄` Disjointness -/

section G8915UniquePEdgeTheory

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The `6`-vertex rim-pair set `P = {v ∈ V \ H : |attachSet e v| = 2}`. -/
def g8915PSet (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) : Finset V :=
  (Finset.univ \ H).filter fun w => (attachSet e w).card = 2

/-- The `72`-vertex singleton set `D₃ ∪ D₄ = {v ∈ V \ H : |attachSet e v| = 1}`. -/
def g8915D34 (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) : Finset V :=
  (Finset.univ \ H).filter fun w => (attachSet e w).card = 1

private lemma card_attachSet_eq_u {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) (w : V) :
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

private lemma pSet_eq_biUnion (hG : IsConway99 G)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    g8915PSet H e = Finset.univ.biUnion fun k : Fin 6 => attachClass H e (g8915Pair6 k) := by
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
          if g8915.Adj x y then 1 else 2) → ∃ k : Fin 6, ({x, y} : Finset (Fin 8)) = g8915Pair6 k := by
      decide
    obtain ⟨k, hk⟩ := hpair a b hab (hvalid a (by rw [hEq]; simp) b (by rw [hEq]; simp) hab)
    exact ⟨k, hwOut, hEq.trans hk⟩
  · rintro ⟨k, hwOut, hk⟩
    exact ⟨hwOut, hk ▸ g8915Pair6_card2 k⟩

private lemma pair6_card1 (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) (k : Fin 6) :
    (attachClass H e (g8915Pair6 k)).card = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, c01, c02, c12, c05, c15, c25, _, _, _, _⟩ :=
    conway99_g8915_unique_profile hG hNoL23 e
  fin_cases k
  · exact c01
  · exact c25
  · exact c02
  · exact c12
  · exact c05
  · exact c15

private lemma pSet_card6 (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    (g8915PSet H e).card = 6 := by
  rw [pSet_eq_biUnion hG e, Finset.card_biUnion]
  · simp [pair6_card1 hG hNoL23 e]
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun w h1 h2 => hne ?_
    exact g8915Pair6_inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- **Vertex-Level `W₀` Degree Identity (`d_P(w) = 2 + d_{W₀}(w)`):**
In ANY Conway-99 graph with `#L₂(3) = 0`, every `w ∈ W₀ = attachClass H e ∅` satisfies
`|N(w) ∩ P| = 2 + |N(w) ∩ W₀|`. -/
theorem g8915_w0_pdeg_eq_two_add_w0deg (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V))
    {w : V} (hw : w ∈ attachClass H e ∅) :
    (G.neighborFinset w ∩ g8915PSet H e).card =
      2 + (G.neighborFinset w ∩ attachClass H e ∅).card := by
  have hwH : w ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
  have hwS : attachSet e w = ∅ := (Finset.mem_filter.mp hw).2
  have hle2 := conway99_g8915_outer_deg_le_two hG hNoL23 ⟨e⟩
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
      rw [card_attachSet_eq_u e v]; exact hle2 v (hN_disj v hv)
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

/-- Exact directed edge count inside `g8915PSet H e`: `dirEdgeCount G P P = 2 * pEdgeCount m`. -/
private lemma dirEdgeCount_pSet_self (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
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
      Disjoint (attachClass H e (g8915Pair6 i)) (attachClass H e (g8915Pair6 j)) := fun i j hne =>
    Finset.disjoint_left.mpr fun w h1 h2 =>
      hne (g8915Pair6_inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  rw [pSet_eq_biUnion hG e, hbi _ hp_disj]
  have hM := fun i j : Fin 6 =>
    g8915_profile1_edgeMatrix12 hG hNoL23 e ⟨i.val + 6, by omega⟩ ⟨j.val + 6, by omega⟩
  have hcls : ∀ i : Fin 6, cls12 H e ⟨i.val + 6, by omega⟩ = attachClass H e (g8915Pair6 i) := by
    intro i; fin_cases i <;> rfl
  have hZ : (∑ i : Fin 6, ∑ j : Fin 6,
      (dirEdgeCount G (attachClass H e (g8915Pair6 i)) (attachClass H e (g8915Pair6 j)) : ℤ)) =
      2 * (pEdgeCount (pGraphMask G H e) : ℤ) := by
    have hrew : ∀ i j : Fin 6,
        (dirEdgeCount G (attachClass H e (g8915Pair6 i)) (attachClass H e (g8915Pair6 j)) : ℤ) =
        pEdgeMatrix12 (pGraphMask G H e) ⟨i.val + 6, by omega⟩ ⟨j.val + 6, by omega⟩ := fun i j => by
      rw [← hcls i, ← hcls j]; exact hM i j
    simp_rw [hrew]
    exact pEdgeMatrix12_sub6_sum (pGraphMask G H e)
  have hN : ((∑ i : Fin 6, ∑ j : Fin 6,
      dirEdgeCount G (attachClass H e (g8915Pair6 i)) (attachClass H e (g8915Pair6 j)) : ℕ) : ℤ) =
      ((2 * pEdgeCount (pGraphMask G H e) : ℕ) : ℤ) := by
    push_cast; exact hZ
  exact Int.ofNat.inj hN

/-- **4-Line Pure-Integer Theorem (`conway99_g8915_unique_p_edge_and_w0_indep`):**
In ANY Conway-99 graph with `#L₂(3) = 0` (ZERO Rayleigh, ZERO floating point, ZERO symmetry
assumption), every induced `H ≅ g8[915] = L₂(3) − v` satisfies:
1. `10 * |E(P)| + ∑_{w ∈ W₀} d_{W₀}(w)(d_{W₀}(w) − 1) ≤ 18` (`5 |E(P)| + ∑ C(d_{W₀}, 2) ≤ 9`),
2. **`|E(P)| = 1`** (`pEdgeCount (pGraphMask G H e) = 1`),
3. **`e(W₀, W₀) = 0`** (`dirEdgeCount G W₀ W₀ = 0`),
4. **`W₀` is an independent set of size `13`** (`∀ x ∈ W₀, ∀ y ∈ W₀, ¬ G.Adj x y`), and
5. **`|N(w) ∩ P| = 2`** for EVERY `w ∈ W₀`. -/
theorem conway99_g8915_unique_p_edge_and_w0_indep (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    let W0 := attachClass H e ∅
    let P := g8915PSet H e
    10 * pEdgeCount (pGraphMask G H e) +
      (∑ w ∈ W0, (G.neighborFinset w ∩ W0).card * ((G.neighborFinset w ∩ W0).card - 1)) ≤ 18 ∧
    pEdgeCount (pGraphMask G H e) = 1 ∧
    dirEdgeCount G W0 W0 = 0 ∧
    (∀ x ∈ W0, ∀ y ∈ W0, ¬ G.Adj x y) ∧
    (∀ w ∈ W0, (G.neighborFinset w ∩ P).card = 2) := by
  let W0 := attachClass H e ∅
  let P := g8915PSet H e
  have hP1 := conway99_g8915_unique_profile hG hNoL23 e
  have hW0_card : W0.card = 13 := hP1.1
  have hP_card : P.card = 6 := pSet_card6 hG hNoL23 e
  obtain ⟨⟨hge1, hW0_dir⟩, _, _⟩ := g8915_profile1_df7_identities hG hNoL23 e
  -- 1. LHS = `18 + 8 |E(P)| + ∑_{w ∈ W0} d_{W0}(w)(d_{W0}(w) - 1)`
  have hLHS : ∑ w ∈ W0, (G.neighborFinset w ∩ P).card * ((G.neighborFinset w ∩ P).card - 1) =
      18 + 8 * pEdgeCount (pGraphMask G H e) +
      ∑ w ∈ W0, (G.neighborFinset w ∩ W0).card * ((G.neighborFinset w ∩ W0).card - 1) := by
    have hpt : ∀ w ∈ W0,
        (G.neighborFinset w ∩ P).card * ((G.neighborFinset w ∩ P).card - 1) =
        2 + 4 * (G.neighborFinset w ∩ W0).card +
          (G.neighborFinset w ∩ W0).card * ((G.neighborFinset w ∩ W0).card - 1) := by
      intro w hw
      rw [g8915_w0_pdeg_eq_two_add_w0deg hG hNoL23 e hw]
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
    rw [hW0_dir]
    omega
  -- 2. Double-count swap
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
  -- 3. Upper bound: `∑_{p ≠ q ∈ P} |N(p) ∩ N(q) ∩ W0| ≤ 36 - 2 |E(P)|`
  have hcn_H : ∀ p q : V,
      (G.neighborFinset p ∩ G.neighborFinset q ∩ H).card =
        (attachSet e p ∩ attachSet e q).card := fun p q => by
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
  have hpair_le : ∀ p ∈ P, ∀ q ∈ P.erase p,
      (G.neighborFinset p ∩ G.neighborFinset q ∩ W0).card +
        (attachSet e p ∩ attachSet e q).card +
        (if G.Adj p q then 1 else 0) ≤ 2 := by
    intro p _ q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hdisj : Disjoint (G.neighborFinset p ∩ G.neighborFinset q ∩ W0)
        (G.neighborFinset p ∩ G.neighborFinset q ∩ H) := by
      refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hw1).2).1).2
        (Finset.mem_inter.mp hw2).2
    have hsub : (G.neighborFinset p ∩ G.neighborFinset q ∩ W0) ∪
        (G.neighborFinset p ∩ G.neighborFinset q ∩ H) ⊆
        G.neighborFinset p ∩ G.neighborFinset q :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcn_H p q] at hle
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
    let rep : Fin 6 → V := fun k => (Finset.card_eq_one.mp (pair6_card1 hG hNoL23 e k)).choose
    have hrep_eq : ∀ k : Fin 6, attachClass H e (g8915Pair6 k) = {rep k} := fun k =>
      (Finset.card_eq_one.mp (pair6_card1 hG hNoL23 e k)).choose_spec
    have hrep_att : ∀ k : Fin 6, attachSet e (rep k) = g8915Pair6 k := fun k =>
      (Finset.mem_filter.mp (by rw [hrep_eq k]; simp : rep k ∈ attachClass H e (g8915Pair6 k))).2
    have hrep_mem : ∀ k : Fin 6, rep k ∈ P := fun k => by
      have hm : rep k ∈ attachClass H e (g8915Pair6 k) := by rw [hrep_eq k]; simp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (hrep_att k).symm ▸ g8915Pair6_card2 k⟩
    have hrep_inj : Function.Injective rep := fun k₁ k₂ h =>
      g8915Pair6_inj (by rw [← hrep_att k₁, ← hrep_att k₂, h])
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
      exact g8915Pair6_row_inter_sum k
    rw [Finset.sum_congr rfl fun k _ => hrow k]; simp
  have hsum_adj : ∑ p ∈ P, ∑ q ∈ P.erase p, (if G.Adj p q then 1 else 0) =
      2 * pEdgeCount (pGraphMask G H e) := by
    rw [← dirEdgeCount_pSet_self hG hNoL23 e]
    unfold dirEdgeCount
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.card_filter]
    congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨⟨_, hqP⟩, hadj⟩ => ⟨hadj, hqP⟩,
           fun ⟨hadj, hqP⟩ => ⟨⟨(G.ne_of_adj hadj).symm, hqP⟩, hadj⟩⟩
  have hineq : 10 * pEdgeCount (pGraphMask G H e) +
      (∑ w ∈ W0, (G.neighborFinset w ∩ W0).card * ((G.neighborFinset w ∩ W0).card - 1)) ≤ 18 := by
    omega
  have hep1 : pEdgeCount (pGraphMask G H e) = 1 := by omega
  have hW0_zero : dirEdgeCount G W0 W0 = 0 := by rw [hW0_dir, hep1]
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
    have h0 : (G.neighborFinset w ∩ W0).card = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
      exact hW0_indep w hw y (Finset.mem_inter.mp hy).2
        ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hy).1)
    dsimp only [W0, P] at h0 ⊢
    rw [g8915_w0_pdeg_eq_two_add_w0deg hG hNoL23 e hw, h0]
  exact ⟨hineq, hep1, hW0_zero, hW0_indep, hW0_p2⟩

private lemma pGraphMask_comp_aut' (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) (g : Fin 8) :
    pGraphMask G H ((g8915Aut g).trans e) = pullPMask g (pGraphMask G H e) := by
  have hcomm : ∀ A B : Finset V, dirEdgeCount G A B = dirEdgeCount G B A := fun A B => by
    have hr : ∀ X Y : Finset V,
        dirEdgeCount G X Y = ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then 1 else 0 := fun X Y => by
      unfold dirEdgeCount
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.card_filter]; congr 1; ext y
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]; exact and_comm
    rw [hr A B, hr B A, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by simp only [G.adj_comm x y]
  have hcls : ∀ S : Finset (Fin 8),
      attachClass H ((g8915Aut g).trans e) S = attachClass H e (S.image (g8915Aut g)) := fun S => by
    have hatt : ∀ w : V, attachSet ((g8915Aut g).trans e) w = (attachSet e w).image (g8915Aut g).symm :=
      fun w => by
        ext i
        simp only [attachSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨g8915Aut g i, h, (g8915Aut g).symm_apply_apply i⟩,
               fun ⟨j, h, hij⟩ => by subst hij; simpa using h⟩
    have h1 : ∀ T : Finset (Fin 8), (T.image (g8915Aut g).symm).image (g8915Aut g) = T := fun T => by
      rw [Finset.image_image]; ext x; simp
    have h2 : ∀ T : Finset (Fin 8), (T.image (g8915Aut g)).image (g8915Aut g).symm = T := fun T => by
      rw [Finset.image_image]; ext x; simp
    ext w
    simp only [attachClass, Finset.mem_filter, hatt]
    exact and_congr_right fun _ => ⟨fun h => by rw [← h, h1], fun h => by rw [h, h2]⟩
  have hpb : ∀ j : Fin 7, pBit (pGraphMask G H e) j = pEdgeBit G H e j := fun j => by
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
  have hbit : ∀ j : Fin 7,
      pEdgeBit G H ((g8915Aut g).trans e) j = pBit (pGraphMask G H e) (autBitPull g j) := fun j => by
    rw [hpb]; unfold pEdgeBit; rw [hcls, hcls]
    rcases aut_image_pEdgePair' g j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, hcomm]
  apply Fin.ext
  conv_lhs => unfold pGraphMask
  conv_rhs => unfold pullPMask
  dsimp only
  rw [hbit 0, hbit 1, hbit 2, hbit 3, hbit 4, hbit 5, hbit 6]

/-- **Headline `3`-Orbit Classification (`conway99_g8915_pgraph_three_orbits`):**
In ANY Conway-99 graph with `#L₂(3) = 0`, ONLY `7 / 128` `P`-graphs (`3` `Aut(g8[915])`-orbits:
`mask ∈ {1, 2, 8}`) can occur on an induced `H ≅ g8[915]`. -/
theorem conway99_g8915_pgraph_three_orbits (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    pGraphMask G H e ∈ uniquePEdgeMasks7 ∧
    ∃ g : Fin 8, pGraphMask G H ((g8915Aut g).trans e) ∈ uniquePEdgeOrbits3 := by
  have hep1 := (conway99_g8915_unique_p_edge_and_w0_indep hG hNoL23 e).2.1
  obtain ⟨heq, _, _, _, horb⟩ := pGraph_unique_edge_masks_counts
  have hmem : pGraphMask G H e ∈ uniquePEdgeMasks7 := by
    rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hep1⟩
  obtain ⟨g, hg⟩ := horb _ hmem
  exact ⟨hmem, g, by rw [pGraphMask_comp_aut']; exact hg⟩

/-- **Exact `P` Common-Neighbor Law in `D₃ ∪ D₄` (`conway99_g8915_p_common_neighbors_in_singletons`):**
For EVERY `p ∈ P = g8915PSet H e`:
1. `∑_{q ∈ P \ {p}} |N(p) ∩ N(q) ∩ (D₃ ∪ D₄)| = 2 − 2 deg_P(p)`, and
2. If `p` is an endpoint of the unique edge of `P` (`deg_P(p) = 1`), then `p` shares **ZERO**
   common neighbors with EVERY other `q ∈ P \ {p}` across ALL `72` singletons `D₃ ∪ D₄`! -/
theorem conway99_g8915_p_common_neighbors_in_singletons (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V))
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
  have hle2 := conway99_g8915_outer_deg_le_two hG hNoL23 ⟨e⟩
  obtain ⟨_, hep1, _, _, hW0_p2⟩ := conway99_g8915_unique_p_edge_and_w0_indep hG hNoL23 e
  have hP_card : P.card = 6 := pSet_card6 hG hNoL23 e
  -- 1. Four-way partition of `N(p) ∩ N(q)` into `H`, `W0`, `D34`, `P`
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
            rw [card_attachSet_eq_u e v]; exact hle2 v hvH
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
  -- 2. Total `∑_{q ∈ P.erase p} |N(p) ∩ N(q)| = 10 - deg_P(p)`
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
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨⟨_, hqP⟩, hadj⟩ => ⟨hadj, hqP⟩,
             fun ⟨hadj, hqP⟩ => ⟨⟨(G.ne_of_adj hadj).symm, hqP⟩, hadj⟩⟩
    rw [hflt] at hsum; exact hsum
  -- 3. `H`-term: `∑_{q ∈ P.erase p} |N(p) ∩ N(q) ∩ H| = 4`
  have hH_sum : ∑ q ∈ P.erase p, (G.neighborFinset p ∩ G.neighborFinset q ∩ H).card = 4 := by
    let rep : Fin 6 → V := fun k => (Finset.card_eq_one.mp (pair6_card1 hG hNoL23 e k)).choose
    have hrep_eq : ∀ k : Fin 6, attachClass H e (g8915Pair6 k) = {rep k} := fun k =>
      (Finset.card_eq_one.mp (pair6_card1 hG hNoL23 e k)).choose_spec
    have hrep_att : ∀ k : Fin 6, attachSet e (rep k) = g8915Pair6 k := fun k =>
      (Finset.mem_filter.mp (by rw [hrep_eq k]; simp : rep k ∈ attachClass H e (g8915Pair6 k))).2
    have hrep_mem : ∀ k : Fin 6, rep k ∈ P := fun k => by
      have hm : rep k ∈ attachClass H e (g8915Pair6 k) := by rw [hrep_eq k]; simp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (hrep_att k).symm ▸ g8915Pair6_card2 k⟩
    have hrep_inj : Function.Injective rep := fun k₁ k₂ h =>
      g8915Pair6_inj (by rw [← hrep_att k₁, ← hrep_att k₂, h])
    have hP_img : P = Finset.univ.image rep := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hrep_mem k
      · rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_fin]
        exact hP_card.le
    have hp_img : p ∈ Finset.univ.image rep := hP_img ▸ hp
    obtain ⟨kp, _, hkp⟩ := Finset.mem_image.mp hp_img
    have hcn_H : ∀ q : V,
        (G.neighborFinset p ∩ G.neighborFinset q ∩ H).card =
          (attachSet e p ∩ attachSet e q).card := fun q => by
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
    have her : P.erase p = ((Finset.univ : Finset (Fin 6)).erase kp).image rep := by
      rw [hP_img, ← hkp]; ext x
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
      exact ⟨fun ⟨hne, j, h⟩ => ⟨j, fun hjk => hne (by rw [← h, hjk]), h⟩,
             fun ⟨j, hjk, h⟩ => ⟨by rw [← h]; exact hrep_inj.ne hjk, j, h⟩⟩
    rw [her, Finset.sum_image (fun _ _ _ _ h => hrep_inj h)]
    rw [Finset.sum_congr rfl fun j _ => by rw [hcn_H, ← hkp, hrep_att kp, hrep_att j]]
    exact g8915Pair6_row_inter_sum kp
  -- 4. `P`-term: `∑_{q ∈ P.erase p} |N(p) ∩ N(q) ∩ P| = 0` (since `dirEdgeCount G P P = 2`, no `P₃` in `P`!)
  have hP_sum : ∑ q ∈ P.erase p, (G.neighborFinset p ∩ G.neighborFinset q ∩ P).card = 0 := by
    have hdir2 : dirEdgeCount G P P = 2 := by rw [dirEdgeCount_pSet_self hG hNoL23 e, hep1]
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
    -- `r` has degree `≥ 2` in `P`, and `p, q` each have degree `≥ 1` in `P` ⇒ `dirEdgeCount G P P ≥ 4 > 2`!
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
    omega
  -- 5. `W0`-term: `∑_{q ∈ P.erase p} |N(p) ∩ N(q) ∩ W0| = |N(p) ∩ W0| = 4 + deg_P(p)`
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
  -- Exact `|N(p) ∩ W0| = 4 + |N(p) ∩ P|` via `∑_{v ∈ N(p) \ H} |S(v)| = 8` and `|N(p) \ H| = 12`
  have hp_w0_deg : (G.neighborFinset p ∩ W0).card = 4 + (G.neighborFinset p ∩ P).card := by
    have hpH : p ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2
    have hp2 : (attachSet e p).card = 2 := (Finset.mem_filter.mp hp).2
    have hNH12 : (G.neighborFinset p \ H).card = 12 := by
      have h := Finset.card_sdiff_add_card_eq_card
        (Finset.inter_subset_left : G.neighborFinset p ∩ H ⊆ G.neighborFinset p)
      have hs : G.neighborFinset p \ (G.neighborFinset p ∩ H) = G.neighborFinset p \ H := by
        ext x; simp
      rw [hs, ← card_attachSet_eq_u e p, hp2, hG.srg.deg p] at h; omega
    have hsum8 : ∑ v ∈ G.neighborFinset p \ H, (attachSet e v).card = 8 := by
      have hp_k : ∃ k : Fin 6, attachSet e p = g8915Pair6 k := by
        have hm := pSet_eq_biUnion hG e ▸ hp
        obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hm
        exact ⟨k, (Finset.mem_filter.mp hk).2⟩
      obtain ⟨k, hk⟩ := hp_k
      have h1 : ∀ v ∈ G.neighborFinset p \ H,
          (attachSet e v).card = ∑ u : Fin 8, if G.Adj v (e u).1 then 1 else 0 := fun v _ => by
        rw [← Finset.card_filter]; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have hu : ∀ u : Fin 8, (∑ v ∈ G.neighborFinset p \ H, if G.Adj v (e u).1 then 1 else 0) =
          (if u ∈ g8915Pair6 k then 1 else 2) - (g8915.neighborFinset u ∩ g8915Pair6 k).card := by
        intro u
        rw [← Finset.card_filter]
        have hflt : (G.neighborFinset p \ H).filter (fun v => G.Adj v (e u).1) =
            (G.neighborFinset p ∩ G.neighborFinset (e u).1) \ H := by
          ext v; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter,
            SimpleGraph.mem_neighborFinset, G.adj_comm]; tauto
        rw [hflt]
        have hsplit := Finset.card_sdiff_add_card_eq_card
          (Finset.inter_subset_left : G.neighborFinset p ∩ G.neighborFinset (e u).1 ∩ H ⊆
            G.neighborFinset p ∩ G.neighborFinset (e u).1)
        have hs : (G.neighborFinset p ∩ G.neighborFinset (e u).1) \
            (G.neighborFinset p ∩ G.neighborFinset (e u).1 ∩ H) =
            (G.neighborFinset p ∩ G.neighborFinset (e u).1) \ H := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hin : (G.neighborFinset p ∩ G.neighborFinset (e u).1 ∩ H).card =
            (g8915.neighborFinset u ∩ g8915Pair6 k).card := by
          rw [← hk]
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
          · intro j hj
            obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hj
            exact ⟨(e j).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp h2).2,
               (SimpleGraph.mem_neighborFinset G _ _).mpr
                 (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g8915 _ _).mp h1))⟩,
              (e j).2⟩, e.symm_apply_apply j⟩
        rw [hs, hin] at hsplit
        by_cases hu_mem : u ∈ g8915Pair6 k
        · simp only [hu_mem, ↓reduceIte]
          have hadj : G.Adj p (e u).1 :=
            (Finset.mem_filter.mp (by rw [hk]; exact hu_mem : u ∈ attachSet e p)).2
          rw [hG.srg.adj_common hadj] at hsplit; omega
        · simp only [hu_mem, ↓reduceIte]
          have hne : p ≠ (e u).1 := fun h => hpH (h ▸ (e u).2)
          have hnadj : ¬ G.Adj p (e u).1 := fun h =>
            hu_mem (hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [hG.srg.nonadj_common hne hnadj] at hsplit; omega
      rw [Finset.sum_congr rfl fun u _ => hu u]
      exact (by decide : ∀ j : Fin 6,
        (∑ u : Fin 8, ((if u ∈ g8915Pair6 j then 1 else 2) -
          (g8915.neighborFinset u ∩ g8915Pair6 j).card)) = 8) k
    have hpt : ∀ v ∈ G.neighborFinset p \ H,
        (attachSet e v).card + (if (attachSet e v).card = 0 then 1 else 0) =
          1 + (if (attachSet e v).card = 2 then 1 else 0) := by
      intro v hv
      have h2 : (attachSet e v).card ≤ 2 := by
        rw [card_attachSet_eq_u e v]; exact hle2 v (Finset.mem_sdiff.mp hv).2
      interval_cases (attachSet e v).card <;> simp
    have hsum := Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      ← Finset.card_filter] at hsum
    have hW0_eq : (G.neighborFinset p \ H).filter (fun v => (attachSet e v).card = 0) =
        G.neighborFinset p ∩ W0 := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, W0, attachClass,
        Finset.mem_univ, true_and, Finset.card_eq_zero]
      tauto
    have hP_eq : (G.neighborFinset p \ H).filter (fun v => (attachSet e v).card = 2) =
        G.neighborFinset p ∩ P := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, P, g8915PSet,
        Finset.mem_univ, true_and]
      tauto
    rw [hsum8, hW0_eq, hNH12, hP_eq] at hsum
    omega
  -- 6. Combine the 4 parts!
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

end G8915UniquePEdgeTheory

end Graphs.Conway99
