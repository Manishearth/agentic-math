import Graphs.Conway99.L23MinusE
import Graphs.Conway99.G8915UniquePEdge

/-!
# Zero-Computer `g8[915]` Vertex Identities & `D₄` `K₂`-Mate Exclusion Theorem

Building on `Graphs.Conway99.L23MinusE` and `Graphs.Conway99.G8915UniquePEdge`, this module
formalizes the Wave-30 v3 (`conway99/archive/c99_wave30_v3/FINDINGS.md`, §B.2) zero-computer,
zero-floating-point, zero-symmetry structural theorems for any induced `H ≅ g8[915] = L₂(3) − v`
that does NOT locally extend to an `L₂(3)` (`∀ w ∉ H, ¬ IsInducedL23 G (insert w H)` — NO global
`#L₂(3) = 0` assumption and NO automorphism-group assumption!):

1. **Exact vertex-level identities on `D₃` and `D₄` (`conway99_g8915_d3_d4_vertex_identities`):**
   Let `D₃ = ⋃_{r ∈ R₄} attachClass H e {r}` (`32` rim singletons) and
   `D₄ = ⋃_{c ∈ C₄} attachClass H e {c}` (`40` core singletons). Then:
   - Every `v ∈ D₃` satisfies `d_{D₄}(v) = 6`, **`d_{W₀}(v) = 1 + d_P(v)`**, and
     **`d_{D₃}(v) = 6 − 2 d_P(v)`**.
   - Every `v ∈ D₄` satisfies `d_{D₄}(v) = 5`, **`d_{W₀}(v) = 2 + d_P(v)`**, and
     **`d_{D₃}(v) = 6 − 2 d_P(v)`**.
2. **Local-no-`L₂(3)` `P ↔ W₀` degree law (`conway99_g8915_p_w0_deg_of_no_local_l23`):**
   Every `p ∈ P` satisfies `|N(p) ∩ W₀| = 4 + |N(p) ∩ P|` (strictly under local no-`L₂(3)`).
3. **General zero-computer `D₄` `K₂`-mate exclusion (`conway99_g8915_d4_k2_mate_exclusion`):**
   If `p₁ ~ p₂` is an edge of `P` with `|N(p₁) ∩ W₀| = |N(p₂) ∩ W₀| = 5` and
   `N(p₁) ∩ N(p₂) ∩ W₀ = ∅`, then NO adjacent pair `x ~ y` in the same `D₄(c)` cell (`c ∈ C₄`)
   can satisfy `x ~ p₁` and `y ~ p₂` (Pigeonhole on `U = W₀ \ (N(p₁) ∪ N(p₂))`: `|U| = 3 < 2 + 2 = 4`,
   yielding a second common neighbor `w ∈ U` of `x ~ y` alongside `e c ∈ H`, contradicting `λ = 1`).
4. **Concrete `mask 2` & full `C₄`-edge orbit corollaries
   (`conway99_g8915_mask2_d4_k2_mate_exclusion`,
   `conway99_g8915_c4_edge_orbit_d4_k2_mate_exclusion`):**
   For `pGraphMask G H e = 2` (unique `P`-edge `p₁ ∈ {0, 2}`, `p₂ ∈ {1, 2}`) — and more generally
   for every `C₄`-edge mask `pGraphMask G H e ∈ {2, 4, 32, 64}` — the unique `P`-edge endpoints
   satisfy `|N(p₁) ∩ W₀| = |N(p₂) ∩ W₀| = 5` and `N(p₁) ∩ N(p₂) ∩ W₀ = ∅` (since they share a rim
   vertex in `H`), eliminating all `D₄` `K₂`-mates (`75%` of WLOG `q*`-configurations on `mask 2`).
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-- Single-bit `P`-graph mask `2^j : Fin 128` for bit `j : Fin 7`. -/
def pSingleBitMask (j : Fin 7) : Fin 128 :=
  ⟨2 ^ j.val, by
    have h1 : j.val < 7 := j.isLt
    have h2 : 2 ^ j.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩

private lemma aut_pull_c4_edge_to_mask2 (j : Fin 7) (hj : j ∈ ({1, 2, 5, 6} : Finset (Fin 7))) :
    ∃ g : Fin 8,
      pullPMask g (pSingleBitMask j) = 2 ∧
      ((({0, 2} : Finset (Fin 8)).image (g8915Aut g) = (pEdgePair j).1 ∧
        ({1, 2} : Finset (Fin 8)).image (g8915Aut g) = (pEdgePair j).2) ∨
       (({0, 2} : Finset (Fin 8)).image (g8915Aut g) = (pEdgePair j).2 ∧
        ({1, 2} : Finset (Fin 8)).image (g8915Aut g) = (pEdgePair j).1)) := by
  revert j hj; decide

section G8915K2Mate

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The `32`-vertex rim-singleton set `D₃ = ⋃_{r ∈ g8915Rim} attachClass H e {r}`. -/
def g8915D3 (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) : Finset V :=
  g8915Rim.biUnion fun r => attachClass H e {r}

/-- The `40`-vertex core-singleton set `D₄ = ⋃_{c ∈ g8915Core} attachClass H e {c}`. -/
def g8915D4 (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) : Finset V :=
  g8915Core.biUnion fun c => attachClass H e {c}

private lemma card_attachSet_k2 {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) (w : V) :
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

private lemma pair_subset_rim_k2 (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) {w : V} (hw : w ∉ H)
    (hge2 : 2 ≤ (attachSet e w).card) :
    attachSet e w ⊆ g8915Rim := by
  have hvalid := (Finset.mem_filter.mp (g8915_attachSet_mem_valid20 hG e hw)).2
  have hpair : ∀ a b : Fin 8, a ≠ b →
      ((g8915.neighborFinset a ∩ g8915.neighborFinset b).card + 1 ≤
        if g8915.Adj a b then 1 else 2) → a ∈ g8915Rim ∧ b ∈ g8915Rim := by decide
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (attachSet e w).card)
  intro x hx
  by_cases hxa : x = a
  · subst hxa; exact (hpair x b hab (hvalid x hx b hb hab)).1
  · exact (hpair x a hxa (hvalid x hx a ha hxa)).1

private lemma outer_cn_single_u_k2 (hG : IsConway99 G) {H : Finset V}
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

/-- **Exact Vertex-Level Identities on `D₃` and `D₄` (`conway99_g8915_d3_d4_vertex_identities`):**
In ANY Conway-99 graph (NO global `#L₂(3) = 0`, NO symmetry assumption), for every induced
`H ≅ g8[915]` not locally extending to an `L₂(3)`:
1. For every `v ∈ D₃`: `d_{D₄}(v) = 6`, **`d_{W₀}(v) = 1 + d_P(v)`**, and
   **`d_{D₃}(v) = 6 − 2 d_P(v)`**.
2. For every `v ∈ D₄`: `d_{D₄}(v) = 5`, **`d_{W₀}(v) = 2 + d_P(v)`**, and
   **`d_{D₃}(v) = 6 − 2 d_P(v)`**.
3. For every `v ∈ D₃ ∪ D₄`: **`d_{D₃}(v) = 6 − 2 d_P(v)`** (hence `d_P(v) ≤ 3`). -/
theorem conway99_g8915_d3_d4_vertex_identities (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H)) :
    let W0 := attachClass H e ∅
    let P := g8915PSet H e
    let D3 := g8915D3 H e
    let D4 := g8915D4 H e
    (∀ v ∈ D3,
      (G.neighborFinset v ∩ D4).card = 6 ∧
      (G.neighborFinset v ∩ W0).card = 1 + (G.neighborFinset v ∩ P).card ∧
      (G.neighborFinset v ∩ D3).card = 6 - 2 * (G.neighborFinset v ∩ P).card) ∧
    (∀ v ∈ D4,
      (G.neighborFinset v ∩ D4).card = 5 ∧
      (G.neighborFinset v ∩ W0).card = 2 + (G.neighborFinset v ∩ P).card ∧
      (G.neighborFinset v ∩ D3).card = 6 - 2 * (G.neighborFinset v ∩ P).card) ∧
    (∀ v ∈ g8915D34 H e,
      (G.neighborFinset v ∩ D3).card = 6 - 2 * (G.neighborFinset v ∩ P).card) := by
  let W0 := attachClass H e ∅
  let P := g8915PSet H e
  let D3 := g8915D3 H e
  let D4 := g8915D4 H e
  have hle2 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).1
  have hle2_att : ∀ w : V, w ∉ H → (attachSet e w).card ≤ 2 := fun w hw => by
    rw [card_attachSet_k2 e w]; exact hle2 w hw
  have hrim_core_disj : ∀ u : Fin 8, u ∈ g8915Rim → u ∉ g8915Core := by decide
  have hrim_or_core : ∀ u : Fin 8, u ∈ g8915Rim ∨ u ∈ g8915Core := by decide
  -- Core master lemma for ANY singleton vertex `v ∈ attachClass H e {h}`
  have hsingle : ∀ (h : Fin 8) (v : V), v ∈ attachClass H e {h} →
      (G.neighborFinset v ∩ D4).card = (if h ∈ g8915Core then 5 else 6) ∧
      (G.neighborFinset v ∩ D3).card + 2 * (G.neighborFinset v ∩ P).card = 6 ∧
      (G.neighborFinset v ∩ W0).card =
        (if h ∈ g8915Core then 2 else 1) + (G.neighborFinset v ∩ P).card := by
    intro h v hv
    have hvH : v ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
    have hvS : attachSet e v = {h} := (Finset.mem_filter.mp hv).2
    have hNv13 : (G.neighborFinset v \ H).card = 13 := by
      have hsp := Finset.card_sdiff_add_card_eq_card
        (Finset.inter_subset_left : G.neighborFinset v ∩ H ⊆ G.neighborFinset v)
      have hs : G.neighborFinset v \ (G.neighborFinset v ∩ H) = G.neighborFinset v \ H := by
        ext x; simp
      rw [hs, ← card_attachSet_k2 e v, hvS, Finset.card_singleton, hG.srg.deg v] at hsp; omega
    -- 1. Four-way disjoint partition of `N(v) \ H` into `W0, D3, D4, P`
    have hpart : (G.neighborFinset v \ H).card =
        (G.neighborFinset v ∩ W0).card + (G.neighborFinset v ∩ D3).card +
        (G.neighborFinset v ∩ D4).card + (G.neighborFinset v ∩ P).card := by
      have hcov : G.neighborFinset v \ H =
          (G.neighborFinset v ∩ W0) ∪ (G.neighborFinset v ∩ D3) ∪
          (G.neighborFinset v ∩ D4) ∪ (G.neighborFinset v ∩ P) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, W0, D3, D4, P,
          g8915D3, g8915D4, g8915PSet, attachClass, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hvw, hwH⟩
          have hc := hle2_att w hwH
          interval_cases hcw : (attachSet e w).card
          · exact Or.inl (Or.inl (Or.inl ⟨hvw, hwH, Finset.card_eq_zero.mp hcw⟩))
          · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcw
            rcases hrim_or_core u with hr | hcr
            · exact Or.inl (Or.inl (Or.inr ⟨hvw, u, hr, hwH, hu⟩))
            · exact Or.inl (Or.inr ⟨hvw, u, hcr, hwH, hu⟩)
          · exact Or.inr ⟨hvw, hwH, rfl⟩
        · rintro (((⟨hvw, hwH, _⟩ | ⟨hvw, _, _, hwH, _⟩) | ⟨hvw, _, _, hwH, _⟩) | ⟨hvw, hwH, _⟩) <;>
            exact ⟨hvw, hwH⟩
      have hd_W3 : Disjoint (G.neighborFinset v ∩ W0) (G.neighborFinset v ∩ D3) :=
        Finset.disjoint_left.mpr fun w h1 h2 => by
          obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h2).2
          have h0 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
          have h1' := (Finset.mem_filter.mp hr).2
          exact (Finset.singleton_nonempty r).ne_empty (h1'.symm.trans h0)
      have hd_W4 : Disjoint (G.neighborFinset v ∩ W0) (G.neighborFinset v ∩ D4) :=
        Finset.disjoint_left.mpr fun w h1 h2 => by
          obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h2).2
          have h0 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
          have h1' := (Finset.mem_filter.mp hc).2
          exact (Finset.singleton_nonempty c).ne_empty (h1'.symm.trans h0)
      have hd_WP : Disjoint (G.neighborFinset v ∩ W0) (G.neighborFinset v ∩ P) :=
        Finset.disjoint_left.mpr fun w h1 h2 => by
          have h0 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
          have h2' := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
          rw [h0] at h2'; simp at h2'
      have hd_34 : Disjoint (G.neighborFinset v ∩ D3) (G.neighborFinset v ∩ D4) :=
        Finset.disjoint_left.mpr fun w h1 h2 => by
          obtain ⟨r, hrR, hr⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h1).2
          obtain ⟨c, hcC, hc⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h2).2
          have hrc : r = c := Finset.singleton_injective
            ((Finset.mem_filter.mp hr).2.symm.trans (Finset.mem_filter.mp hc).2)
          exact hrim_core_disj r hrR (hrc ▸ hcC)
      have hd_3P : Disjoint (G.neighborFinset v ∩ D3) (G.neighborFinset v ∩ P) :=
        Finset.disjoint_left.mpr fun w h1 h2 => by
          obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h1).2
          have h1' := (Finset.mem_filter.mp hr).2
          have h2' := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
          rw [h1', Finset.card_singleton] at h2'; omega
      have hd_4P : Disjoint (G.neighborFinset v ∩ D4) (G.neighborFinset v ∩ P) :=
        Finset.disjoint_left.mpr fun w h1 h2 => by
          obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h1).2
          have h1' := (Finset.mem_filter.mp hc).2
          have h2' := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
          rw [h1', Finset.card_singleton] at h2'; omega
      conv_lhs => rw [hcov]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr ⟨hd_WP, hd_3P⟩, hd_4P⟩),
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_W4, hd_34⟩),
          Finset.card_union_of_disjoint hd_W3]
    -- 2. Sum over `u ∈ g8915Core`: gives `d_{D4}(v) = 5` (core) or `6` (rim)
    have hD4_eq : (G.neighborFinset v ∩ D4).card = if h ∈ g8915Core then 5 else 6 := by
      have hswap : ∑ w ∈ G.neighborFinset v \ H, (attachSet e w ∩ g8915Core).card =
          ∑ u ∈ g8915Core, ((G.neighborFinset v \ H).filter fun w => u ∈ attachSet e w).card := by
        have h1 : ∀ w ∈ G.neighborFinset v \ H,
            (attachSet e w ∩ g8915Core).card =
              ∑ u ∈ g8915Core, if u ∈ attachSet e w then 1 else 0 := fun w _ => by
          rw [← Finset.card_filter]; congr 1; ext u; simp [and_comm]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by rw [← Finset.card_filter]
      have hLHS : ∑ w ∈ G.neighborFinset v \ H, (attachSet e w ∩ g8915Core).card =
          (G.neighborFinset v ∩ D4).card := by
        have hpt : ∀ w ∈ G.neighborFinset v \ H,
            (attachSet e w ∩ g8915Core).card = if w ∈ D4 then 1 else 0 := by
          intro w hw
          have hwH : w ∉ H := (Finset.mem_sdiff.mp hw).2
          have hc := hle2_att w hwH
          interval_cases hcw : (attachSet e w).card
          · have h0 := Finset.card_eq_zero.mp hcw
            have hnot : w ∉ D4 := fun hm => by
              obtain ⟨c, _, hc'⟩ := Finset.mem_biUnion.mp hm
              exact (Finset.singleton_nonempty c).ne_empty ((Finset.mem_filter.mp hc').2.symm.trans h0)
            simp [h0, hnot]
          · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcw
            rcases hrim_or_core u with hr | hcr
            · have hnotC : u ∉ g8915Core := hrim_core_disj u hr
              have hnot : w ∉ D4 := fun hm => by
                obtain ⟨c, hcC, hc'⟩ := Finset.mem_biUnion.mp hm
                have huc : u = c := Finset.singleton_injective (hu.symm.trans (Finset.mem_filter.mp hc').2)
                exact hnotC (huc ▸ hcC)
              simp [hu, hnotC, hnot]
            · have hm : w ∈ D4 := Finset.mem_biUnion.mpr
                ⟨u, hcr, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwH⟩, hu⟩⟩
              simp [hu, hcr, hm]
          · have hsub := pair_subset_rim_k2 hG e hwH (by omega)
            have hemp : attachSet e w ∩ g8915Core = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun u hu =>
                hrim_core_disj u (hsub (Finset.mem_inter.mp hu).1) (Finset.mem_inter.mp hu).2
            have hnot : w ∉ D4 := fun hm => by
              obtain ⟨c, _, hc'⟩ := Finset.mem_biUnion.mp hm
              rw [(Finset.mem_filter.mp hc').2, Finset.card_singleton] at hcw; omega
            simp [hemp, hnot]
        rw [Finset.sum_congr rfl hpt, ← Finset.card_filter]
        congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, D4, g8915D4,
          Finset.mem_biUnion, attachClass, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨hvw, _⟩, hc⟩ => ⟨hvw, hc⟩,
               fun ⟨hvw, c, hcC, hwH, hS⟩ => ⟨⟨hvw, hwH⟩, c, hcC, hwH, hS⟩⟩
      rw [← hLHS, hswap]
      have hRHS : ∀ u ∈ g8915Core,
          ((G.neighborFinset v \ H).filter fun w => u ∈ attachSet e w).card =
            (if u = h then 1 else 2) - (g8915.neighborFinset u ∩ {h}).card := fun u _ => by
        simp only [outer_cn_single_u_k2 hG e hvH u, hvS, Finset.mem_singleton]
      rw [Finset.sum_congr rfl hRHS]
      exact (by decide : ∀ t : Fin 8,
        (∑ u ∈ g8915Core, ((if u = t then 1 else 2) - (g8915.neighborFinset u ∩ {t}).card)) =
          if t ∈ g8915Core then 5 else 6) h
    -- 3. Sum over `u ∈ g8915Rim`: gives `d_{D3}(v) + 2 * d_P(v) = 6`
    have hD3_eq : (G.neighborFinset v ∩ D3).card + 2 * (G.neighborFinset v ∩ P).card = 6 := by
      have hswap : ∑ w ∈ G.neighborFinset v \ H, (attachSet e w ∩ g8915Rim).card =
          ∑ u ∈ g8915Rim, ((G.neighborFinset v \ H).filter fun w => u ∈ attachSet e w).card := by
        have h1 : ∀ w ∈ G.neighborFinset v \ H,
            (attachSet e w ∩ g8915Rim).card =
              ∑ u ∈ g8915Rim, if u ∈ attachSet e w then 1 else 0 := fun w _ => by
          rw [← Finset.card_filter]; congr 1; ext u; simp [and_comm]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by rw [← Finset.card_filter]
      have hLHS : ∑ w ∈ G.neighborFinset v \ H, (attachSet e w ∩ g8915Rim).card =
          (G.neighborFinset v ∩ D3).card + 2 * (G.neighborFinset v ∩ P).card := by
        have hpt : ∀ w ∈ G.neighborFinset v \ H,
            (attachSet e w ∩ g8915Rim).card =
              (if w ∈ D3 then 1 else 0) + (if w ∈ P then 2 else 0) := by
          intro w hw
          have hwH : w ∉ H := (Finset.mem_sdiff.mp hw).2
          have hc := hle2_att w hwH
          interval_cases hcw : (attachSet e w).card
          · have h0 := Finset.card_eq_zero.mp hcw
            have hnot3 : w ∉ D3 := fun hm => by
              obtain ⟨r, _, hr'⟩ := Finset.mem_biUnion.mp hm
              exact (Finset.singleton_nonempty r).ne_empty ((Finset.mem_filter.mp hr').2.symm.trans h0)
            have hnotP : w ∉ P := fun hm => by
              have h2 := (Finset.mem_filter.mp hm).2; omega
            simp [h0, hnot3, hnotP]
          · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcw
            have hnotP : w ∉ P := fun hm => by
              have h2 := (Finset.mem_filter.mp hm).2; omega
            rcases hrim_or_core u with hr | hcr
            · have hm : w ∈ D3 := Finset.mem_biUnion.mpr
                ⟨u, hr, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwH⟩, hu⟩⟩
              simp [hu, hr, hm, hnotP]
            · have hnotR : u ∉ g8915Rim := fun hr => hrim_core_disj u hr hcr
              have hnot3 : w ∉ D3 := fun hm => by
                obtain ⟨r, hrR, hr'⟩ := Finset.mem_biUnion.mp hm
                have hur : u = r := Finset.singleton_injective (hu.symm.trans (Finset.mem_filter.mp hr').2)
                exact hnotR (hur ▸ hrR)
              simp [hu, hnotR, hnot3, hnotP]
          · have hsub := pair_subset_rim_k2 hG e hwH (by omega)
            have hinter : attachSet e w ∩ g8915Rim = attachSet e w :=
              Finset.inter_eq_left.mpr hsub
            have hnot3 : w ∉ D3 := fun hm => by
              obtain ⟨r, _, hr'⟩ := Finset.mem_biUnion.mp hm
              rw [(Finset.mem_filter.mp hr').2, Finset.card_singleton] at hcw; omega
            have hmP : w ∈ P := Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwH⟩, hcw⟩
            simp [hinter, hcw, hnot3, hmP]
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.card_filter,
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        have hf3 : (G.neighborFinset v \ H).filter (fun w => w ∈ D3) = G.neighborFinset v ∩ D3 := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, D3, g8915D3,
            Finset.mem_biUnion, attachClass, Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨hvw, _⟩, hr⟩ => ⟨hvw, hr⟩,
                 fun ⟨hvw, r, hrR, hwH, hS⟩ => ⟨⟨hvw, hwH⟩, r, hrR, hwH, hS⟩⟩
        have hfP : (G.neighborFinset v \ H).filter (fun w => w ∈ P) = G.neighborFinset v ∩ P := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, P, g8915PSet,
            Finset.mem_univ, true_and]
          tauto
        rw [hf3, hfP]; omega
      rw [← hLHS, hswap]
      have hRHS : ∀ u ∈ g8915Rim,
          ((G.neighborFinset v \ H).filter fun w => u ∈ attachSet e w).card =
            (if u = h then 1 else 2) - (g8915.neighborFinset u ∩ {h}).card := fun u _ => by
        simp only [outer_cn_single_u_k2 hG e hvH u, hvS, Finset.mem_singleton]
      rw [Finset.sum_congr rfl hRHS]
      exact (by decide : ∀ t : Fin 8,
        (∑ u ∈ g8915Rim, ((if u = t then 1 else 2) - (g8915.neighborFinset u ∩ {t}).card)) = 6) h
    refine ⟨hD4_eq, hD3_eq, ?_⟩
    by_cases hC : h ∈ g8915Core <;> simp only [hC, ↓reduceIte] at hD4_eq ⊢ <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨r, hrR, hv_r⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨h4, h3, hW⟩ := hsingle r v hv_r
    have hnotC : r ∉ g8915Core := hrim_core_disj r hrR
    simp only [hnotC, ↓reduceIte] at h4 hW
    dsimp only [D3, P] at h3
    exact ⟨h4, hW, by omega⟩
  · intro v hv
    obtain ⟨c, hcC, hv_c⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨h4, h3, hW⟩ := hsingle c v hv_c
    simp only [hcC, ↓reduceIte] at h4 hW
    dsimp only [D3, P] at h3
    exact ⟨h4, hW, by omega⟩
  · intro v hv
    obtain ⟨hvOut, h1⟩ := Finset.mem_filter.mp hv
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    have hv_u : v ∈ attachClass H e {u} := Finset.mem_filter.mpr ⟨hvOut, hu⟩
    obtain ⟨_, h3, _⟩ := hsingle u v hv_u
    dsimp only [D3, P] at h3
    omega

/-- **Local-No-`L₂(3)` `P ↔ W₀` Degree Law (`conway99_g8915_p_w0_deg_of_no_local_l23`):**
In ANY Conway-99 graph (NO global `#L₂(3) = 0`), for every induced `H ≅ g8[915]` not locally
extending to an `L₂(3)`, every rim-pair vertex `p ∈ P` satisfies
`|N(p) ∩ W₀| = 4 + |N(p) ∩ P|`. -/
theorem conway99_g8915_p_w0_deg_of_no_local_l23 (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    {p : V} (hp : p ∈ g8915PSet H e) :
    (G.neighborFinset p ∩ attachClass H e ∅).card =
      4 + (G.neighborFinset p ∩ g8915PSet H e).card := by
  have hle2 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).1
  have hpH : p ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2
  have hp2 : (attachSet e p).card = 2 := (Finset.mem_filter.mp hp).2
  have hNH12 : (G.neighborFinset p \ H).card = 12 := by
    have h := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left : G.neighborFinset p ∩ H ⊆ G.neighborFinset p)
    have hs : G.neighborFinset p \ (G.neighborFinset p ∩ H) = G.neighborFinset p \ H := by
      ext x; simp
    rw [hs, ← card_attachSet_k2 e p, hp2, hG.srg.deg p] at h; omega
  have hsum8 : ∑ v ∈ G.neighborFinset p \ H, (attachSet e v).card = 8 := by
    have h1 : ∀ v ∈ G.neighborFinset p \ H,
        (attachSet e v).card = ∑ u : Fin 8, if u ∈ attachSet e v then 1 else 0 := fun v _ => by
      rw [← Finset.card_filter]; congr 1; ext u; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hu : ∀ u : Fin 8, (∑ v ∈ G.neighborFinset p \ H, if u ∈ attachSet e v then 1 else 0) =
        (if u ∈ attachSet e p then 1 else 2) - (g8915.neighborFinset u ∩ attachSet e p).card := fun u => by
      rw [← Finset.card_filter, outer_cn_single_u_k2 hG e hpH u]
    rw [Finset.sum_congr rfl fun u _ => hu u]
    obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp hp2
    have hsub := pair_subset_rim_k2 hG e hpH (by omega)
    have haR : a ∈ g8915Rim := hsub (by rw [hEq]; simp)
    have hbR : b ∈ g8915Rim := hsub (by rw [hEq]; simp)
    rw [hEq]
    exact (by decide : ∀ x y : Fin 8, x ∈ g8915Rim → y ∈ g8915Rim → x ≠ y →
      (∑ u : Fin 8, ((if u ∈ ({x, y} : Finset (Fin 8)) then 1 else 2) -
        (g8915.neighborFinset u ∩ {x, y}).card)) = 8) a b haR hbR hab
  have hpt : ∀ v ∈ G.neighborFinset p \ H,
      (attachSet e v).card + (if (attachSet e v).card = 0 then 1 else 0) =
        1 + (if (attachSet e v).card = 2 then 1 else 0) := by
    intro v hv
    have h2 : (attachSet e v).card ≤ 2 := by
      rw [card_attachSet_k2 e v]; exact hle2 v (Finset.mem_sdiff.mp hv).2
    interval_cases (attachSet e v).card <;> simp
  have hsum := Finset.sum_congr rfl hpt
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← Finset.card_filter] at hsum
  have hW0_eq : (G.neighborFinset p \ H).filter (fun v => (attachSet e v).card = 0) =
      G.neighborFinset p ∩ attachClass H e ∅ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, attachClass,
      Finset.mem_univ, true_and, Finset.card_eq_zero]
    tauto
  have hP_eq : (G.neighborFinset p \ H).filter (fun v => (attachSet e v).card = 2) =
      G.neighborFinset p ∩ g8915PSet H e := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, g8915PSet,
      Finset.mem_univ, true_and]
    tauto
  rw [hsum8, hW0_eq, hNH12, hP_eq] at hsum
  omega

/-- **General Zero-Computer `D₄` `K₂`-Mate Exclusion Theorem (`conway99_g8915_d4_k2_mate_exclusion`):**
In ANY Conway-99 graph (NO global `#L₂(3) = 0`, NO symmetry assumption, ZERO floating point),
let `H ≅ g8[915]` not locally extend to an `L₂(3)`. If `p₁ ~ p₂` is an edge of `P` satisfying
`|N(p₁) ∩ W₀| = |N(p₂) ∩ W₀| = 5` and `N(p₁) ∩ N(p₂) ∩ W₀ = ∅`, then NO adjacent pair `x ~ y`
inside the same core singleton cell `D₄(c) = attachClass H e {c}` (`c ∈ g8915Core`) can satisfy
`x ~ p₁` and `y ~ p₂` (Pigeonhole on `U = W₀ \ (N(p₁) ∪ N(p₂))`: `|U| = 3 < 2 + 2 = 4`,
contradicting `λ = 1` on `x ~ y` whose unique common neighbor is already `e c ∈ H`). -/
theorem conway99_g8915_d4_k2_mate_exclusion (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    {p₁ p₂ : V} (hp₁ : p₁ ∈ g8915PSet H e) (hp₂ : p₂ ∈ g8915PSet H e)
    (hp12 : G.Adj p₁ p₂)
    (hcard1 : (G.neighborFinset p₁ ∩ attachClass H e ∅).card = 5)
    (hcard2 : (G.neighborFinset p₂ ∩ attachClass H e ∅).card = 5)
    (hdisjW0 : G.neighborFinset p₁ ∩ G.neighborFinset p₂ ∩ attachClass H e ∅ = ∅)
    {c : Fin 8} (hc : c ∈ g8915Core)
    {x y : V} (hx : x ∈ attachClass H e {c}) (hy : y ∈ attachClass H e {c})
    (hxy : G.Adj x y) :
    ¬ (G.Adj x p₁ ∧ G.Adj y p₂) := by
  rintro ⟨hxp1, hyp2⟩
  let W0 := attachClass H e ∅
  let P := g8915PSet H e
  let A1 := G.neighborFinset p₁ ∩ W0
  let A2 := G.neighborFinset p₂ ∩ W0
  let U := W0 \ (A1 ∪ A2)
  have hP1 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).2
  have hW0_card : W0.card = 13 := hP1.1
  have hD4_id := (conway99_g8915_d3_d4_vertex_identities hG e hNoLocalL23).2.1
  -- 1. `|U| = 13 - (5 + 5) = 3`
  have hd_A12 : Disjoint A1 A2 := Finset.disjoint_left.mpr fun w h1 h2 => by
    have hm : w ∈ G.neighborFinset p₁ ∩ G.neighborFinset p₂ ∩ attachClass H e ∅ :=
      Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩, (Finset.mem_inter.mp h1).2⟩
    rw [hdisjW0] at hm; exact Finset.notMem_empty _ hm
  have hU_card : U.card = 3 := by
    have hsub : A1 ∪ A2 ⊆ W0 := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hsp := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint hd_A12] at hsp
    change U.card + ((G.neighborFinset p₁ ∩ attachClass H e ∅).card +
      (G.neighborFinset p₂ ∩ attachClass H e ∅).card) = W0.card at hsp
    omega
  -- 2. Symmetric helper: for `u, v ∈ D₄(c)`, `q₁, q₂ ∈ P`, `u ~ v`, `q₁ ~ q₂`, `u ~ q₁`, `v ~ q₂`,
  --    we have `2 ≤ |N(u) ∩ (W₀ \ ((N(q₁) ∩ W₀) ∪ (N(q₂) ∩ W₀)))|`
  have hge2_U : ∀ {u v q₁ q₂ : V},
      u ∈ attachClass H e {c} → v ∈ attachClass H e {c} →
      q₁ ∈ P → q₂ ∈ P → G.Adj u v → G.Adj q₁ q₂ → G.Adj u q₁ → G.Adj v q₂ →
      2 ≤ (G.neighborFinset u ∩ (W0 \ ((G.neighborFinset q₁ ∩ W0) ∪ (G.neighborFinset q₂ ∩ W0)))).card := by
    intro u v q₁ q₂ hu hv hq₁ hq₂ huv hq12 huq1 hvq2
    have huD4 : u ∈ g8915D4 H e := Finset.mem_biUnion.mpr ⟨c, hc, hu⟩
    have hu_w0_ge3 : 3 ≤ (G.neighborFinset u ∩ W0).card := by
      have hid := (hD4_id u huD4).2.1
      have hpos : 1 ≤ (G.neighborFinset u ∩ P).card :=
        Finset.card_pos.mpr ⟨q₁, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr huq1, hq₁⟩⟩
      change 3 ≤ (G.neighborFinset u ∩ attachClass H e ∅).card
      change 1 ≤ (G.neighborFinset u ∩ g8915PSet H e).card at hpos
      omega
    have hq1_ne_v : q₁ ≠ v := fun heq => by
      have h2 := (Finset.mem_filter.mp hq₁).2
      have h1 := (Finset.mem_filter.mp hv).2
      rw [heq, h1, Finset.card_singleton] at h2; omega
    have hu_ne_q2 : u ≠ q₂ := fun heq => by
      have h2 := (Finset.mem_filter.mp hq₂).2
      have h1 := (Finset.mem_filter.mp hu).2
      rw [← heq, h1, Finset.card_singleton] at h2; omega
    have hpair_sub : ({q₁, v} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset q₂ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr huq1,
           (SimpleGraph.mem_neighborFinset G _ _).mpr hq12.symm⟩
      · exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr huv,
           (SimpleGraph.mem_neighborFinset G _ _).mpr hvq2.symm⟩
    have hnuq2 : ¬ G.Adj u q₂ := fun hadj => by
      have hle := Finset.card_le_card hpair_sub
      rw [Finset.card_pair hq1_ne_v, hG.srg.adj_common hadj] at hle; omega
    have hcn_eq : G.neighborFinset u ∩ G.neighborFinset q₂ = {q₁, v} :=
      (Finset.eq_of_subset_of_card_le hpair_sub
        (by rw [Finset.card_pair hq1_ne_v, hG.srg.nonadj_common hu_ne_q2 hnuq2])).symm
    have hzero : (G.neighborFinset u ∩ (G.neighborFinset q₂ ∩ W0)).card = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
      obtain ⟨huw, hw2⟩ := Finset.mem_inter.mp hw
      obtain ⟨hq2w, hwW0⟩ := Finset.mem_inter.mp hw2
      have hw_cn : w ∈ G.neighborFinset u ∩ G.neighborFinset q₂ := Finset.mem_inter.mpr ⟨huw, hq2w⟩
      rw [hcn_eq, Finset.mem_insert, Finset.mem_singleton] at hw_cn
      have h0 := (Finset.mem_filter.mp hwW0).2
      rcases hw_cn with rfl | rfl
      · have h2 := (Finset.mem_filter.mp hq₁).2; rw [h0] at h2; simp at h2
      · exact (Finset.singleton_nonempty c).ne_empty ((Finset.mem_filter.mp hv).2.symm.trans h0)
    have hle1 : (G.neighborFinset u ∩ (G.neighborFinset q₁ ∩ W0)).card ≤ 1 := by
      have hsub : G.neighborFinset u ∩ (G.neighborFinset q₁ ∩ W0) ⊆
          G.neighborFinset u ∩ G.neighborFinset q₁ :=
        Finset.inter_subset_inter_left Finset.inter_subset_left
      exact (Finset.card_le_card hsub).trans (hG.srg.adj_common huq1).le
    have hcov : G.neighborFinset u ∩ W0 ⊆
        (G.neighborFinset u ∩ (G.neighborFinset q₁ ∩ W0)) ∪
        (G.neighborFinset u ∩ (G.neighborFinset q₂ ∩ W0)) ∪
        (G.neighborFinset u ∩ (W0 \ ((G.neighborFinset q₁ ∩ W0) ∪ (G.neighborFinset q₂ ∩ W0)))) := by
      intro w hw
      obtain ⟨huw, hwW0⟩ := Finset.mem_inter.mp hw
      by_cases h1 : w ∈ G.neighborFinset q₁ ∩ W0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨huw, h1⟩))
      · by_cases h2 : w ∈ G.neighborFinset q₂ ∩ W0
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨huw, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨huw, Finset.mem_sdiff.mpr ⟨hwW0, by simp [h1, h2]⟩⟩)
    have hbound := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  -- 3. Pigeonhole in `U` (`|U| = 3 < 2 + 2 = 4`): `x` and `y` share a common neighbor `w ∈ U ⊆ W₀`!
  have hxU : 2 ≤ (G.neighborFinset x ∩ U).card :=
    hge2_U hx hy hp₁ hp₂ hxy hp12 hxp1 hyp2
  have hyU : 2 ≤ (G.neighborFinset y ∩ U).card := by
    have h := hge2_U hy hx hp₂ hp₁ hxy.symm hp12.symm hyp2 hxp1
    have hswapU : W0 \ (A2 ∪ A1) = U := by dsimp only [U]; rw [Finset.union_comm]
    rwa [hswapU] at h
  have hinter_pos : 0 < ((G.neighborFinset x ∩ U) ∩ (G.neighborFinset y ∩ U)).card := by
    have hinc := Finset.card_union_add_card_inter (G.neighborFinset x ∩ U) (G.neighborFinset y ∩ U)
    have hunion_le : ((G.neighborFinset x ∩ U) ∪ (G.neighborFinset y ∩ U)).card ≤ U.card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter_pos
  obtain ⟨hwxU, hwyU⟩ := Finset.mem_inter.mp hw
  have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hwxU).1
  have hyw : G.Adj y w := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hwyU).1
  have hwW0 : w ∈ W0 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hwxU).2).1
  have hwH : w ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwW0).1).2
  -- 4. Contradiction with `λ = 1` on `x ~ y`: BOTH `w ∉ H` and `(e c).1 ∈ H` lie in `N(x) ∩ N(y)`!
  have hxc : G.Adj x (e c).1 :=
    (Finset.mem_filter.mp (by rw [(Finset.mem_filter.mp hx).2]; simp : c ∈ attachSet e x)).2
  have hyc : G.Adj y (e c).1 :=
    (Finset.mem_filter.mp (by rw [(Finset.mem_filter.mp hy).2]; simp : c ∈ attachSet e y)).2
  have hw_ne_c : w ≠ (e c).1 := fun h => hwH (h ▸ (e c).2)
  have hsub2 : ({w, (e c).1} : Finset V) ⊆ G.neighborFinset x ∩ G.neighborFinset y := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxw,
         (SimpleGraph.mem_neighborFinset G _ _).mpr hyw⟩
    · exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxc,
         (SimpleGraph.mem_neighborFinset G _ _).mpr hyc⟩
  have hle := Finset.card_le_card hsub2
  rw [Finset.card_pair hw_ne_c, hG.srg.adj_common hxy] at hle
  omega

/-- Local-no-`L₂(3)` proof that no vertex in `attachClass H e {a, b}` with `g8915.Adj a b`
(i.e. `p₀₁` or `p₂₅`) can be adjacent to any other outer vertex `q ∉ H` sharing `a` or `b`
(since `(e a).1 ~ (e b).1` already saturates `λ = 1` on `p ~ (e a).1` and `p ~ (e b).1`). -/
private lemma no_adj_of_shared_adj_rim (hG : IsConway99 G) {H : Finset V}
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

/-- Local-no-`L₂(3)` bit extraction `pBit (pGraphMask G H e) j = pEdgeBit G H e j`. -/
private lemma pBit_pGraphMask_k2 (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) (j : Fin 7) :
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

/-- **Concrete `mask 2` `D₄` `K₂`-Mate Exclusion Corollary (`conway99_g8915_mask2_d4_k2_mate_exclusion`):**
In ANY Conway-99 graph (NO global `#L₂(3) = 0`, NO symmetry assumption, ZERO floating point),
if `H ≅ g8[915]` does not locally extend to an `L₂(3)` and has `pGraphMask G H e = 2` (unique
`P`-edge `b₁ = ({0, 2}, {1, 2})`), then for the unique vertices `p₁ ∈ attachClass H e {0, 2}` and
`p₂ ∈ attachClass H e {1, 2}`:
1. `G.Adj p₁ p₂`,
2. `|N(p₁) ∩ W₀| = 5` and `|N(p₂) ∩ W₀| = 5`,
3. `N(p₁) ∩ N(p₂) ∩ W₀ = ∅` (since `(e 2).1 ∈ H` already saturates `λ = 1` on `p₁ ~ p₂`), and
4. For EVERY core vertex `c ∈ g8915Core = {3, 4, 6, 7}` and EVERY adjacent `K₂`-pair
   `x, y ∈ attachClass H e {c}` (`G.Adj x y`), **`¬ (G.Adj x p₁ ∧ G.Adj y p₂)`**! -/
theorem conway99_g8915_mask2_d4_k2_mate_exclusion (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    (hmask : pGraphMask G H e = 2)
    {p₁ p₂ : V} (hp₁ : p₁ ∈ attachClass H e {0, 2}) (hp₂ : p₂ ∈ attachClass H e {1, 2}) :
    G.Adj p₁ p₂ ∧
    (G.neighborFinset p₁ ∩ attachClass H e ∅).card = 5 ∧
    (G.neighborFinset p₂ ∩ attachClass H e ∅).card = 5 ∧
    G.neighborFinset p₁ ∩ G.neighborFinset p₂ ∩ attachClass H e ∅ = ∅ ∧
    ∀ c ∈ g8915Core, ∀ x ∈ attachClass H e {c}, ∀ y ∈ attachClass H e {c},
      G.Adj x y → ¬ (G.Adj x p₁ ∧ G.Adj y p₂) := by
  have hP1 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).2
  have hc02 : attachClass H e {0, 2} = {p₁} := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hP1.2.2.2.2.2.2.2.2.2.2.1
    rw [hz, Finset.mem_singleton] at hp₁; subst hp₁; exact hz
  have hc12 : attachClass H e {1, 2} = {p₂} := by
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hP1.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hz, Finset.mem_singleton] at hp₂; subst hp₂; exact hz
  have hbit : ∀ j : Fin 7, pEdgeBit G H e j = pBit 2 j := fun j => by
    rw [← pBit_pGraphMask_k2 H e j, hmask]
  -- Helper: zero `pEdgeBit` implies zero adjacency between the two pair classes
  have hno_adj_bit : ∀ (j : Fin 7), pBit 2 j = 0 →
      ∀ x ∈ attachClass H e (pEdgePair j).1, ∀ y ∈ attachClass H e (pEdgePair j).2, ¬ G.Adj x y := by
    intro j hj x hx y hy hadj
    have h0 : pEdgeBit G H e j = 0 := (hbit j).trans hj
    have hdir0 : dirEdgeCount G (attachClass H e (pEdgePair j).1) (attachClass H e (pEdgePair j).2) = 0 := by
      unfold pEdgeBit at h0
      by_cases h : dirEdgeCount G (attachClass H e (pEdgePair j).1) (attachClass H e (pEdgePair j).2) = 0
      · exact h
      · simp [h] at h0
    have hpos : 0 < (G.neighborFinset x ∩ attachClass H e (pEdgePair j).2).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hy⟩⟩
    have hle : (G.neighborFinset x ∩ attachClass H e (pEdgePair j).2).card ≤
        dirEdgeCount G (attachClass H e (pEdgePair j).1) (attachClass H e (pEdgePair j).2) :=
      Finset.single_le_sum (f := fun z => (G.neighborFinset z ∩ attachClass H e (pEdgePair j).2).card)
        (fun _ _ => Nat.zero_le _) hx
    omega
  -- 1. `G.Adj p₁ p₂` from bit `1` = `1`
  have hp12 : G.Adj p₁ p₂ := by
    have h1 : pEdgeBit G H e 1 = 1 := (hbit 1).trans (by decide)
    have hne0 : dirEdgeCount G (attachClass H e {0, 2}) (attachClass H e {1, 2}) ≠ 0 := by
      change dirEdgeCount G (attachClass H e (pEdgePair 1).1) (attachClass H e (pEdgePair 1).2) ≠ 0
      intro h0; unfold pEdgeBit at h1; rw [h0] at h1; simp at h1
    rw [hc02, hc12] at hne0
    unfold dirEdgeCount at hne0
    rw [Finset.sum_singleton] at hne0
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
    obtain ⟨h1', h2'⟩ := Finset.mem_inter.mp hz
    rw [Finset.mem_singleton] at h2'; subst h2'
    exact (SimpleGraph.mem_neighborFinset G _ _).mp h1'
  -- 2. Both `p₁, p₂ ∈ g8915PSet H e`, and `N(p₁) ∩ P = {p₂}`, `N(p₂) ∩ P = {p₁}`
  have hp1_P : p₁ ∈ g8915PSet H e :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp₁).1, by rw [(Finset.mem_filter.mp hp₁).2]; decide⟩
  have hp2_P : p₂ ∈ g8915PSet H e :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp₂).1, by rw [(Finset.mem_filter.mp hp₂).2]; decide⟩
  have hp_cases : ∀ q ∈ g8915PSet H e,
      q ∈ attachClass H e {0, 1} ∨ q ∈ attachClass H e {2, 5} ∨
      q ∈ attachClass H e {0, 2} ∨ q ∈ attachClass H e {1, 2} ∨
      q ∈ attachClass H e {0, 5} ∨ q ∈ attachClass H e {1, 5} := by
    intro q hq
    obtain ⟨hqOut, h2⟩ := Finset.mem_filter.mp hq
    obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp h2
    have hsub := pair_subset_rim_k2 hG e (Finset.mem_sdiff.mp hqOut).2 (by omega)
    have haR : a ∈ g8915Rim := hsub (by rw [hEq]; simp)
    have hbR : b ∈ g8915Rim := hsub (by rw [hEq]; simp)
    have h6 : ({a, b} : Finset (Fin 8)) = {0, 1} ∨ ({a, b} : Finset (Fin 8)) = {2, 5} ∨
        ({a, b} : Finset (Fin 8)) = {0, 2} ∨ ({a, b} : Finset (Fin 8)) = {1, 2} ∨
        ({a, b} : Finset (Fin 8)) = {0, 5} ∨ ({a, b} : Finset (Fin 8)) = {1, 5} :=
      (by decide : ∀ x y : Fin 8, x ∈ g8915Rim → y ∈ g8915Rim → x ≠ y →
        ({x, y} : Finset (Fin 8)) = {0, 1} ∨ ({x, y} : Finset (Fin 8)) = {2, 5} ∨
        ({x, y} : Finset (Fin 8)) = {0, 2} ∨ ({x, y} : Finset (Fin 8)) = {1, 2} ∨
        ({x, y} : Finset (Fin 8)) = {0, 5} ∨ ({x, y} : Finset (Fin 8)) = {1, 5}) a b haR hbR hab
    rcases h6 with h | h | h | h | h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hqOut, hEq.trans h⟩)
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hqOut, hEq.trans h⟩))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hqOut, hEq.trans h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hqOut, hEq.trans h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hqOut, hEq.trans h⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hqOut, hEq.trans h⟩)))))
  have hp1_nbhdP : G.neighborFinset p₁ ∩ g8915PSet H e = {p₂} := by
    ext q; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hp1q, hqP⟩
      have hp1H : p₁ ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp₁).1).2
      rcases hp_cases q hqP with h01 | h25 | h02 | h12 | h05 | h15
      · exact (no_adj_of_shared_adj_rim hG e (by decide : g8915.Adj 0 1) h01 hp1H
          (by rw [(Finset.mem_filter.mp hp₁).2]; simp) hp1q.symm).elim
      · exact (no_adj_of_shared_adj_rim hG e (by decide : g8915.Adj 2 5) h25 hp1H
          (by rw [(Finset.mem_filter.mp hp₁).2]; simp) hp1q.symm).elim
      · rw [hc02, Finset.mem_singleton] at h02; rw [h02] at hp1q; exact (G.loopless.irrefl p₁ hp1q).elim
      · rw [hc12, Finset.mem_singleton] at h12; exact h12
      · exact (hno_adj_bit 2 (by decide) p₁ hp₁ q h05 hp1q).elim
      · exact (hno_adj_bit 3 (by decide) p₁ hp₁ q h15 hp1q).elim
    · rintro rfl; exact ⟨hp12, hp2_P⟩
  have hp2_nbhdP : G.neighborFinset p₂ ∩ g8915PSet H e = {p₁} := by
    ext q; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hp2q, hqP⟩
      have hp2H : p₂ ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp₂).1).2
      rcases hp_cases q hqP with h01 | h25 | h02 | h12 | h05 | h15
      · have h10 : q ∈ attachClass H e {1, 0} := by
          simpa only [Finset.pair_comm] using h01
        exact (no_adj_of_shared_adj_rim hG e (by decide : g8915.Adj 1 0) h10 hp2H
          (by rw [(Finset.mem_filter.mp hp₂).2]; simp) hp2q.symm).elim
      · exact (no_adj_of_shared_adj_rim hG e (by decide : g8915.Adj 2 5) h25 hp2H
          (by rw [(Finset.mem_filter.mp hp₂).2]; simp) hp2q.symm).elim
      · rw [hc02, Finset.mem_singleton] at h02; exact h02
      · rw [hc12, Finset.mem_singleton] at h12; rw [h12] at hp2q; exact (G.loopless.irrefl p₂ hp2q).elim
      · exact (hno_adj_bit 4 (by decide) p₂ hp₂ q h05 hp2q).elim
      · exact (hno_adj_bit 5 (by decide) p₂ hp₂ q h15 hp2q).elim
    · rintro rfl; exact ⟨hp12.symm, hp1_P⟩
  have hcard1 : (G.neighborFinset p₁ ∩ attachClass H e ∅).card = 5 := by
    rw [conway99_g8915_p_w0_deg_of_no_local_l23 hG e hNoLocalL23 hp1_P, hp1_nbhdP, Finset.card_singleton]
  have hcard2 : (G.neighborFinset p₂ ∩ attachClass H e ∅).card = 5 := by
    rw [conway99_g8915_p_w0_deg_of_no_local_l23 hG e hNoLocalL23 hp2_P, hp2_nbhdP, Finset.card_singleton]
  -- 3. `N(p₁) ∩ N(p₂) ∩ W₀ = ∅` because `(e 2).1 ∈ H` is their unique common neighbor (`λ = 1`)
  have hdisjW0 : G.neighborFinset p₁ ∩ G.neighborFinset p₂ ∩ attachClass H e ∅ = ∅ := by
    have he2_mem : (e 2).1 ∈ G.neighborFinset p₁ ∩ G.neighborFinset p₂ := Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
         (Finset.mem_filter.mp (by rw [(Finset.mem_filter.mp hp₁).2]; simp : (2 : Fin 8) ∈ attachSet e p₁)).2,
       (SimpleGraph.mem_neighborFinset G _ _).mpr
         (Finset.mem_filter.mp (by rw [(Finset.mem_filter.mp hp₂).2]; simp : (2 : Fin 8) ∈ attachSet e p₂)).2⟩
    refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_
    obtain ⟨hw12, hwW0⟩ := Finset.mem_inter.mp hw
    have hcard1' : (G.neighborFinset p₁ ∩ G.neighborFinset p₂).card = 1 := hG.srg.adj_common hp12
    have hweq : w = (e 2).1 := Finset.card_le_one.mp hcard1'.le w hw12 (e 2).1 he2_mem
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwW0).1).2 (hweq ▸ (e 2).2)
  exact ⟨hp12, hcard1, hcard2, hdisjW0, fun c hc x hx y hy hxy =>
    conway99_g8915_d4_k2_mate_exclusion hG e hNoLocalL23 hp1_P hp2_P hp12 hcard1 hcard2 hdisjW0
      hc hx hy hxy⟩

private lemma aut_image_core_k2 (g : Fin 8) (c : Fin 8) (hc : c ∈ g8915Core) :
    (g8915Aut g).symm c ∈ g8915Core := by
  revert g c hc; decide

private lemma attachClass_comp_aut_k2 (H : Finset V) (e : g8915 ≃g G.induce (H : Set V))
    (g : Fin 8) (S : Finset (Fin 8)) :
    attachClass H ((g8915Aut g).trans e) S = attachClass H e (S.image (g8915Aut g)) := by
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

private lemma pGraphMask_comp_aut_k2 (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) (g : Fin 8) :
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
  have haut : ∀ (g' : Fin 8) (j : Fin 7),
      ((pEdgePair j).1.image (g8915Aut g') = (pEdgePair (autBitPull g' j)).1 ∧
       (pEdgePair j).2.image (g8915Aut g') = (pEdgePair (autBitPull g' j)).2) ∨
      ((pEdgePair j).1.image (g8915Aut g') = (pEdgePair (autBitPull g' j)).2 ∧
       (pEdgePair j).2.image (g8915Aut g') = (pEdgePair (autBitPull g' j)).1) := by decide
  have hbit : ∀ j : Fin 7,
      pEdgeBit G H ((g8915Aut g).trans e) j = pBit (pGraphMask G H e) (autBitPull g j) := fun j => by
    rw [pBit_pGraphMask_k2]; unfold pEdgeBit
    rw [attachClass_comp_aut_k2, attachClass_comp_aut_k2]
    rcases haut g j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, hcomm]
  apply Fin.ext
  conv_lhs => unfold pGraphMask
  conv_rhs => unfold pullPMask
  dsimp only
  rw [hbit 0, hbit 1, hbit 2, hbit 3, hbit 4, hbit 5, hbit 6]

/-- **Full `C₄`-Edge Orbit (`mask ∈ {2, 4, 32, 64}`) `D₄` `K₂`-Mate Exclusion Corollary
(`conway99_g8915_c4_edge_orbit_d4_k2_mate_exclusion`):**
For EVERY `C₄`-edge mask in the `Aut(g8[915])`-orbit of `mask 2` (`j ∈ {1, 2, 5, 6}`,
`pGraphMask G H e = 2^j`), NO adjacent `K₂`-pair `x ~ y` inside any `D₄(c)` (`c ∈ g8915Core`) can
satisfy `x ~ p₁` and `y ~ p₂` where `p₁, p₂` are the unique endpoints of the `P`-edge `pEdgePair j`. -/
theorem conway99_g8915_c4_edge_orbit_d4_k2_mate_exclusion (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    {j : Fin 7} (hj : j ∈ ({1, 2, 5, 6} : Finset (Fin 7)))
    (hmask : pGraphMask G H e = pSingleBitMask j)
    {p₁ p₂ : V} (hp₁ : p₁ ∈ attachClass H e (pEdgePair j).1)
    (hp₂ : p₂ ∈ attachClass H e (pEdgePair j).2)
    {c : Fin 8} (hc : c ∈ g8915Core)
    {x y : V} (hx : x ∈ attachClass H e {c}) (hy : y ∈ attachClass H e {c})
    (hxy : G.Adj x y) :
    ¬ (G.Adj x p₁ ∧ G.Adj y p₂) := by
  obtain ⟨g, hpull2, himg⟩ := aut_pull_c4_edge_to_mask2 j hj
  let e' := (g8915Aut g).trans e
  have hmask' : pGraphMask G H e' = 2 := by
    dsimp only [e']; rw [pGraphMask_comp_aut_k2, hmask, hpull2]
  let c' := (g8915Aut g).symm c
  have hc' : c' ∈ g8915Core := aut_image_core_k2 g c hc
  have hsc : ({c'} : Finset (Fin 8)).image (g8915Aut g) = {c} := by
    dsimp only [c']; simp
  have hx' : x ∈ attachClass H e' {c'} := by
    dsimp only [e']; rw [attachClass_comp_aut_k2, hsc]; exact hx
  have hy' : y ∈ attachClass H e' {c'} := by
    dsimp only [e']; rw [attachClass_comp_aut_k2, hsc]; exact hy
  rcases himg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp₁' : p₁ ∈ attachClass H e' {0, 2} := by
      dsimp only [e']; rw [attachClass_comp_aut_k2, h1]; exact hp₁
    have hp₂' : p₂ ∈ attachClass H e' {1, 2} := by
      dsimp only [e']; rw [attachClass_comp_aut_k2, h2]; exact hp₂
    exact (conway99_g8915_mask2_d4_k2_mate_exclusion hG e' hNoLocalL23 hmask' hp₁' hp₂').2.2.2.2
      c' hc' x hx' y hy' hxy
  · have hp₁' : p₂ ∈ attachClass H e' {0, 2} := by
      dsimp only [e']; rw [attachClass_comp_aut_k2, h1]; exact hp₂
    have hp₂' : p₁ ∈ attachClass H e' {1, 2} := by
      dsimp only [e']; rw [attachClass_comp_aut_k2, h2]; exact hp₁
    rintro ⟨hxp1, hyp2⟩
    exact (conway99_g8915_mask2_d4_k2_mate_exclusion hG e' hNoLocalL23 hmask' hp₁' hp₂').2.2.2.2
      c' hc' y hy' x hx' hxy.symm ⟨hyp2, hxp1⟩

end G8915K2Mate

end Graphs.Conway99
