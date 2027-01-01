import Graphs.Conway99.L23Structure

/-!
# Two Vertex-Disjoint Induced `L₂(3)` Subgraphs in Conway-99 (`TwoDisjointL23`)

Unconditional, zero-symmetry, pure-integer Lean 4 formalization of the Wave 32 `[V3-11]`
matching lock and outer-cell decomposition for any two vertex-disjoint induced
`L₂(3) = srg(9, 4, 1, 2)` subgraphs `H₁, H₂` inside a Conway-family graph `srg(v, k, 1, 2)`
and specifically inside Conway-99 (`srg(99, 14, 1, 2)`):

1. **General Conway-family matching & path double-counting** (`two_disjoint_l23_matching`,
   `two_disjoint_l23_outer_degClass_partition`, `two_disjoint_l23_path_double_count`):
   In ANY `srg(v, k, 1, 2)` (`IsConwayFamily G k`), every vertex outside `H_i` has at most `1`
   neighbor in `H_i`, so `E(H₁, H₂)` is a matching of size `m ≤ 9`, and counting `2`-paths
   `v - u - w` (`v ∈ H₁`, `w ∈ H₂`, `u ∈ V`) in two ways yields the exact identity
   `n₁₁ + 9 m = 162` (equivalently `n₁₁ = 162 - 9 m`), where `n_{d₁ d₂}` counts outer vertices
   `u ∈ W := V \ (H₁ ∪ H₂)` with `(|N(u) ∩ H₁|, |N(u) ∩ H₂|) = (d₁, d₂)`.
2. **Conway-99 exact matching lock** (`two_disjoint_l23_matching_lock`,
   `two_disjoint_l23_perfect_matching`):
   When `|V| = 99`, `|W| = 81`, so `162 - 9 m = n₁₁ ≤ 81` forces **`m = 9`** (`E(H₁, H₂)` is
   a **perfect matching** `P : H₁ ≃ H₂`) and **`n₁₁ = 81, n₁₀ = n₀₁ = n₀₀ = 0`** (every one of
   the `81` outer vertices has exact degree `1` in `H₁` and exact degree `1` in `H₂`).
3. **Exact `81 − 2 · ov` joint outer-cell partition & outer-graph laws**
   (`two_disjoint_l23_outer_partition_jointCells`, `two_disjoint_l23_jointCell_card_diag`,
   `two_disjoint_l23_jointCell_card_offdiag`, `two_disjoint_l23_cell_histogram`,
   `two_disjoint_l23_overlap_extremes`, `two_disjoint_l23_outer_deg_twelve`,
   `two_disjoint_l23_jointCell_independent_and_diag_isolated`):
   Setting `ov := matchOverlap G H₁ H₂ ≤ 18` for the number of undirected edges of `H₁`
   preserved by `P`, the `81` outer vertices partition into `81 − 2 · ov` non-empty joint cells
   `C(v, w) = (N(v) ∩ N(w)) \ (H₁ ∪ H₂)`:
   - `9` diagonal cells (`w = P v`), each of exact size `1`;
   - `72 − 4 · ov` off-diagonal mixed cells, each of exact size `1`;
   - `2 · ov` off-diagonal preserved-non-edge cells, each of exact size `2`;
   - `2 · ov` off-diagonal preserved-edge cells, each empty (size `0`).
   At the two extremes, `ov = 0` iff `P` is an anti-automorphism (`81` cells of size `1`), and
   `ov = 18` iff `P` is an isomorphism (`45` non-empty cells: `9` size-`1` and `36` size-`2`).
   Moreover `G[W]` is `12`-regular (`486` edges), every joint cell `C(v, w)` is an independent
   set, and every diagonal outer vertex is isolated from the rest of its `H₁`- and `H₂`-fibers.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section TwoDisjointL23Defs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed cross-edges `(v, w) ∈ H₁ × H₂` with `G.Adj v w`. -/
def crossEdges (G : SimpleGraph V) [DecidableRel G.Adj] (H₁ H₂ : Finset V) : Finset (V × V) :=
  (H₁ ×ˢ H₂).filter fun p => G.Adj p.1 p.2

/-- The outer vertex set `W = V \ (H₁ ∪ H₂)` outside `H₁ ∪ H₂`. -/
def outerSet (H₁ H₂ : Finset V) : Finset V :=
  Finset.univ \ (H₁ ∪ H₂)

/-- Outer vertices `u ∈ W` with exact degree pair `(d₁, d₂)` into `(H₁, H₂)`. -/
def outerDegClass (G : SimpleGraph V) [DecidableRel G.Adj]
    (H₁ H₂ : Finset V) (d₁ d₂ : ℕ) : Finset V :=
  (outerSet H₁ H₂).filter fun u =>
    (G.neighborFinset u ∩ H₁).card = d₁ ∧ (G.neighborFinset u ∩ H₂).card = d₂

/-- Joint outer cell `C(v, w) = (N(v) ∩ N(w)) \ (H₁ ∪ H₂)` of outer vertices attached to
`v ∈ H₁` and `w ∈ H₂`. -/
def jointCell (G : SimpleGraph V) [DecidableRel G.Adj]
    (H₁ H₂ : Finset V) (v w : V) : Finset V :=
  (G.neighborFinset v ∩ G.neighborFinset w) \ (H₁ ∪ H₂)

/-- Ordered edges `(v₁, v₂)` of `H₁` whose matching images in `H₂` are also adjacent. -/
def dirMatchOverlapSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (H₁ H₂ : Finset V) : Finset (V × V) :=
  (H₁ ×ˢ H₁).filter fun p =>
    G.Adj p.1 p.2 ∧ ∃ w₁ ∈ H₂, ∃ w₂ ∈ H₂, G.Adj p.1 w₁ ∧ G.Adj p.2 w₂ ∧ G.Adj w₁ w₂

/-- Undirected edges `{v₁, v₂}` of `H₁` whose matching images in `H₂` are also adjacent. -/
def matchOverlapEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (H₁ H₂ : Finset V) : Finset (Finset V) :=
  (dirMatchOverlapSet G H₁ H₂).image fun p => ({p.1, p.2} : Finset V)

/-- Number `ov` of undirected edges of `H₁` mapped to edges of `H₂` by `E(H₁, H₂)`. -/
def matchOverlap (G : SimpleGraph V) [DecidableRel G.Adj] (H₁ H₂ : Finset V) : ℕ :=
  (matchOverlapEdges G H₁ H₂).card

end TwoDisjointL23Defs

/-! ### Section 1: General Conway-Family Matching and `2`-Path Double Counting -/

section GeneralConwayFamily

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma card_crossEdges_eq_sum_fst (H₁ H₂ : Finset V) :
    (crossEdges G H₁ H₂).card = ∑ v ∈ H₁, (G.neighborFinset v ∩ H₂).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := H₁) (by
    intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hbi : (crossEdges G H₁ H₂).filter (fun p => p.1 = v) =
      (G.neighborFinset v ∩ H₂).image (fun w => (v, w)) := by
    ext ⟨a, b⟩
    simp only [crossEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Finset.mem_inter, SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_, hb⟩, hab⟩, rfl⟩
      exact ⟨b, ⟨hab, hb⟩, rfl, rfl⟩
    · rintro ⟨w, ⟨hvw, hw⟩, rfl, rfl⟩
      exact ⟨⟨⟨hv, hw⟩, hvw⟩, rfl⟩
  rw [hbi, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]

private lemma card_crossEdges_eq_sum_snd (H₁ H₂ : Finset V) :
    (crossEdges G H₁ H₂).card = ∑ w ∈ H₂, (G.neighborFinset w ∩ H₁).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := H₂) (by
    intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hbi : (crossEdges G H₁ H₂).filter (fun p => p.2 = w) =
      (G.neighborFinset w ∩ H₁).image (fun v => (v, w)) := by
    ext ⟨a, b⟩
    simp only [crossEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Finset.mem_inter, SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, hab⟩, rfl⟩
      exact ⟨a, ⟨G.adj_symm hab, ha⟩, rfl, rfl⟩
    · rintro ⟨v, ⟨hwv, hv⟩, rfl, rfl⟩
      exact ⟨⟨⟨hv, hw⟩, G.adj_symm hwv⟩, rfl⟩
  rw [hbi, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using h

private lemma sum_neighbor_inter_comm (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  rw [← card_crossEdges_eq_sum_fst A B, card_crossEdges_eq_sum_snd A B]

/-- **Matching Property (`IsConwayFamily G k`):**
For any two vertex-disjoint induced `L₂(3)` subgraphs `H₁, H₂` of any `srg(v, k, 1, 2)`,
every vertex outside `H_i` has at most `1` neighbor in `H_i`, so `E(H₁, H₂)` is a matching
of size `m ≤ 9`. -/
theorem two_disjoint_l23_matching {k : ℕ} (hG : IsConwayFamily G k)
    {H₁ H₂ : Finset V} (hH₁ : IsInducedL23 G H₁) (hH₂ : IsInducedL23 G H₂)
    (hDisj : Disjoint H₁ H₂) :
    (∀ u ∉ H₁, (G.neighborFinset u ∩ H₁).card ≤ 1) ∧
    (∀ u ∉ H₂, (G.neighborFinset u ∩ H₂).card ≤ 1) ∧
    (∀ v ∈ H₁, (G.neighborFinset v ∩ H₂).card ≤ 1) ∧
    (∀ w ∈ H₂, (G.neighborFinset w ∩ H₁).card ≤ 1) ∧
    (∀ p ∈ crossEdges G H₁ H₂, ∀ q ∈ crossEdges G H₁ H₂,
      (p.1 = q.1 ∨ p.2 = q.2) → p = q) ∧
    (crossEdges G H₁ H₂).card ≤ 9 := by
  have h1 : ∀ u ∉ H₁, (G.neighborFinset u ∩ H₁).card ≤ 1 :=
    fun _ hu => tight_subgraph_le_one hG hH₁ hu
  have h2 : ∀ u ∉ H₂, (G.neighborFinset u ∩ H₂).card ≤ 1 :=
    fun _ hu => tight_subgraph_le_one hG hH₂ hu
  have hv2 : ∀ v ∈ H₁, (G.neighborFinset v ∩ H₂).card ≤ 1 :=
    fun v hv => h2 v (Finset.disjoint_left.mp hDisj hv)
  have hw1 : ∀ w ∈ H₂, (G.neighborFinset w ∩ H₁).card ≤ 1 :=
    fun w hw => h1 w (Finset.disjoint_right.mp hDisj hw)
  refine ⟨h1, h2, hv2, hw1, ?_, ?_⟩
  · intro p hp q hq hshare
    simp only [crossEdges, Finset.mem_filter, Finset.mem_product] at hp hq
    rcases hshare with hfst | hsnd
    · have hle : (G.neighborFinset p.1 ∩ H₂).card ≤ 1 := hv2 p.1 hp.1.1
      have hp2 : p.2 ∈ G.neighborFinset p.1 ∩ H₂ :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hp.2, hp.1.2⟩
      have hq2 : q.2 ∈ G.neighborFinset p.1 ∩ H₂ :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (hfst ▸ hq.2), hq.1.2⟩
      exact Prod.ext hfst (Finset.card_le_one.mp hle p.2 hp2 q.2 hq2)
    · have hle : (G.neighborFinset p.2 ∩ H₁).card ≤ 1 := hw1 p.2 hp.1.2
      have hp1 : p.1 ∈ G.neighborFinset p.2 ∩ H₁ :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hp.2), hp.1.1⟩
      have hq1 : q.1 ∈ G.neighborFinset p.2 ∩ H₁ :=
        Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm (hsnd ▸ hq.2)), hq.1.1⟩
      exact Prod.ext (Finset.card_le_one.mp hle p.1 hp1 q.1 hq1) hsnd
  · rw [card_crossEdges_eq_sum_fst]
    calc ∑ v ∈ H₁, (G.neighborFinset v ∩ H₂).card
        ≤ ∑ _v ∈ H₁, 1 := Finset.sum_le_sum fun v hv => hv2 v hv
      _ = 9 := by simp [hH₁.card_eq]

/-- **Outer Degree-Class Partition (`IsConwayFamily G k`):**
In any `srg(v, k, 1, 2)`, `outerSet H₁ H₂` partitions into the `4` degree classes
`(d₁, d₂) ∈ {(1, 1), (1, 0), (0, 1), (0, 0)}`, `4 ≤ k`, and the cross-boundary degree sums give
`n₁₁ + n₁₀ + m = 9 (k - 4)` and `n₁₁ + n₀₁ + m = 9 (k - 4)`. -/
theorem two_disjoint_l23_outer_degClass_partition {k : ℕ} (hG : IsConwayFamily G k)
    {H₁ H₂ : Finset V} (hH₁ : IsInducedL23 G H₁) (hH₂ : IsInducedL23 G H₂)
    (hDisj : Disjoint H₁ H₂) :
    4 ≤ k ∧
    (outerDegClass G H₁ H₂ 1 1).card + (outerDegClass G H₁ H₂ 1 0).card +
      (outerDegClass G H₁ H₂ 0 1).card + (outerDegClass G H₁ H₂ 0 0).card =
      (outerSet H₁ H₂).card ∧
    (outerDegClass G H₁ H₂ 1 1).card + (outerDegClass G H₁ H₂ 1 0).card +
      (crossEdges G H₁ H₂).card = 9 * (k - 4) ∧
    (outerDegClass G H₁ H₂ 1 1).card + (outerDegClass G H₁ H₂ 0 1).card +
      (crossEdges G H₁ H₂).card = 9 * (k - 4) := by
  have h4k : 4 ≤ k := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hH₁.card_eq]; omega : 0 < H₁.card)
    have hle : (G.neighborFinset x ∩ H₁).card ≤ (G.neighborFinset x).card :=
      Finset.card_le_card Finset.inter_subset_left
    rw [hH₁.deg x hx, hG.deg x] at hle
    exact hle
  have hpart_disj : ∀ a₁ a₂ b₁ b₂, (a₁ ≠ b₁ ∨ a₂ ≠ b₂) →
      Disjoint (outerDegClass G H₁ H₂ a₁ a₂) (outerDegClass G H₁ H₂ b₁ b₂) := by
    intro a₁ a₂ b₁ b₂ hne
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [outerDegClass, Finset.mem_filter] at hu1 hu2
    rcases hne with h | h
    · exact h (hu1.2.1.symm.trans hu2.2.1)
    · exact h (hu1.2.2.symm.trans hu2.2.2)
  have hdeg_le : ∀ u ∈ outerSet H₁ H₂,
      (G.neighborFinset u ∩ H₁).card ≤ 1 ∧ (G.neighborFinset u ∩ H₂).card ≤ 1 := by
    intro u hu
    simp only [outerSet, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and,
      not_or] at hu
    exact ⟨tight_subgraph_le_one hG hH₁ hu.1, tight_subgraph_le_one hG hH₂ hu.2⟩
  have hunion :
      ((outerDegClass G H₁ H₂ 1 1 ∪ outerDegClass G H₁ H₂ 1 0) ∪
        outerDegClass G H₁ H₂ 0 1) ∪ outerDegClass G H₁ H₂ 0 0 = outerSet H₁ H₂ := by
    ext u
    simp only [Finset.mem_union, outerDegClass, Finset.mem_filter]
    constructor
    · rintro (((h | h) | h) | h) <;> exact h.1
    · intro hu
      obtain ⟨hd1, hd2⟩ := hdeg_le u hu
      have h1 : (G.neighborFinset u ∩ H₁).card = 0 ∨ (G.neighborFinset u ∩ H₁).card = 1 := by omega
      have h2 : (G.neighborFinset u ∩ H₂).card = 0 ∨ (G.neighborFinset u ∩ H₂).card = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Or.inr ⟨hu, h1, h2⟩
      · exact Or.inl (Or.inr ⟨hu, h1, h2⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨hu, h1, h2⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hu, h1, h2⟩))
  have hcard_sum :
      (outerDegClass G H₁ H₂ 1 1).card + (outerDegClass G H₁ H₂ 1 0).card +
        (outerDegClass G H₁ H₂ 0 1).card + (outerDegClass G H₁ H₂ 0 0).card =
        (outerSet H₁ H₂).card := by
    rw [← hunion, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint]
    · exact hpart_disj 1 1 1 0 (Or.inr (by decide))
    · simp only [Finset.disjoint_union_left]
      exact ⟨hpart_disj 1 1 0 1 (Or.inl (by decide)), hpart_disj 1 0 0 1 (Or.inl (by decide))⟩
    · simp only [Finset.disjoint_union_left]
      exact ⟨⟨hpart_disj 1 1 0 0 (Or.inl (by decide)), hpart_disj 1 0 0 0 (Or.inl (by decide))⟩,
        hpart_disj 0 1 0 0 (Or.inr (by decide))⟩
  -- Helper for total edges out of an induced `L₂(3)` into `H_other` + `W`
  have hedge_H1 :
      (outerDegClass G H₁ H₂ 1 1).card + (outerDegClass G H₁ H₂ 1 0).card +
        (crossEdges G H₁ H₂).card = 9 * (k - 4) := by
    have hsumW :
        ∑ u ∈ outerSet H₁ H₂, (G.neighborFinset u ∩ H₁).card =
          (outerDegClass G H₁ H₂ 1 1).card + (outerDegClass G H₁ H₂ 1 0).card := by
      have hterm : ∀ u ∈ outerSet H₁ H₂,
          (G.neighborFinset u ∩ H₁).card =
            if u ∈ outerDegClass G H₁ H₂ 1 1 ∪ outerDegClass G H₁ H₂ 1 0 then 1 else 0 := by
        intro u hu
        obtain ⟨hd1, hd2⟩ := hdeg_le u hu
        simp only [Finset.mem_union, outerDegClass, Finset.mem_filter, hu, true_and]
        split_ifs with h
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
        · omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem,
        Finset.sum_const, smul_eq_mul, mul_one]
      have hsub : outerDegClass G H₁ H₂ 1 1 ∪ outerDegClass G H₁ H₂ 1 0 ⊆ outerSet H₁ H₂ := by
        intro u hu
        rcases Finset.mem_union.mp hu with h | h <;> exact (Finset.mem_filter.mp h).1
      rw [Finset.inter_eq_right.mpr hsub,
        Finset.card_union_of_disjoint (hpart_disj 1 1 1 0 (Or.inr (by decide)))]
    have hH1_total :
        ∑ v ∈ H₁, (G.neighborFinset v ∩ outerSet H₁ H₂).card +
          ∑ v ∈ H₁, (G.neighborFinset v ∩ H₂).card = 9 * (k - 4) := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ v ∈ H₁,
          (G.neighborFinset v ∩ outerSet H₁ H₂).card + (G.neighborFinset v ∩ H₂).card = k - 4 := by
        intro v hv
        have hd1 : Disjoint (G.neighborFinset v ∩ outerSet H₁ H₂) (G.neighborFinset v ∩ H₂) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hxW : x ∈ outerSet H₁ H₂ := (Finset.mem_inter.mp hx1).2
          have hxH2 : x ∈ H₂ := (Finset.mem_inter.mp hx2).2
          simp only [outerSet, Finset.mem_sdiff, Finset.mem_union] at hxW
          exact hxW.2 (Or.inr hxH2)
        have hU : (G.neighborFinset v ∩ outerSet H₁ H₂) ∪ (G.neighborFinset v ∩ H₂) =
            G.neighborFinset v \ H₁ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, outerSet,
            Finset.mem_univ, true_and, not_or]
          constructor
          · rintro (⟨hx, hx1, _⟩ | ⟨hx, hx2⟩)
            · exact ⟨hx, hx1⟩
            · exact ⟨hx, Finset.disjoint_right.mp hDisj hx2⟩
          · rintro ⟨hx, hx1⟩
            by_cases hx2 : x ∈ H₂
            · exact Or.inr ⟨hx, hx2⟩
            · exact Or.inl ⟨hx, hx1, hx2⟩
        rw [← Finset.card_union_of_disjoint hd1, hU]
        have hs := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left :
          G.neighborFinset v ∩ H₁ ⊆ G.neighborFinset v)
        have hsd : G.neighborFinset v \ (G.neighborFinset v ∩ H₁) = G.neighborFinset v \ H₁ := by
          ext x; simp
        rw [hsd, hH₁.deg v hv, hG.deg v] at hs
        omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hH₁.card_eq]
    rw [card_crossEdges_eq_sum_fst, ← hsumW, ← sum_neighbor_inter_comm H₁ (outerSet H₁ H₂)]
    exact hH1_total
  have hedge_H2 :
      (outerDegClass G H₁ H₂ 1 1).card + (outerDegClass G H₁ H₂ 0 1).card +
        (crossEdges G H₁ H₂).card = 9 * (k - 4) := by
    have hsumW :
        ∑ u ∈ outerSet H₁ H₂, (G.neighborFinset u ∩ H₂).card =
          (outerDegClass G H₁ H₂ 1 1).card + (outerDegClass G H₁ H₂ 0 1).card := by
      have hterm : ∀ u ∈ outerSet H₁ H₂,
          (G.neighborFinset u ∩ H₂).card =
            if u ∈ outerDegClass G H₁ H₂ 1 1 ∪ outerDegClass G H₁ H₂ 0 1 then 1 else 0 := by
        intro u hu
        obtain ⟨hd1, hd2⟩ := hdeg_le u hu
        simp only [Finset.mem_union, outerDegClass, Finset.mem_filter, hu, true_and]
        split_ifs with h
        · rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2
        · omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem,
        Finset.sum_const, smul_eq_mul, mul_one]
      have hsub : outerDegClass G H₁ H₂ 1 1 ∪ outerDegClass G H₁ H₂ 0 1 ⊆ outerSet H₁ H₂ := by
        intro u hu
        rcases Finset.mem_union.mp hu with h | h <;> exact (Finset.mem_filter.mp h).1
      rw [Finset.inter_eq_right.mpr hsub,
        Finset.card_union_of_disjoint (hpart_disj 1 1 0 1 (Or.inl (by decide)))]
    have hH2_total :
        ∑ w ∈ H₂, (G.neighborFinset w ∩ outerSet H₁ H₂).card +
          ∑ w ∈ H₂, (G.neighborFinset w ∩ H₁).card = 9 * (k - 4) := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ w ∈ H₂,
          (G.neighborFinset w ∩ outerSet H₁ H₂).card + (G.neighborFinset w ∩ H₁).card = k - 4 := by
        intro w hw
        have hd1 : Disjoint (G.neighborFinset w ∩ outerSet H₁ H₂) (G.neighborFinset w ∩ H₁) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hxW : x ∈ outerSet H₁ H₂ := (Finset.mem_inter.mp hx1).2
          have hxH1 : x ∈ H₁ := (Finset.mem_inter.mp hx2).2
          simp only [outerSet, Finset.mem_sdiff, Finset.mem_union] at hxW
          exact hxW.2 (Or.inl hxH1)
        have hU : (G.neighborFinset w ∩ outerSet H₁ H₂) ∪ (G.neighborFinset w ∩ H₁) =
            G.neighborFinset w \ H₂ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, outerSet,
            Finset.mem_univ, true_and, not_or]
          constructor
          · rintro (⟨hx, _, hx2⟩ | ⟨hx, hx1⟩)
            · exact ⟨hx, hx2⟩
            · exact ⟨hx, Finset.disjoint_left.mp hDisj hx1⟩
          · rintro ⟨hx, hx2⟩
            by_cases hx1 : x ∈ H₁
            · exact Or.inr ⟨hx, hx1⟩
            · exact Or.inl ⟨hx, hx1, hx2⟩
        rw [← Finset.card_union_of_disjoint hd1, hU]
        have hs := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left :
          G.neighborFinset w ∩ H₂ ⊆ G.neighborFinset w)
        have hsd : G.neighborFinset w \ (G.neighborFinset w ∩ H₂) = G.neighborFinset w \ H₂ := by
          ext x; simp
        rw [hsd, hH₂.deg w hw, hG.deg w] at hs
        omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hH₂.card_eq]
    rw [card_crossEdges_eq_sum_snd, ← hsumW, ← sum_neighbor_inter_comm H₂ (outerSet H₁ H₂)]
    exact hH2_total
  exact ⟨h4k, hcard_sum, hedge_H1, hedge_H2⟩

/-- **Exact `2`-Path Double-Counting Identity (`IsConwayFamily G k`):**
Counting length-`2` paths `v - u - w` (`v ∈ H₁`, `w ∈ H₂`, `u ∈ V`) in two ways yields:
- `∑_{(v, w) ∈ H₁ × H₂} |N(v) ∩ N(w)| + m = 162` (from `λ = 1` on `m` edges and `μ = 2` on `81 - m` non-edges);
- `n₁₁ + 9 m = 162` (equivalently `n₁₁ = 162 - 9 m`), since middle vertices in `H₁`, `H₂`, `W`
  contribute `4 m`, `4 m`, and `n₁₁` respectively. -/
theorem two_disjoint_l23_path_double_count {k : ℕ} (hG : IsConwayFamily G k)
    {H₁ H₂ : Finset V} (hH₁ : IsInducedL23 G H₁) (hH₂ : IsInducedL23 G H₂)
    (hDisj : Disjoint H₁ H₂) :
    (∑ p ∈ H₁ ×ˢ H₂, (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card) +
      (crossEdges G H₁ H₂).card = 162 ∧
    (outerDegClass G H₁ H₂ 1 1).card + 9 * (crossEdges G H₁ H₂).card = 162 ∧
    (outerDegClass G H₁ H₂ 1 1).card = 162 - 9 * (crossEdges G H₁ H₂).card ∧
    ((outerDegClass G H₁ H₂ 1 1).card : ℤ) = 162 - 9 * ((crossEdges G H₁ H₂).card : ℤ) := by
  -- Way 1: sum over `(v, w) ∈ H₁ × H₂` using `λ = 1` and `μ = 2`
  have hway1 :
      (∑ p ∈ H₁ ×ˢ H₂, (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card) +
        (crossEdges G H₁ H₂).card = 162 := by
    rw [← Finset.sum_filter_add_sum_filter_not (H₁ ×ˢ H₂) (fun p => G.Adj p.1 p.2)]
    have hsum_adj :
        ∑ p ∈ (H₁ ×ˢ H₂).filter (fun p => G.Adj p.1 p.2),
          (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card = (crossEdges G H₁ H₂).card := by
      have hpt : ∀ p ∈ (H₁ ×ˢ H₂).filter (fun p => G.Adj p.1 p.2),
          (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card = 1 :=
        fun p hp => hG.adj_common (Finset.mem_filter.mp hp).2
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one]
      rfl
    have hsum_nonadj :
        ∑ p ∈ (H₁ ×ˢ H₂).filter (fun p => ¬ G.Adj p.1 p.2),
          (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card =
          2 * ((H₁ ×ˢ H₂).filter (fun p => ¬ G.Adj p.1 p.2)).card := by
      have hpt : ∀ p ∈ (H₁ ×ˢ H₂).filter (fun p => ¬ G.Adj p.1 p.2),
          (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card = 2 := by
        intro p hp
        obtain ⟨hp_prod, hnadj⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
        have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hDisj hp1 (h ▸ hp2)
        exact hG.nonadj_common hne hnadj
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard_split :
        (crossEdges G H₁ H₂).card +
          ((H₁ ×ˢ H₂).filter (fun p => ¬ G.Adj p.1 p.2)).card = 81 := by
      have h := card_filter_add_not (H₁ ×ˢ H₂) (fun p => G.Adj p.1 p.2)
      rw [Finset.card_product, hH₁.card_eq, hH₂.card_eq] at h
      exact h
    rw [hsum_adj, hsum_nonadj]
    omega
  -- Way 2: swap sum to middle vertex `u ∈ V = H₁ ⊔ H₂ ⊔ W`
  have hswap :
      ∑ p ∈ H₁ ×ˢ H₂, (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card =
        ∑ u : V, (G.neighborFinset u ∩ H₁).card * (G.neighborFinset u ∩ H₂).card := by
    have h1 : ∀ p ∈ H₁ ×ˢ H₂,
        (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card =
          ∑ u : V, if G.Adj u p.1 ∧ G.Adj u p.2 then 1 else 0 := by
      intro p _
      rw [Finset.sum_boole]
      congr 1
      ext u
      simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    have hset : (H₁ ×ˢ H₂).filter (fun p => G.Adj u p.1 ∧ G.Adj u p.2) =
        (G.neighborFinset u ∩ H₁) ×ˢ (G.neighborFinset u ∩ H₂) := by
      ext ⟨a, b⟩
      simp [SimpleGraph.mem_neighborFinset]
      tauto
    rw [hset, Finset.card_product]
  have huniv_split :
      ∑ u : V, (G.neighborFinset u ∩ H₁).card * (G.neighborFinset u ∩ H₂).card =
        (∑ u ∈ H₁, (G.neighborFinset u ∩ H₁).card * (G.neighborFinset u ∩ H₂).card) +
        (∑ u ∈ H₂, (G.neighborFinset u ∩ H₁).card * (G.neighborFinset u ∩ H₂).card) +
        (∑ u ∈ outerSet H₁ H₂, (G.neighborFinset u ∩ H₁).card * (G.neighborFinset u ∩ H₂).card) := by
    have hU : (H₁ ∪ H₂) ∪ outerSet H₁ H₂ = (Finset.univ : Finset V) := by
      ext u
      simp only [Finset.mem_union, outerSet, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    have hd_out : Disjoint (H₁ ∪ H₂) (outerSet H₁ H₂) := disjoint_sdiff_self_right
    rw [← hU, Finset.sum_union hd_out, Finset.sum_union hDisj]
  have hsum_H1 :
      ∑ u ∈ H₁, (G.neighborFinset u ∩ H₁).card * (G.neighborFinset u ∩ H₂).card =
        4 * (crossEdges G H₁ H₂).card := by
    have hpt : ∀ u ∈ H₁,
        (G.neighborFinset u ∩ H₁).card * (G.neighborFinset u ∩ H₂).card =
          4 * (G.neighborFinset u ∩ H₂).card := fun u hu => by rw [hH₁.deg u hu]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, ← card_crossEdges_eq_sum_fst]
  have hsum_H2 :
      ∑ u ∈ H₂, (G.neighborFinset u ∩ H₁).card * (G.neighborFinset u ∩ H₂).card =
        4 * (crossEdges G H₁ H₂).card := by
    have hpt : ∀ u ∈ H₂,
        (G.neighborFinset u ∩ H₁).card * (G.neighborFinset u ∩ H₂).card =
          (G.neighborFinset u ∩ H₁).card * 4 := fun u hu => by rw [hH₂.deg u hu]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, ← card_crossEdges_eq_sum_snd, mul_comm]
  have hsum_W :
      ∑ u ∈ outerSet H₁ H₂, (G.neighborFinset u ∩ H₁).card * (G.neighborFinset u ∩ H₂).card =
        (outerDegClass G H₁ H₂ 1 1).card := by
    have hpt : ∀ u ∈ outerSet H₁ H₂,
        (G.neighborFinset u ∩ H₁).card * (G.neighborFinset u ∩ H₂).card =
          if (G.neighborFinset u ∩ H₁).card = 1 ∧ (G.neighborFinset u ∩ H₂).card = 1
          then 1 else 0 := by
      intro u hu
      simp only [outerSet, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and,
        not_or] at hu
      have hd1 : (G.neighborFinset u ∩ H₁).card ≤ 1 := tight_subgraph_le_one hG hH₁ hu.1
      have hd2 : (G.neighborFinset u ∩ H₂).card ≤ 1 := tight_subgraph_le_one hG hH₂ hu.2
      split_ifs with h
      · rw [h.1, h.2]
      · have h0 : (G.neighborFinset u ∩ H₁).card = 0 ∨ (G.neighborFinset u ∩ H₂).card = 0 := by
          omega
        rcases h0 with h0 | h0 <;> simp [h0]
    rw [Finset.sum_congr rfl hpt, Finset.sum_boole, Nat.cast_id]
    rfl
  have hlock : (outerDegClass G H₁ H₂ 1 1).card + 9 * (crossEdges G H₁ H₂).card = 162 := by
    rw [hswap, huniv_split, hsum_H1, hsum_H2, hsum_W] at hway1
    omega
  refine ⟨hway1, hlock, by omega, ?_⟩
  zify at hlock
  linarith

end GeneralConwayFamily

/-! ### Section 2: Conway-99 Exact Matching Lock (`m = 9`, `n₁₁ = 81`, `n₁₀ = n₀₁ = n₀₀ = 0`) -/

section Conway99MatchingLock

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Conway-99 Exact Matching Lock (`IsConway99 G`):**
For any two vertex-disjoint induced `L₂(3)` subgraphs `H₁, H₂` of any Conway-99 graph,
`|W| = 81` combined with `n₁₁ + 9 m = 162` and `m ≤ 9` forces **`m = 9`** (`E(H₁, H₂)` is a
perfect matching) and **`n₁₁ = 81, n₁₀ = n₀₁ = n₀₀ = 0`**. -/
theorem two_disjoint_l23_matching_lock (hG : IsConway99 G)
    {H₁ H₂ : Finset V} (hH₁ : IsInducedL23 G H₁) (hH₂ : IsInducedL23 G H₂)
    (hDisj : Disjoint H₁ H₂) :
    (outerSet H₁ H₂).card = 81 ∧
    (crossEdges G H₁ H₂).card = 9 ∧
    (outerDegClass G H₁ H₂ 1 1).card = 81 ∧
    (outerDegClass G H₁ H₂ 1 0).card = 0 ∧
    (outerDegClass G H₁ H₂ 0 1).card = 0 ∧
    (outerDegClass G H₁ H₂ 0 0).card = 0 := by
  have hW_card : (outerSet H₁ H₂).card = 81 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (H₁ ∪ H₂))
    rw [Finset.card_univ, hG.card_eq, Finset.card_union_of_disjoint hDisj,
      hH₁.card_eq, hH₂.card_eq] at h
    change (outerSet H₁ H₂).card + (9 + 9) = 99 at h
    omega
  have hm_le : (crossEdges G H₁ H₂).card ≤ 9 :=
    (two_disjoint_l23_matching hG.srg hH₁ hH₂ hDisj).2.2.2.2.2
  have hpart := (two_disjoint_l23_outer_degClass_partition hG.srg hH₁ hH₂ hDisj).2.1
  have hdc := (two_disjoint_l23_path_double_count hG.srg hH₁ hH₂ hDisj).2.1
  omega

private lemma existsUnique_match_H2 (hG : IsConway99 G)
    {H₁ H₂ : Finset V} (hH₁ : IsInducedL23 G H₁) (hH₂ : IsInducedL23 G H₂)
    (hDisj : Disjoint H₁ H₂) (v : ↥(H₁ : Set V)) :
    ∃! w : ↥(H₂ : Set V), G.Adj v.1 w.1 := by
  have hlock := two_disjoint_l23_matching_lock hG hH₁ hH₂ hDisj
  have hmatch := two_disjoint_l23_matching hG.srg hH₁ hH₂ hDisj
  have hdegH1 : ∀ x ∈ H₁, (G.neighborFinset x ∩ H₂).card = 1 := by
    have hsum : ∑ x ∈ H₁, (G.neighborFinset x ∩ H₂).card = ∑ _x ∈ H₁, 1 := by
      rw [← card_crossEdges_eq_sum_fst, hlock.2.1, Finset.sum_const, smul_eq_mul, mul_one,
        hH₁.card_eq]
    exact (Finset.sum_eq_sum_iff_of_le (fun x hx => hmatch.2.2.1 x hx)).mp hsum
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hdegH1 v.1 v.2)
  have hw_mem : w ∈ G.neighborFinset v.1 ∩ H₂ := by rw [hw]; simp
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw_mem
  refine ⟨⟨w, hw_mem.2⟩, hw_mem.1, ?_⟩
  intro w' hw'
  apply Subtype.ext
  have hw'_mem : w'.1 ∈ G.neighborFinset v.1 ∩ H₂ :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hw', w'.2⟩
  rw [hw] at hw'_mem
  exact Finset.mem_singleton.mp hw'_mem

private lemma existsUnique_match_H1 (hG : IsConway99 G)
    {H₁ H₂ : Finset V} (hH₁ : IsInducedL23 G H₁) (hH₂ : IsInducedL23 G H₂)
    (hDisj : Disjoint H₁ H₂) (w : ↥(H₂ : Set V)) :
    ∃! v : ↥(H₁ : Set V), G.Adj v.1 w.1 := by
  have hlock := two_disjoint_l23_matching_lock hG hH₁ hH₂ hDisj
  have hmatch := two_disjoint_l23_matching hG.srg hH₁ hH₂ hDisj
  have hdegH2 : ∀ y ∈ H₂, (G.neighborFinset y ∩ H₁).card = 1 := by
    have hsum : ∑ y ∈ H₂, (G.neighborFinset y ∩ H₁).card = ∑ _y ∈ H₂, 1 := by
      rw [← card_crossEdges_eq_sum_snd, hlock.2.1, Finset.sum_const, smul_eq_mul, mul_one,
        hH₂.card_eq]
    exact (Finset.sum_eq_sum_iff_of_le (fun y hy => hmatch.2.2.2.1 y hy)).mp hsum
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hdegH2 w.1 w.2)
  have hv_mem : v ∈ G.neighborFinset w.1 ∩ H₁ := by rw [hv]; simp
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv_mem
  refine ⟨⟨v, hv_mem.2⟩, G.adj_symm hv_mem.1, ?_⟩
  intro v' hv'
  apply Subtype.ext
  have hv'_mem : v'.1 ∈ G.neighborFinset w.1 ∩ H₁ :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hv'), v'.2⟩
  rw [hv] at hv'_mem
  exact Finset.mem_singleton.mp hv'_mem

/-- The forced perfect-matching bijection `P : H₁ ≃ H₂` between two vertex-disjoint induced
`L₂(3)` subgraphs of a Conway-99 graph, sending each `v ∈ H₁` to its unique neighbor in `H₂`. -/
noncomputable def twoDisjointMatchEquiv (hG : IsConway99 G)
    {H₁ H₂ : Finset V} (hH₁ : IsInducedL23 G H₁) (hH₂ : IsInducedL23 G H₂)
    (hDisj : Disjoint H₁ H₂) :
    ↥(H₁ : Set V) ≃ ↥(H₂ : Set V) where
  toFun v := (existsUnique_match_H2 hG hH₁ hH₂ hDisj v).choose
  invFun w := (existsUnique_match_H1 hG hH₁ hH₂ hDisj w).choose
  left_inv v :=
    ((existsUnique_match_H1 hG hH₁ hH₂ hDisj
      (existsUnique_match_H2 hG hH₁ hH₂ hDisj v).choose).choose_spec.2 v
      (existsUnique_match_H2 hG hH₁ hH₂ hDisj v).choose_spec.1).symm
  right_inv w :=
    ((existsUnique_match_H2 hG hH₁ hH₂ hDisj
      (existsUnique_match_H1 hG hH₁ hH₂ hDisj w).choose).choose_spec.2 w
      (existsUnique_match_H1 hG hH₁ hH₂ hDisj w).choose_spec.1).symm

lemma twoDisjointMatchEquiv_adj (hG : IsConway99 G)
    {H₁ H₂ : Finset V} (hH₁ : IsInducedL23 G H₁) (hH₂ : IsInducedL23 G H₂)
    (hDisj : Disjoint H₁ H₂) (v : ↥(H₁ : Set V)) :
    G.Adj v.1 (twoDisjointMatchEquiv hG hH₁ hH₂ hDisj v).1 :=
  (existsUnique_match_H2 hG hH₁ hH₂ hDisj v).choose_spec.1

/-- **Perfect Matching & Exact Outer-Degree Characterization (`IsConway99 G`):**
Every `v ∈ H₁` has exact degree `1` in `H₂`, every `w ∈ H₂` has exact degree `1` in `H₁`,
every outer vertex `u ∈ W` has exact degree `1` in `H₁` and `1` in `H₂`, and `G.Adj v w` on
`H₁ × H₂` is characterized by `w = twoDisjointMatchEquiv ... v`. -/
theorem two_disjoint_l23_perfect_matching (hG : IsConway99 G)
    {H₁ H₂ : Finset V} (hH₁ : IsInducedL23 G H₁) (hH₂ : IsInducedL23 G H₂)
    (hDisj : Disjoint H₁ H₂) :
    (∀ v ∈ H₁, (G.neighborFinset v ∩ H₂).card = 1) ∧
    (∀ w ∈ H₂, (G.neighborFinset w ∩ H₁).card = 1) ∧
    (∀ u ∈ outerSet H₁ H₂,
      (G.neighborFinset u ∩ H₁).card = 1 ∧ (G.neighborFinset u ∩ H₂).card = 1) ∧
    (∀ v : ↥(H₁ : Set V), ∀ w : ↥(H₂ : Set V),
      G.Adj v.1 w.1 ↔ w = twoDisjointMatchEquiv hG hH₁ hH₂ hDisj v) := by
  have hlock := two_disjoint_l23_matching_lock hG hH₁ hH₂ hDisj
  have hmatch := two_disjoint_l23_matching hG.srg hH₁ hH₂ hDisj
  have hdegH1 : ∀ v ∈ H₁, (G.neighborFinset v ∩ H₂).card = 1 := by
    have hsum : ∑ v ∈ H₁, (G.neighborFinset v ∩ H₂).card = ∑ _v ∈ H₁, 1 := by
      rw [← card_crossEdges_eq_sum_fst, hlock.2.1, Finset.sum_const, smul_eq_mul, mul_one,
        hH₁.card_eq]
    exact (Finset.sum_eq_sum_iff_of_le (fun v hv => hmatch.2.2.1 v hv)).mp hsum
  have hdegH2 : ∀ w ∈ H₂, (G.neighborFinset w ∩ H₁).card = 1 := by
    have hsum : ∑ w ∈ H₂, (G.neighborFinset w ∩ H₁).card = ∑ _w ∈ H₂, 1 := by
      rw [← card_crossEdges_eq_sum_snd, hlock.2.1, Finset.sum_const, smul_eq_mul, mul_one,
        hH₂.card_eq]
    exact (Finset.sum_eq_sum_iff_of_le (fun w hw => hmatch.2.2.2.1 w hw)).mp hsum
  have hW_eq : outerDegClass G H₁ H₂ 1 1 = outerSet H₁ H₂ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (by rw [hlock.1, hlock.2.2.1])
  refine ⟨hdegH1, hdegH2, ?_, ?_⟩
  · intro u hu
    rw [← hW_eq] at hu
    exact (Finset.mem_filter.mp hu).2
  · intro v w
    constructor
    · intro hadj
      apply Subtype.ext
      have hw1 : w.1 ∈ G.neighborFinset v.1 ∩ H₂ :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, w.2⟩
      have hw2 : (twoDisjointMatchEquiv hG hH₁ hH₂ hDisj v).1 ∈ G.neighborFinset v.1 ∩ H₂ :=
        Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
            (twoDisjointMatchEquiv_adj hG hH₁ hH₂ hDisj v),
           (twoDisjointMatchEquiv hG hH₁ hH₂ hDisj v).2⟩
      exact Finset.card_le_one.mp (hdegH1 v.1 v.2).le w.1 hw1 _ hw2
    · rintro rfl
      exact twoDisjointMatchEquiv_adj hG hH₁ hH₂ hDisj v

end Conway99MatchingLock

/-! ### Section 3: Exact `81 − 2 · ov` Joint Outer-Cell Decomposition and Outer-Graph Laws -/

section JointCellsAndOverlap

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Joint Outer-Cell Partition (`IsConway99 G`):**
The `81` outer vertices `outerSet H₁ H₂` partition into the pairwise disjoint joint cells
`jointCell G H₁ H₂ v w` over `(v, w) ∈ H₁ × H₂`. -/
theorem two_disjoint_l23_outer_partition_jointCells (hG : IsConway99 G)
    {H₁ H₂ : Finset V} (hH₁ : IsInducedL23 G H₁) (hH₂ : IsInducedL23 G H₂)
    (hDisj : Disjoint H₁ H₂) :
    (∀ p ∈ H₁ ×ˢ H₂, ∀ q ∈ H₁ ×ˢ H₂, p ≠ q →
      Disjoint (jointCell G H₁ H₂ p.1 p.2) (jointCell G H₁ H₂ q.1 q.2)) ∧
    (H₁ ×ˢ H₂).biUnion (fun p => jointCell G H₁ H₂ p.1 p.2) = outerSet H₁ H₂ ∧
    ∑ p ∈ H₁ ×ˢ H₂, (jointCell G H₁ H₂ p.1 p.2).card = 81 := by
  have hpm := two_disjoint_l23_perfect_matching hG hH₁ hH₂ hDisj
  have hlock := two_disjoint_l23_matching_lock hG hH₁ hH₂ hDisj
  have hdisj_cells : ∀ p ∈ H₁ ×ˢ H₂, ∀ q ∈ H₁ ×ˢ H₂, p ≠ q →
      Disjoint (jointCell G H₁ H₂ p.1 p.2) (jointCell G H₁ H₂ q.1 q.2) := by
    intro p hp q hq hpq
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    rw [Finset.disjoint_left]
    intro u hup huq
    simp only [jointCell, Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      Finset.mem_union, not_or] at hup huq
    have huW : u ∈ outerSet H₁ H₂ := by
      simp [outerSet, hup.2.1, hup.2.2]
    obtain ⟨hd1, hd2⟩ := hpm.2.2.1 u huW
    have hp1_eq : p.1 = q.1 := Finset.card_le_one.mp hd1.le p.1
      (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hup.1.1), hp1⟩)
      q.1
      (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm huq.1.1), hq1⟩)
    have hp2_eq : p.2 = q.2 := Finset.card_le_one.mp hd2.le p.2
      (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hup.1.2), hp2⟩)
      q.2
      (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm huq.1.2), hq2⟩)
    exact hpq (Prod.ext hp1_eq hp2_eq)
  have hunion : (H₁ ×ˢ H₂).biUnion (fun p => jointCell G H₁ H₂ p.1 p.2) = outerSet H₁ H₂ := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_product, jointCell, Finset.mem_sdiff,
      Finset.mem_inter, SimpleGraph.mem_neighborFinset, outerSet, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, _, hu⟩; exact hu
    · intro hu
      have huW : u ∈ outerSet H₁ H₂ := by simp [outerSet, hu]
      obtain ⟨hd1, hd2⟩ := hpm.2.2.1 u huW
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hd1
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd2
      have hv_mem : v ∈ G.neighborFinset u ∩ H₁ := by rw [hv]; simp
      have hw_mem : w ∈ G.neighborFinset u ∩ H₂ := by rw [hw]; simp
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv_mem hw_mem
      exact ⟨(v, w), ⟨hv_mem.2, hw_mem.2⟩, ⟨G.adj_symm hv_mem.1, G.adj_symm hw_mem.1⟩, hu⟩
  refine ⟨hdisj_cells, hunion, ?_⟩
  have hsum : ((H₁ ×ˢ H₂).biUnion (fun p => jointCell G H₁ H₂ p.1 p.2)).card =
      ∑ p ∈ H₁ ×ˢ H₂, (jointCell G H₁ H₂ p.1 p.2).card :=
    Finset.card_biUnion (fun p hp q hq hpq => hdisj_cells p hp q hq hpq)
  rw [← hsum, hunion, hlock.1]

/-- **Diagonal Joint Cell Size (`IsConway99 G`):**
For every matched pair `v ∈ H₁`, `w ∈ H₂` (`G.Adj v w`), `|jointCell G H₁ H₂ v w| = 1`. -/
theorem two_disjoint_l23_jointCell_card_diag (hG : IsConway99 G)
    {H₁ H₂ : Finset V} (hH₁ : IsInducedL23 G H₁) (hH₂ : IsInducedL23 G H₂)
    (hDisj : Disjoint H₁ H₂)
    {v w : V} (hv : v ∈ H₁) (hw : w ∈ H₂) (hvw : G.Adj v w) :
    (jointCell G H₁ H₂ v w).card = 1 := by
  have hpm := two_disjoint_l23_perfect_matching hG hH₁ hH₂ hDisj
  have hEq : jointCell G H₁ H₂ v w = G.neighborFinset v ∩ G.neighborFinset w := by
    ext x
    simp only [jointCell, Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      Finset.mem_union, not_or]
    constructor
    · exact And.left
    · rintro ⟨hvx, hwx⟩
      refine ⟨⟨hvx, hwx⟩, ?_, ?_⟩
      · intro hx1
        have hxv : x = v := Finset.card_le_one.mp (hpm.2.1 w hw).le x
          (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwx, hx1⟩) v
          (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hvw), hv⟩)
        exact G.loopless.irrefl v (hxv ▸ hvx)
      · intro hx2
        have hxw : x = w := Finset.card_le_one.mp (hpm.1 v hv).le x
          (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hvx, hx2⟩) w
          (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hvw, hw⟩)
        exact G.loopless.irrefl w (hxw ▸ hwx)
  rw [hEq, hG.srg.adj_common hvw]

/-- **Off-Diagonal Joint Cell Size (`IsConway99 G`):**
For every non-matched pair `v ∈ H₁`, `w ∈ H₂` (`¬ G.Adj v w`), with `pv = P(v) ∈ H₂` and
`pInvW = P⁻¹(w) ∈ H₁`,
`|jointCell G H₁ H₂ v w| + 1[v ~ P⁻¹(w)] + 1[P(v) ~ w] = 2`. -/
theorem two_disjoint_l23_jointCell_card_offdiag (hG : IsConway99 G)
    {H₁ H₂ : Finset V} (hH₁ : IsInducedL23 G H₁) (hH₂ : IsInducedL23 G H₂)
    (hDisj : Disjoint H₁ H₂)
    {v w : V} (hv : v ∈ H₁) (hw : w ∈ H₂) (hvw : ¬ G.Adj v w) :
    (jointCell G H₁ H₂ v w).card +
      (if G.Adj v ((twoDisjointMatchEquiv hG hH₁ hH₂ hDisj).symm ⟨w, hw⟩).1 then 1 else 0) +
      (if G.Adj (twoDisjointMatchEquiv hG hH₁ hH₂ hDisj ⟨v, hv⟩).1 w then 1 else 0) = 2 := by
  let P := twoDisjointMatchEquiv hG hH₁ hH₂ hDisj
  let pv := P ⟨v, hv⟩
  let pInvW := P.symm ⟨w, hw⟩
  have hpm := two_disjoint_l23_perfect_matching hG hH₁ hH₂ hDisj
  have hvpv : G.Adj v pv.1 := twoDisjointMatchEquiv_adj hG hH₁ hH₂ hDisj ⟨v, hv⟩
  have hpInvWw : G.Adj pInvW.1 w := by
    have h := twoDisjointMatchEquiv_adj hG hH₁ hH₂ hDisj pInvW
    change G.Adj pInvW.1 (P pInvW).1 at h
    simpa [pInvW] using h
  have hne : v ≠ w := fun h => Finset.disjoint_left.mp hDisj hv (h ▸ hw)
  have hcn2 : (G.neighborFinset v ∩ G.neighborFinset w).card = 2 :=
    hG.srg.nonadj_common hne hvw
  have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset v ∩ G.neighborFinset w) (H₁ ∪ H₂)
  rw [hcn2] at hsplit
  change (jointCell G H₁ H₂ v w).card +
      ((G.neighborFinset v ∩ G.neighborFinset w) ∩ (H₁ ∪ H₂)).card = 2 at hsplit
  have hinter_union :
      (G.neighborFinset v ∩ G.neighborFinset w) ∩ (H₁ ∪ H₂) =
        ((G.neighborFinset v ∩ G.neighborFinset w) ∩ H₁) ∪
        ((G.neighborFinset v ∩ G.neighborFinset w) ∩ H₂) := Finset.inter_union_distrib_left _ _ _
  have hdisj_in :
      Disjoint ((G.neighborFinset v ∩ G.neighborFinset w) ∩ H₁)
        ((G.neighborFinset v ∩ G.neighborFinset w) ∩ H₂) :=
    hDisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hc1 : ((G.neighborFinset v ∩ G.neighborFinset w) ∩ H₁).card =
      if G.Adj v pInvW.1 then 1 else 0 := by
    split_ifs with h1
    · have hEq : (G.neighborFinset v ∩ G.neighborFinset w) ∩ H₁ = {pInvW.1} := by
        ext x
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hwx⟩, hx1⟩
          exact Finset.card_le_one.mp (hpm.2.1 w hw).le x
            (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwx, hx1⟩) pInvW.1
            (Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hpInvWw), pInvW.2⟩)
        · rintro rfl
          exact ⟨⟨h1, G.adj_symm hpInvWw⟩, pInvW.2⟩
      rw [hEq, Finset.card_singleton]
    · have hEq : (G.neighborFinset v ∩ G.neighborFinset w) ∩ H₁ = ∅ := by
        ext x
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
          iff_false, not_and]
        rintro ⟨hvx, hwx⟩ hx1
        have hxp : x = pInvW.1 := Finset.card_le_one.mp (hpm.2.1 w hw).le x
          (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwx, hx1⟩) pInvW.1
          (Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hpInvWw), pInvW.2⟩)
        exact h1 (hxp ▸ hvx)
      rw [hEq, Finset.card_empty]
  have hc2 : ((G.neighborFinset v ∩ G.neighborFinset w) ∩ H₂).card =
      if G.Adj pv.1 w then 1 else 0 := by
    split_ifs with h2
    · have hEq : (G.neighborFinset v ∩ G.neighborFinset w) ∩ H₂ = {pv.1} := by
        ext x
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hvx, _⟩, hx2⟩
          exact Finset.card_le_one.mp (hpm.1 v hv).le x
            (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hvx, hx2⟩) pv.1
            (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hvpv, pv.2⟩)
        · rintro rfl
          exact ⟨⟨hvpv, G.adj_symm h2⟩, pv.2⟩
      rw [hEq, Finset.card_singleton]
    · have hEq : (G.neighborFinset v ∩ G.neighborFinset w) ∩ H₂ = ∅ := by
        ext x
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
          iff_false, not_and]
        rintro ⟨hvx, hwx⟩ hx2
        have hxp : x = pv.1 := Finset.card_le_one.mp (hpm.1 v hv).le x
          (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hvx, hx2⟩) pv.1
          (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hvpv, pv.2⟩)
        exact h2 (G.adj_symm (hxp ▸ hwx))
      rw [hEq, Finset.card_empty]
  rw [hinter_union, Finset.card_union_of_disjoint hdisj_in, hc1, hc2] at hsplit
  dsimp only [pInvW, pv, P] at hsplit
  omega

omit [Fintype V] in
private lemma card_dirMatchOverlapSet_eq_two_mul (H₁ H₂ : Finset V) :
    (dirMatchOverlapSet G H₁ H₂).card = 2 * matchOverlap G H₁ H₂ := by
  let S := dirMatchOverlapSet G H₁ H₂
  let f : V × V → Finset V := fun p => ({p.1, p.2} : Finset V)
  change S.card = 2 * (S.image f).card
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := S.image f) (fun p hp =>
    Finset.mem_image_of_mem f hp)]
  have hfib : ∀ e ∈ S.image f, (S.filter fun p => f p = e).card = 2 := by
    intro e he
    obtain ⟨⟨a, b⟩, habS, rfl⟩ := Finset.mem_image.mp he
    have hab_ne : a ≠ b := by
      have hadj : G.Adj a b := (Finset.mem_filter.mp habS).2.1
      exact fun h => G.loopless.irrefl a (h ▸ hadj)
    have hbaS : (b, a) ∈ S := by
      simp only [S, dirMatchOverlapSet, Finset.mem_filter, Finset.mem_product] at habS ⊢
      obtain ⟨⟨ha, hb⟩, hadj, w₁, hw₁, w₂, hw₂, h1, h2, h12⟩ := habS
      exact ⟨⟨hb, ha⟩, G.adj_symm hadj, w₂, hw₂, w₁, hw₁, h2, h1, G.adj_symm h12⟩
    have hEq : S.filter (fun p => f p = f (a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, f]
      constructor
      · rintro ⟨_, hpair⟩
        have hxa : x ∈ ({a, b} : Finset V) := hpair ▸ (by simp)
        have hyb : y ∈ ({a, b} : Finset V) := hpair ▸ (by simp)
        have hax : a ∈ ({x, y} : Finset V) := hpair.symm ▸ (by simp)
        have hby : b ∈ ({x, y} : Finset V) := hpair.symm ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hyb hax hby
        rcases hxa with rfl | rfl <;> rcases hyb with rfl | rfl
        · exfalso; rcases hby with h | h <;> exact hab_ne h.symm
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exfalso; rcases hax with h | h <;> exact hab_ne h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨habS, rfl⟩
        · exact ⟨hbaS, Finset.pair_comm _ _⟩
    rw [hEq, Finset.card_pair]
    intro h
    exact hab_ne (Prod.mk.inj h).1
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Exact `81 − 2 · ov` Joint Cell-Size Histogram (`IsConway99 G`):**
Let `ov := matchOverlap G H₁ H₂`. Then `ov ≤ 18`, `(dirMatchOverlapSet G H₁ H₂).card = 2 * ov`,
and over all `81` pairs `(v, w) ∈ H₁ × H₂`:
- `9` diagonal cells (`G.Adj v w`), all of size `1`;
- `2 * ov` off-diagonal empty cells (`size = 0`);
- `72 - 4 * ov` off-diagonal size-`1` cells;
- `2 * ov` off-diagonal size-`2` cells;
- `81 - 2 * ov` total non-empty cells (`81 - 4 * ov` of size `1`, `2 * ov` of size `2`, `2 * ov` of size `0`). -/
theorem two_disjoint_l23_cell_histogram (hG : IsConway99 G)
    {H₁ H₂ : Finset V} (hH₁ : IsInducedL23 G H₁) (hH₂ : IsInducedL23 G H₂)
    (hDisj : Disjoint H₁ H₂) :
    let ov := matchOverlap G H₁ H₂
    let pairs := H₁ ×ˢ H₂
    ov ≤ 18 ∧
    (dirMatchOverlapSet G H₁ H₂).card = 2 * ov ∧
    (pairs.filter fun p => G.Adj p.1 p.2).card = 9 ∧
    (pairs.filter fun p => ¬ G.Adj p.1 p.2 ∧ (jointCell G H₁ H₂ p.1 p.2).card = 0).card = 2 * ov ∧
    (pairs.filter fun p => ¬ G.Adj p.1 p.2 ∧ (jointCell G H₁ H₂ p.1 p.2).card = 1).card + 4 * ov = 72 ∧
    (pairs.filter fun p => ¬ G.Adj p.1 p.2 ∧ (jointCell G H₁ H₂ p.1 p.2).card = 2).card = 2 * ov ∧
    (pairs.filter fun p => (jointCell G H₁ H₂ p.1 p.2).card = 0).card = 2 * ov ∧
    (pairs.filter fun p => (jointCell G H₁ H₂ p.1 p.2).card = 1).card + 4 * ov = 81 ∧
    (pairs.filter fun p => (jointCell G H₁ H₂ p.1 p.2).card = 2).card = 2 * ov ∧
    (pairs.filter fun p => 0 < (jointCell G H₁ H₂ p.1 p.2).card).card + 2 * ov = 81 := by
  let P := twoDisjointMatchEquiv hG hH₁ hH₂ hDisj
  let f : V → V := fun v => if hv : v ∈ H₁ then (P ⟨v, hv⟩).1 else v
  have hf_eq : ∀ {v} (hv : v ∈ H₁), f v = (P ⟨v, hv⟩).1 := fun {v} hv => by simp [f, hv]
  have hf_mem : ∀ {v}, v ∈ H₁ → f v ∈ H₂ := fun {v} hv => by rw [hf_eq hv]; exact (P ⟨v, hv⟩).2
  have hf_adj : ∀ {v}, v ∈ H₁ → G.Adj v (f v) := fun {v} hv => by
    rw [hf_eq hv]; exact twoDisjointMatchEquiv_adj hG hH₁ hH₂ hDisj ⟨v, hv⟩
  have hpm := two_disjoint_l23_perfect_matching hG hH₁ hH₂ hDisj
  have hf_iff : ∀ {v}, v ∈ H₁ → ∀ {w}, w ∈ H₂ → (G.Adj v w ↔ w = f v) := by
    intro v hv w hw
    have h := hpm.2.2.2 ⟨v, hv⟩ ⟨w, hw⟩
    rw [hf_eq hv]
    exact ⟨fun hadj => congrArg Subtype.val (h.mp hadj), fun heq => h.mpr (Subtype.ext heq)⟩
  have hf_inj : Set.InjOn f (H₁ : Set V) := by
    intro a ha b hb hab
    have ha' : a ∈ H₁ := Finset.mem_coe.mp ha
    have hb' : b ∈ H₁ := Finset.mem_coe.mp hb
    rw [hf_eq ha', hf_eq hb'] at hab
    exact congrArg Subtype.val (P.injective (Subtype.ext hab))
  have hinv_f : ∀ {u} (hu : u ∈ H₁), (P.symm ⟨f u, hf_mem hu⟩).1 = u := by
    intro u hu
    have h1 : (⟨f u, hf_mem hu⟩ : ↥(H₂ : Set V)) = P ⟨u, hu⟩ := Subtype.ext (hf_eq hu)
    rw [h1, P.symm_apply_apply]
  have hdir2ov : (dirMatchOverlapSet G H₁ H₂).card = 2 * matchOverlap G H₁ H₂ :=
    card_dirMatchOverlapSet_eq_two_mul H₁ H₂
  -- Bijection `φ(v, u) = (v, f u)` between `H₁ × H₁` and `H₁ × H₂`
  let φ : V × V → V × V := fun p => (p.1, f p.2)
  have hφ_inj : Set.InjOn φ ((H₁ ×ˢ H₁ : Finset (V × V)) : Set (V × V)) := by
    intro p hp q hq hEq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp hq
    exact Prod.ext (Prod.mk.inj hEq).1 (hf_inj hp.2 hq.2 (Prod.mk.inj hEq).2)
  -- Express `dirMatchOverlapSet` directly using `f`
  have hS11_eq : dirMatchOverlapSet G H₁ H₂ =
      H₁.offDiag.filter (fun p => G.Adj p.1 p.2 ∧ G.Adj (f p.1) (f p.2)) := by
    ext ⟨a, b⟩
    simp only [dirMatchOverlapSet, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab, w₁, hw₁, w₂, hw₂, h1, h2, h12⟩
      have hne : a ≠ b := fun h => G.loopless.irrefl a (h ▸ hab)
      have hw1f : w₁ = f a := (hf_iff ha hw₁).mp h1
      have hw2f : w₂ = f b := (hf_iff hb hw₂).mp h2
      exact ⟨⟨ha, hb, hne⟩, hab, hw1f ▸ hw2f ▸ h12⟩
    · rintro ⟨⟨ha, hb, _⟩, hab, hfab⟩
      exact ⟨⟨ha, hb⟩, hab, f a, hf_mem ha, f b, hf_mem hb, hf_adj ha, hf_adj hb, hfab⟩
  -- Define the 4 subsets of `H₁.offDiag`
  let S11 := H₁.offDiag.filter fun p => G.Adj p.1 p.2 ∧ G.Adj (f p.1) (f p.2)
  let S10 := H₁.offDiag.filter fun p => G.Adj p.1 p.2 ∧ ¬ G.Adj (f p.1) (f p.2)
  let S01 := H₁.offDiag.filter fun p => ¬ G.Adj p.1 p.2 ∧ G.Adj (f p.1) (f p.2)
  let S00 := H₁.offDiag.filter fun p => ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj (f p.1) (f p.2)
  have hS11_card : S11.card = 2 * matchOverlap G H₁ H₂ := by
    dsimp only [S11]; rw [← hS11_eq, hdir2ov]
  have hsum_deg_H1 : ((H₁ ×ˢ H₁).filter fun p => G.Adj p.1 p.2).card = 36 := by
    change (crossEdges G H₁ H₁).card = 36
    rw [card_crossEdges_eq_sum_fst H₁ H₁]
    have hpt : ∀ v ∈ H₁, (G.neighborFinset v ∩ H₁).card = 4 := fun v hv => hH₁.deg v hv
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hH₁.card_eq]
  have hsum_deg_H2 : ((H₂ ×ˢ H₂).filter fun q => G.Adj q.1 q.2).card = 36 := by
    change (crossEdges G H₂ H₂).card = 36
    rw [card_crossEdges_eq_sum_fst H₂ H₂]
    have hpt : ∀ w ∈ H₂, (G.neighborFinset w ∩ H₂).card = 4 := fun w hw => hH₂.deg w hw
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hH₂.card_eq]
  have hS11_S10 : S11.card + S10.card = 36 := by
    have hd : Disjoint S11 S10 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    have hU : S11 ∪ S10 = (H₁ ×ˢ H₁).filter (fun p => G.Adj p.1 p.2) := by
      ext ⟨a, b⟩
      simp only [S11, S10, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag,
        Finset.mem_product]
      constructor
      · rintro (⟨⟨ha, hb, _⟩, hab, _⟩ | ⟨⟨ha, hb, _⟩, hab, _⟩) <;> exact ⟨⟨ha, hb⟩, hab⟩
      · rintro ⟨⟨ha, hb⟩, hab⟩
        have hne : a ≠ b := fun h => G.loopless.irrefl a (h ▸ hab)
        by_cases hf : G.Adj (f a) (f b)
        · exact Or.inl ⟨⟨ha, hb, hne⟩, hab, hf⟩
        · exact Or.inr ⟨⟨ha, hb, hne⟩, hab, hf⟩
    rw [← Finset.card_union_of_disjoint hd, hU, hsum_deg_H1]
  have hS11_S01 : S11.card + S01.card = 36 := by
    have hd : Disjoint S11 S01 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hU : S11 ∪ S01 = (H₁ ×ˢ H₁).filter (fun p => G.Adj (f p.1) (f p.2)) := by
      ext ⟨a, b⟩
      simp only [S11, S01, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag,
        Finset.mem_product]
      constructor
      · rintro (⟨⟨ha, hb, _⟩, _, hfab⟩ | ⟨⟨ha, hb, _⟩, _, hfab⟩) <;> exact ⟨⟨ha, hb⟩, hfab⟩
      · rintro ⟨⟨ha, hb⟩, hfab⟩
        have hne : a ≠ b := fun h => G.loopless.irrefl (f a) (h ▸ hfab)
        by_cases hab : G.Adj a b
        · exact Or.inl ⟨⟨ha, hb, hne⟩, hab, hfab⟩
        · exact Or.inr ⟨⟨ha, hb, hne⟩, hab, hfab⟩
    have himg : ((H₁ ×ˢ H₁).filter (fun p => G.Adj (f p.1) (f p.2))).image (fun p => (f p.1, f p.2)) =
        (H₂ ×ˢ H₂).filter (fun q => G.Adj q.1 q.2) := by
      ext ⟨w₁, w₂⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hfab⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨⟨hf_mem ha, hf_mem hb⟩, hfab⟩
      · rintro ⟨⟨hw1, hw2⟩, h12⟩
        let a := (P.symm ⟨w₁, hw1⟩).1
        let b := (P.symm ⟨w₂, hw2⟩).1
        have ha : a ∈ H₁ := (P.symm ⟨w₁, hw1⟩).2
        have hb : b ∈ H₁ := (P.symm ⟨w₂, hw2⟩).2
        have hfa : f a = w₁ := by
          rw [hf_eq ha]
          have : (⟨a, ha⟩ : ↥(H₁ : Set V)) = P.symm ⟨w₁, hw1⟩ := rfl
          rw [this, P.apply_symm_apply]
        have hfb : f b = w₂ := by
          rw [hf_eq hb]
          have : (⟨b, hb⟩ : ↥(H₁ : Set V)) = P.symm ⟨w₂, hw2⟩ := rfl
          rw [this, P.apply_symm_apply]
        exact ⟨(a, b), ⟨⟨ha, hb⟩, hfa.symm ▸ hfb.symm ▸ h12⟩, Prod.ext hfa hfb⟩
    have hff_inj : Set.InjOn (fun p : V × V => (f p.1, f p.2))
        (((H₁ ×ˢ H₁).filter (fun p => G.Adj (f p.1) (f p.2)) : Finset (V × V)) : Set (V × V)) := by
      intro p hp q hq hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
      exact Prod.ext (hf_inj hp.1.1 hq.1.1 (Prod.mk.inj hEq).1)
        (hf_inj hp.1.2 hq.1.2 (Prod.mk.inj hEq).2)
    rw [← Finset.card_union_of_disjoint hd, hU, ← Finset.card_image_of_injOn hff_inj, himg,
      hsum_deg_H2]
  have hS_total : S11.card + S10.card + S01.card + S00.card = 72 := by
    have hd1 : Disjoint S11 S10 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    have hd2 : Disjoint (S11 ∪ S10) S01 := by
      rw [Finset.disjoint_union_left]
      exact ⟨by rw [Finset.disjoint_left]; intro p h1 h2; exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1,
             by rw [Finset.disjoint_left]; intro p h1 h2; exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1⟩
    have hd3 : Disjoint ((S11 ∪ S10) ∪ S01) S00 := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨by rw [Finset.disjoint_left]; intro p h1 h2; exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1,
              by rw [Finset.disjoint_left]; intro p h1 h2; exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1⟩,
             by rw [Finset.disjoint_left]; intro p h1 h2; exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2⟩
    have hU : ((S11 ∪ S10) ∪ S01) ∪ S00 = H₁.offDiag := by
      ext p
      simp only [S11, S10, S01, S00, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
      ← Finset.card_union_of_disjoint hd3, hU, Finset.offDiag_card, hH₁.card_eq]
  -- Map `S11`, `S10 ∪ S01`, `S00` onto the off-diagonal size-0, size-1, size-2 cells of `H₁ × H₂`
  have hcell_val : ∀ p ∈ H₁.offDiag,
      (jointCell G H₁ H₂ p.1 (f p.2)).card +
        (if G.Adj p.1 p.2 then 1 else 0) +
        (if G.Adj (f p.1) (f p.2) then 1 else 0) = 2 := by
    intro ⟨a, b⟩ hp
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hp
    have hna : ¬ G.Adj a (f b) := by
      rw [hf_iff ha (hf_mem hb)]
      intro hEq
      exact hab (hf_inj hb ha hEq).symm
    have h := two_disjoint_l23_jointCell_card_offdiag hG hH₁ hH₂ hDisj ha (hf_mem hb) hna
    have h1 : ((twoDisjointMatchEquiv hG hH₁ hH₂ hDisj).symm ⟨f b, hf_mem hb⟩).1 = b := hinv_f hb
    have h2 : (twoDisjointMatchEquiv hG hH₁ hH₂ hDisj ⟨a, ha⟩).1 = f a := (hf_eq ha).symm
    rw [h1, h2] at h
    exact h
  have hφ_offdiag : ∀ (A : Finset (V × V)) (c : ℕ),
      A ⊆ H₁.offDiag →
      (∀ p ∈ H₁.offDiag, p ∈ A ↔ (jointCell G H₁ H₂ p.1 (f p.2)).card = c) →
      ((H₁ ×ˢ H₂).filter fun q => ¬ G.Adj q.1 q.2 ∧ (jointCell G H₁ H₂ q.1 q.2).card = c).card =
        A.card := by
    intro A c hAsub hAiff
    have hsub_prod : A ⊆ H₁ ×ˢ H₁ := fun p hp =>
      let ⟨h1, h2, _⟩ := Finset.mem_offDiag.mp (hAsub hp)
      Finset.mem_product.mpr ⟨h1, h2⟩
    have himg : A.image φ =
        (H₁ ×ˢ H₂).filter (fun q => ¬ G.Adj q.1 q.2 ∧ (jointCell G H₁ H₂ q.1 q.2).card = c) := by
      ext ⟨v, w⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, φ]
      constructor
      · rintro ⟨⟨a, b⟩, hpA, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        have hpO := hAsub hpA
        obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hpO
        have hna : ¬ G.Adj a (f b) := by
          rw [hf_iff ha (hf_mem hb)]
          intro hEq'; exact hab (hf_inj hb ha hEq').symm
        exact ⟨⟨ha, hf_mem hb⟩, hna, (hAiff (a, b) hpO).mp hpA⟩
      · rintro ⟨⟨hv, hw⟩, hna, hcard⟩
        let u := (P.symm ⟨w, hw⟩).1
        have hu : u ∈ H₁ := (P.symm ⟨w, hw⟩).2
        have hfu : f u = w := by
          rw [hf_eq hu]
          have : (⟨u, hu⟩ : ↥(H₁ : Set V)) = P.symm ⟨w, hw⟩ := rfl
          rw [this, P.apply_symm_apply]
        have hne : v ≠ u := by
          rintro rfl
          exact hna (hfu ▸ hf_adj hv)
        have hvuO : (v, u) ∈ H₁.offDiag := Finset.mem_offDiag.mpr ⟨hv, hu, hne⟩
        refine ⟨(v, u), (hAiff (v, u) hvuO).mpr (by rw [hfu]; exact hcard), Prod.ext rfl hfu⟩
    rw [← himg, Finset.card_image_of_injOn (hφ_inj.mono (Finset.coe_subset.mpr hsub_prod))]
  have hoff0 :
      ((H₁ ×ˢ H₂).filter fun p => ¬ G.Adj p.1 p.2 ∧ (jointCell G H₁ H₂ p.1 p.2).card = 0).card =
        S11.card := by
    refine hφ_offdiag S11 0 (Finset.filter_subset _ _) fun p hp => ?_
    have hc := hcell_val p hp
    simp only [S11, Finset.mem_filter, hp, true_and]
    by_cases h1 : G.Adj p.1 p.2 <;> by_cases h2 : G.Adj (f p.1) (f p.2) <;>
      simp only [h1, h2, ↓reduceIte] at hc <;>
      simp only [h1, h2, and_true, and_false, true_iff, false_iff] <;> omega
  have hoff1 :
      ((H₁ ×ˢ H₂).filter fun p => ¬ G.Adj p.1 p.2 ∧ (jointCell G H₁ H₂ p.1 p.2).card = 1).card =
        (S10 ∪ S01).card := by
    refine hφ_offdiag (S10 ∪ S01) 1 (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) fun p hp => ?_
    have hc := hcell_val p hp
    simp only [S10, S01, Finset.mem_union, Finset.mem_filter, hp, true_and]
    by_cases h1 : G.Adj p.1 p.2 <;> by_cases h2 : G.Adj (f p.1) (f p.2) <;>
      simp only [h1, h2, ↓reduceIte] at hc <;>
      simp only [h1, h2, not_true_eq_false, not_false_eq_true, and_true, and_false,
        or_true, or_false, true_iff, false_iff] <;> omega
  have hoff2 :
      ((H₁ ×ˢ H₂).filter fun p => ¬ G.Adj p.1 p.2 ∧ (jointCell G H₁ H₂ p.1 p.2).card = 2).card =
        S00.card := by
    refine hφ_offdiag S00 2 (Finset.filter_subset _ _) fun p hp => ?_
    have hc := hcell_val p hp
    simp only [S00, Finset.mem_filter, hp, true_and]
    by_cases h1 : G.Adj p.1 p.2 <;> by_cases h2 : G.Adj (f p.1) (f p.2) <;>
      simp only [h1, h2, ↓reduceIte] at hc <;>
      simp only [h1, h2, not_true_eq_false, not_false_eq_true, and_true, and_false,
        true_iff, false_iff] <;> omega
  have hd10_01 : Disjoint S10 S01 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  rw [Finset.card_union_of_disjoint hd10_01] at hoff1
  have hdiag_card : ((H₁ ×ˢ H₂).filter fun p => G.Adj p.1 p.2).card = 9 :=
    (two_disjoint_l23_matching_lock hG hH₁ hH₂ hDisj).2.1
  -- Connect total size-0, size-1, size-2, and >0 filters with diagonal + off-diagonal filters
  have htot0 :
      ((H₁ ×ˢ H₂).filter fun p => (jointCell G H₁ H₂ p.1 p.2).card = 0) =
        ((H₁ ×ˢ H₂).filter fun p => ¬ G.Adj p.1 p.2 ∧ (jointCell G H₁ H₂ p.1 p.2).card = 0) := by
    ext ⟨v, w⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hv, hw⟩, hc0⟩
      refine ⟨⟨hv, hw⟩, ?_, hc0⟩
      intro hadj
      have := two_disjoint_l23_jointCell_card_diag hG hH₁ hH₂ hDisj hv hw hadj
      omega
    · rintro ⟨hvw, _, hc0⟩; exact ⟨hvw, hc0⟩
  have htot2 :
      ((H₁ ×ˢ H₂).filter fun p => (jointCell G H₁ H₂ p.1 p.2).card = 2) =
        ((H₁ ×ˢ H₂).filter fun p => ¬ G.Adj p.1 p.2 ∧ (jointCell G H₁ H₂ p.1 p.2).card = 2) := by
    ext ⟨v, w⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hv, hw⟩, hc2⟩
      refine ⟨⟨hv, hw⟩, ?_, hc2⟩
      intro hadj
      have := two_disjoint_l23_jointCell_card_diag hG hH₁ hH₂ hDisj hv hw hadj
      omega
    · rintro ⟨hvw, _, hc2⟩; exact ⟨hvw, hc2⟩
  have htot1 :
      ((H₁ ×ˢ H₂).filter fun p => (jointCell G H₁ H₂ p.1 p.2).card = 1) =
        ((H₁ ×ˢ H₂).filter fun p => G.Adj p.1 p.2) ∪
        ((H₁ ×ˢ H₂).filter fun p => ¬ G.Adj p.1 p.2 ∧ (jointCell G H₁ H₂ p.1 p.2).card = 1) := by
    ext ⟨v, w⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hv, hw⟩, hc1⟩
      by_cases hadj : G.Adj v w
      · exact Or.inl ⟨⟨hv, hw⟩, hadj⟩
      · exact Or.inr ⟨⟨hv, hw⟩, hadj, hc1⟩
    · rintro (⟨⟨hv, hw⟩, hadj⟩ | ⟨hvw, _, hc1⟩)
      · exact ⟨⟨hv, hw⟩, two_disjoint_l23_jointCell_card_diag hG hH₁ hH₂ hDisj hv hw hadj⟩
      · exact ⟨hvw, hc1⟩
  have htot1_disj :
      Disjoint ((H₁ ×ˢ H₂).filter fun p => G.Adj p.1 p.2)
        ((H₁ ×ˢ H₂).filter fun p => ¬ G.Adj p.1 p.2 ∧ (jointCell G H₁ H₂ p.1 p.2).card = 1) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
  have hpos_add_zero :
      ((H₁ ×ˢ H₂).filter fun p => 0 < (jointCell G H₁ H₂ p.1 p.2).card).card +
        ((H₁ ×ˢ H₂).filter fun p => (jointCell G H₁ H₂ p.1 p.2).card = 0).card = 81 := by
    have h := card_filter_add_not (H₁ ×ˢ H₂) (fun p => 0 < (jointCell G H₁ H₂ p.1 p.2).card)
    have hneg : ((H₁ ×ˢ H₂).filter fun p => ¬ 0 < (jointCell G H₁ H₂ p.1 p.2).card) =
        ((H₁ ×ˢ H₂).filter fun p => (jointCell G H₁ H₂ p.1 p.2).card = 0) := by
      ext p; simp only [Finset.mem_filter, Nat.not_lt, Nat.le_zero]
    rw [hneg, Finset.card_product, hH₁.card_eq, hH₂.card_eq] at h
    exact h
  have htot1_card :
      ((H₁ ×ˢ H₂).filter fun p => (jointCell G H₁ H₂ p.1 p.2).card = 1).card =
        9 + (S10.card + S01.card) := by
    rw [htot1, Finset.card_union_of_disjoint htot1_disj, hdiag_card, hoff1]
  refine ⟨by omega, hdir2ov, hdiag_card, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · rw [htot0]; omega
  · omega
  · rw [htot2]; omega
  · rw [htot0] at hpos_add_zero; omega

/-- **Extremal Overlap Characterization (`ov = 0` AntiAut / `ov = 18` Aut, `IsConway99 G`):**
Let `P := twoDisjointMatchEquiv hG hH₁ hH₂ hDisj`:
1. `matchOverlap G H₁ H₂ = 0` iff `P` is an anti-automorphism (`∀ v₁ ≠ v₂, P v₁ ~ P v₂ ↔ v₁ ≁ v₂`),
   iff every one of the `81` joint cells `jointCell G H₁ H₂ v w` has exact size `1`.
2. `matchOverlap G H₁ H₂ = 18` iff `P` is a graph isomorphism (`∀ v₁ v₂, P v₁ ~ P v₂ ↔ v₁ ~ v₂`). -/
theorem two_disjoint_l23_overlap_extremes (hG : IsConway99 G)
    {H₁ H₂ : Finset V} (hH₁ : IsInducedL23 G H₁) (hH₂ : IsInducedL23 G H₂)
    (hDisj : Disjoint H₁ H₂) :
    let P := twoDisjointMatchEquiv hG hH₁ hH₂ hDisj
    (matchOverlap G H₁ H₂ = 0 ↔
      ∀ v₁ v₂ : ↥(H₁ : Set V), v₁ ≠ v₂ → (G.Adj (P v₁).1 (P v₂).1 ↔ ¬ G.Adj v₁.1 v₂.1)) ∧
    (matchOverlap G H₁ H₂ = 0 ↔
      ∀ v ∈ H₁, ∀ w ∈ H₂, (jointCell G H₁ H₂ v w).card = 1) ∧
    (matchOverlap G H₁ H₂ = 18 ↔
      ∀ v₁ v₂ : ↥(H₁ : Set V), (G.Adj (P v₁).1 (P v₂).1 ↔ G.Adj v₁.1 v₂.1)) := by
  let P := twoDisjointMatchEquiv hG hH₁ hH₂ hDisj
  let f : V → V := fun v => if hv : v ∈ H₁ then (P ⟨v, hv⟩).1 else v
  have hf_eq : ∀ {v} (hv : v ∈ H₁), f v = (P ⟨v, hv⟩).1 := fun {v} hv => by simp [f, hv]
  have hf_mem : ∀ {v}, v ∈ H₁ → f v ∈ H₂ := fun {v} hv => by rw [hf_eq hv]; exact (P ⟨v, hv⟩).2
  have hpm := two_disjoint_l23_perfect_matching hG hH₁ hH₂ hDisj
  have hf_iff : ∀ {v}, v ∈ H₁ → ∀ {w}, w ∈ H₂ → (G.Adj v w ↔ w = f v) := by
    intro v hv w hw
    have h := hpm.2.2.2 ⟨v, hv⟩ ⟨w, hw⟩
    rw [hf_eq hv]
    exact ⟨fun hadj => congrArg Subtype.val (h.mp hadj), fun heq => h.mpr (Subtype.ext heq)⟩
  have hf_inj : Set.InjOn f (H₁ : Set V) := by
    intro a ha b hb hab
    have ha' : a ∈ H₁ := Finset.mem_coe.mp ha
    have hb' : b ∈ H₁ := Finset.mem_coe.mp hb
    rw [hf_eq ha', hf_eq hb'] at hab
    exact congrArg Subtype.val (P.injective (Subtype.ext hab))
  have hhist := two_disjoint_l23_cell_histogram hG hH₁ hH₂ hDisj
  have hdir_iff : ∀ {v₁ v₂ : ↥(H₁ : Set V)},
      (v₁.1, v₂.1) ∈ dirMatchOverlapSet G H₁ H₂ ↔ G.Adj v₁.1 v₂.1 ∧ G.Adj (P v₁).1 (P v₂).1 := by
    intro v₁ v₂
    have hv₁ : v₁.1 ∈ H₁ := Finset.mem_coe.mp v₁.2
    have hv₂ : v₂.1 ∈ H₁ := Finset.mem_coe.mp v₂.2
    simp only [dirMatchOverlapSet, Finset.mem_filter, Finset.mem_product, hv₁, hv₂, true_and]
    constructor
    · rintro ⟨h12, w₁, hw₁, w₂, hw₂, h1, h2, hw12⟩
      have heq1 : w₁ = (P v₁).1 := by rw [← hf_eq hv₁]; exact (hf_iff hv₁ hw₁).mp h1
      have heq2 : w₂ = (P v₂).1 := by rw [← hf_eq hv₂]; exact (hf_iff hv₂ hw₂).mp h2
      exact ⟨h12, heq1 ▸ heq2 ▸ hw12⟩
    · rintro ⟨h12, hp12⟩
      exact ⟨h12, (P v₁).1, (P v₁).2, (P v₂).1, (P v₂).2,
        twoDisjointMatchEquiv_adj hG hH₁ hH₂ hDisj v₁,
        twoDisjointMatchEquiv_adj hG hH₁ hH₂ hDisj v₂, hp12⟩
  -- Edge sets `E₁` and `E₂_pull` on `H₁ × H₁`, both of cardinality `36`
  let E1 := (H₁ ×ˢ H₁).filter fun p => G.Adj p.1 p.2
  let E2 := (H₁ ×ˢ H₁).filter fun p => G.Adj (f p.1) (f p.2)
  have hE1_card : E1.card = 36 := by
    change (crossEdges G H₁ H₁).card = 36
    rw [card_crossEdges_eq_sum_fst H₁ H₁]
    have hpt : ∀ v ∈ H₁, (G.neighborFinset v ∩ H₁).card = 4 := fun v hv => hH₁.deg v hv
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hH₁.card_eq]
  have hE2_card : E2.card = 36 := by
    have himg : E2.image (fun p => (f p.1, f p.2)) = (H₂ ×ˢ H₂).filter fun q => G.Adj q.1 q.2 := by
      ext ⟨w₁, w₂⟩
      simp only [E2, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hfab⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨⟨hf_mem ha, hf_mem hb⟩, hfab⟩
      · rintro ⟨⟨hw1, hw2⟩, h12⟩
        let a := (P.symm ⟨w₁, hw1⟩).1
        let b := (P.symm ⟨w₂, hw2⟩).1
        have ha : a ∈ H₁ := (P.symm ⟨w₁, hw1⟩).2
        have hb : b ∈ H₁ := (P.symm ⟨w₂, hw2⟩).2
        have hfa : f a = w₁ := by
          rw [hf_eq ha]
          have : (⟨a, ha⟩ : ↥(H₁ : Set V)) = P.symm ⟨w₁, hw1⟩ := rfl
          rw [this, P.apply_symm_apply]
        have hfb : f b = w₂ := by
          rw [hf_eq hb]
          have : (⟨b, hb⟩ : ↥(H₁ : Set V)) = P.symm ⟨w₂, hw2⟩ := rfl
          rw [this, P.apply_symm_apply]
        exact ⟨(a, b), ⟨⟨ha, hb⟩, hfa.symm ▸ hfb.symm ▸ h12⟩, Prod.ext hfa hfb⟩
    have hinj : Set.InjOn (fun p : V × V => (f p.1, f p.2)) (E2 : Set (V × V)) := by
      intro p hp q hq hEq
      simp only [E2, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
      exact Prod.ext (hf_inj hp.1.1 hq.1.1 (Prod.mk.inj hEq).1)
        (hf_inj hp.1.2 hq.1.2 (Prod.mk.inj hEq).2)
    rw [← Finset.card_image_of_injOn hinj, himg]
    change (crossEdges G H₂ H₂).card = 36
    rw [card_crossEdges_eq_sum_fst H₂ H₂]
    have hpt : ∀ w ∈ H₂, (G.neighborFinset w ∩ H₂).card = 4 := fun w hw => hH₂.deg w hw
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hH₂.card_eq]
  have hD_eq_inter : dirMatchOverlapSet G H₁ H₂ = E1 ∩ E2 := by
    ext ⟨a, b⟩
    simp only [E1, E2, Finset.mem_inter, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      have hp : a ∈ H₁ ∧ b ∈ H₁ := Finset.mem_product.mp (Finset.mem_filter.mp h).1
      have h12 := (hdir_iff (v₁ := ⟨a, hp.1⟩) (v₂ := ⟨b, hp.2⟩)).mp h
      exact ⟨⟨hp, h12.1⟩, ⟨hp, by rw [hf_eq hp.1, hf_eq hp.2]; exact h12.2⟩⟩
    · rintro ⟨⟨⟨ha, hb⟩, hab⟩, ⟨_, hfab⟩⟩
      exact (hdir_iff (v₁ := ⟨a, ha⟩) (v₂ := ⟨b, hb⟩)).mpr
        ⟨hab, by rw [← hf_eq ha, ← hf_eq hb]; exact hfab⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `ov = 0 ↔ P` is an anti-automorphism
    constructor
    · intro hov0
      have hD0 : (E1 ∩ E2).card = 0 := by rw [← hD_eq_inter, hhist.2.1, hov0]
      have hdisjE : Disjoint E1 E2 := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hD0)
      have hsubO : E1 ∪ E2 ⊆ H₁.offDiag := by
        intro ⟨a, b⟩ h
        rcases Finset.mem_union.mp h with h1 | h2
        · obtain ⟨hprod, hab⟩ := Finset.mem_filter.mp h1
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
          dsimp only at hab
          exact Finset.mem_offDiag.mpr ⟨ha, hb, fun (h : a = b) => G.loopless.irrefl a (h ▸ hab)⟩
        · obtain ⟨hprod, hfab⟩ := Finset.mem_filter.mp h2
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
          dsimp only at hfab
          exact Finset.mem_offDiag.mpr
            ⟨ha, hb, fun (h : a = b) => G.loopless.irrefl (f a) (h ▸ hfab)⟩
      have hU_eq : E1 ∪ E2 = H₁.offDiag :=
        Finset.eq_of_subset_of_card_le hsubO
          (by rw [Finset.card_union_of_disjoint hdisjE, hE1_card, hE2_card,
            Finset.offDiag_card, hH₁.card_eq])
      intro v₁ v₂ hne
      have hv₁ : v₁.1 ∈ H₁ := Finset.mem_coe.mp v₁.2
      have hv₂ : v₂.1 ∈ H₁ := Finset.mem_coe.mp v₂.2
      have hmemO : (v₁.1, v₂.1) ∈ H₁.offDiag :=
        Finset.mem_offDiag.mpr ⟨hv₁, hv₂, fun h => hne (Subtype.ext h)⟩
      rw [← hU_eq, Finset.mem_union] at hmemO
      constructor
      · intro hp12 h12
        have hm1 : (v₁.1, v₂.1) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv₁, hv₂⟩, h12⟩
        have hm2 : (v₁.1, v₂.1) ∈ E2 :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hv₁, hv₂⟩, by rw [hf_eq hv₁, hf_eq hv₂]; exact hp12⟩
        exact Finset.disjoint_left.mp hdisjE hm1 hm2
      · intro hna
        rcases hmemO with h1 | h2
        · exact (hna (Finset.mem_filter.mp h1).2).elim
        · have hf2 := (Finset.mem_filter.mp h2).2
          rw [hf_eq hv₁, hf_eq hv₂] at hf2
          exact hf2
    · intro hanti
      have hD_empty : dirMatchOverlapSet G H₁ H₂ = ∅ := by
        ext ⟨a, b⟩
        simp only [Finset.notMem_empty, iff_false]
        intro h
        have hp := Finset.mem_product.mp (Finset.mem_filter.mp h).1
        obtain ⟨hab, hpab⟩ := (hdir_iff (v₁ := ⟨a, hp.1⟩) (v₂ := ⟨b, hp.2⟩)).mp h
        have hne : (⟨a, hp.1⟩ : ↥(H₁ : Set V)) ≠ ⟨b, hp.2⟩ := by
          intro hEq
          have hab_eq : a = b := congrArg Subtype.val hEq
          exact G.loopless.irrefl a (hab_eq ▸ hab)
        exact (hanti ⟨a, hp.1⟩ ⟨b, hp.2⟩ hne).mp hpab hab
      have h2ov := hhist.2.1
      rw [hD_empty, Finset.card_empty] at h2ov
      omega
  · -- Part 2: `ov = 0 ↔` every joint cell has size `1`
    constructor
    · intro hov0
      have htot1 := hhist.2.2.2.2.2.2.2.1
      rw [hov0] at htot1
      have hEq : (H₁ ×ˢ H₂).filter (fun p => (jointCell G H₁ H₂ p.1 p.2).card = 1) = H₁ ×ˢ H₂ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [Finset.card_product, hH₁.card_eq, hH₂.card_eq]; omega)
      intro v hv w hw
      have hm : (v, w) ∈ (H₁ ×ˢ H₂).filter (fun p => (jointCell G H₁ H₂ p.1 p.2).card = 1) := by
        rw [hEq]; exact Finset.mem_product.mpr ⟨hv, hw⟩
      exact (Finset.mem_filter.mp hm).2
    · intro hall1
      have hEq : (H₁ ×ˢ H₂).filter (fun p => (jointCell G H₁ H₂ p.1 p.2).card = 1) = H₁ ×ˢ H₂ := by
        ext ⟨v, w⟩
        simp only [Finset.mem_filter, Finset.mem_product, and_iff_left_iff_imp]
        rintro ⟨hv, hw⟩; exact hall1 v hv w hw
      have htot1 := hhist.2.2.2.2.2.2.2.1
      rw [hEq, Finset.card_product, hH₁.card_eq, hH₂.card_eq] at htot1
      omega
  · -- Part 3: `ov = 18 ↔ P` is an isomorphism
    constructor
    · intro hov18
      have hD36 : (E1 ∩ E2).card = 36 := by rw [← hD_eq_inter, hhist.2.1, hov18]
      have hEq1 : E1 ∩ E2 = E1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hD36, hE1_card])
      have hEq2 : E1 ∩ E2 = E2 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hD36, hE2_card])
      have hE12 : E1 = E2 := hEq1.symm.trans hEq2
      intro v₁ v₂
      have hv₁ : v₁.1 ∈ H₁ := Finset.mem_coe.mp v₁.2
      have hv₂ : v₂.1 ∈ H₁ := Finset.mem_coe.mp v₂.2
      have hm : (v₁.1, v₂.1) ∈ E1 ↔ (v₁.1, v₂.1) ∈ E2 := by rw [hE12]
      simp only [E1, E2, Finset.mem_filter, Finset.mem_product, hv₁, hv₂, true_and] at hm
      rw [hf_eq hv₁, hf_eq hv₂] at hm
      exact hm.symm
    · intro hiso
      have hE12 : E1 ∩ E2 = E1 := by
        ext ⟨a, b⟩
        simp only [E1, E2, Finset.mem_inter, Finset.mem_filter, Finset.mem_product,
          and_iff_left_iff_imp]
        rintro ⟨⟨ha, hb⟩, hab⟩
        exact ⟨⟨ha, hb⟩, by rw [hf_eq ha, hf_eq hb]; exact (hiso ⟨a, ha⟩ ⟨b, hb⟩).mpr hab⟩
      have h2ov := hhist.2.1
      rw [hD_eq_inter, hE12, hE1_card] at h2ov
      omega

/-- **`12`-Regularity of the `81`-Vertex Outer Subgraph `G[W]` (`IsConway99 G`):**
Every `u ∈ outerSet H₁ H₂` has exact degree `12` inside `outerSet H₁ H₂`, giving `972` directed
(`486` undirected) edges inside `G[W]`. -/
theorem two_disjoint_l23_outer_deg_twelve (hG : IsConway99 G)
    {H₁ H₂ : Finset V} (hH₁ : IsInducedL23 G H₁) (hH₂ : IsInducedL23 G H₂)
    (hDisj : Disjoint H₁ H₂) :
    (∀ u ∈ outerSet H₁ H₂, (G.neighborFinset u ∩ outerSet H₁ H₂).card = 12) ∧
    ∑ u ∈ outerSet H₁ H₂, (G.neighborFinset u ∩ outerSet H₁ H₂).card = 972 := by
  have hpm := two_disjoint_l23_perfect_matching hG hH₁ hH₂ hDisj
  have hlock := two_disjoint_l23_matching_lock hG hH₁ hH₂ hDisj
  have hpt : ∀ u ∈ outerSet H₁ H₂, (G.neighborFinset u ∩ outerSet H₁ H₂).card = 12 := by
    intro u hu
    obtain ⟨hd1, hd2⟩ := hpm.2.2.1 u hu
    have hsplit : (G.neighborFinset u ∩ (H₁ ∪ H₂)) ∪ (G.neighborFinset u ∩ outerSet H₁ H₂) =
        G.neighborFinset u := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, outerSet, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      tauto
    have hdisj_u : Disjoint (G.neighborFinset u ∩ (H₁ ∪ H₂))
        (G.neighborFinset u ∩ outerSet H₁ H₂) :=
      disjoint_sdiff_self_right.mono Finset.inter_subset_right Finset.inter_subset_right
    have hH12 : (G.neighborFinset u ∩ (H₁ ∪ H₂)).card = 2 := by
      rw [Finset.inter_union_distrib_left,
        Finset.card_union_of_disjoint (hDisj.mono Finset.inter_subset_right Finset.inter_subset_right),
        hd1, hd2]
    have hcard := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj_u, hH12, hG.srg.deg u] at hcard
    omega
  refine ⟨hpt, ?_⟩
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hlock.1]

/-- **Independent Joint Cells & Diagonal Fiber Isolation (`IsConway99 G`):**
1. Every joint cell `jointCell G H₁ H₂ v w` (`v ∈ H₁`, `w ∈ H₂`) is an independent set (since
   adjacent vertices inside `C(v, w)` would share two distinct common neighbors `v ∈ H₁` and
   `w ∈ H₂`, violating `λ = 1`).
2. For every diagonal pair `v ∈ H₁`, `w ∈ H₂` (`G.Adj v w`), the unique vertex `u ∈ C(v, w)`
   has zero neighbors in `N(v) ∩ W` and zero neighbors in `N(w) ∩ W` (since `{u, v, w}` already
   saturates `λ = 1` on edges `(u, v)` and `(u, w)`). -/
theorem two_disjoint_l23_jointCell_independent_and_diag_isolated (hG : IsConway99 G)
    {H₁ H₂ : Finset V} (_hH₁ : IsInducedL23 G H₁) (_hH₂ : IsInducedL23 G H₂)
    (hDisj : Disjoint H₁ H₂) :
    (∀ v ∈ H₁, ∀ w ∈ H₂,
      ∀ u₁ ∈ jointCell G H₁ H₂ v w, ∀ u₂ ∈ jointCell G H₁ H₂ v w, ¬ G.Adj u₁ u₂) ∧
    (∀ v ∈ H₁, ∀ w ∈ H₂, G.Adj v w → ∀ u ∈ jointCell G H₁ H₂ v w,
      G.neighborFinset u ∩ (G.neighborFinset v ∩ outerSet H₁ H₂) = ∅ ∧
      G.neighborFinset u ∩ (G.neighborFinset w ∩ outerSet H₁ H₂) = ∅) := by
  refine ⟨?_, ?_⟩
  · intro v hv w hw u₁ hu₁ u₂ hu₂ hadj
    simp only [jointCell, Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu₁ hu₂
    have hv_cn : v ∈ G.neighborFinset u₁ ∩ G.neighborFinset u₂ :=
      Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hu₁.1.1),
         (SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hu₂.1.1)⟩
    have hw_cn : w ∈ G.neighborFinset u₁ ∩ G.neighborFinset u₂ :=
      Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hu₁.1.2),
         (SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hu₂.1.2)⟩
    have hvw_ne : v ≠ w := fun h => Finset.disjoint_left.mp hDisj hv (h ▸ hw)
    exact hvw_ne (Finset.card_le_one.mp (hG.srg.adj_common hadj).le v hv_cn w hw_cn)
  · intro v hv w hw hvw u hu
    simp only [jointCell, Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
    constructor
    · ext x
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, outerSet, Finset.mem_sdiff,
        Finset.mem_univ, Finset.mem_union, true_and, not_or, Finset.notMem_empty, iff_false]
      rintro ⟨hux, hvx, _, hx2⟩
      have hx_cn : x ∈ G.neighborFinset u ∩ G.neighborFinset v :=
        Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hux,
           (SimpleGraph.mem_neighborFinset G _ _).mpr hvx⟩
      have hw_cn : w ∈ G.neighborFinset u ∩ G.neighborFinset v :=
        Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hu.1.2),
           (SimpleGraph.mem_neighborFinset G _ _).mpr hvw⟩
      have hxw : x = w :=
        Finset.card_le_one.mp (hG.srg.adj_common (G.adj_symm hu.1.1)).le x hx_cn w hw_cn
      exact hx2 (hxw ▸ hw)
    · ext x
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, outerSet, Finset.mem_sdiff,
        Finset.mem_univ, Finset.mem_union, true_and, not_or, Finset.notMem_empty, iff_false]
      rintro ⟨hux, hwx, hx1, _⟩
      have hx_cn : x ∈ G.neighborFinset u ∩ G.neighborFinset w :=
        Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hux,
           (SimpleGraph.mem_neighborFinset G _ _).mpr hwx⟩
      have hv_cn : v ∈ G.neighborFinset u ∩ G.neighborFinset w :=
        Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hu.1.1),
           (SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hvw)⟩
      have hxv : x = v :=
        Finset.card_le_one.mp (hG.srg.adj_common (G.adj_symm hu.1.2)).le x hx_cn v hv_cn
      exact hx1 (hxv ▸ hv)

end JointCellsAndOverlap

end Graphs.Conway99
