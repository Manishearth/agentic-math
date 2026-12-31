import Graphs.Conway99.Basic
import Graphs.Conway99.Involution

/-!
# Induced `L_2(3)` Subgraph Structure, Outer Graph Laws, and `P_3 ⊔ K_1` Bounds

This module develops the structural combinatorics of an induced `L_2(3)` (`srg(9, 4, 1, 2)`)
subgraph `H` inside any Conway-family graph `srg(v, k, 1, 2)` and specifically inside Conway-99
(`srg(99, 14, 1, 2)`):

* **Tight-Subgraph Theorem** (`tight_subgraph_le_one`, `tight_subgraph_eq_one`): every external
  vertex `u ∉ H` has `|N(u) ∩ H| ≤ 1` in any `srg(v, k, 1, 2)`, and `|N(u) ∩ H| = 1` in
  Conway-99.
* **Equitable Partition** of `W = V \ H` into 9 cells `C_x = N(x) \ H` of size `10`:
  each `C_x` is 1-regular (`5 K_2`), bipartite graphs between adjacent cells are 1-regular,
  and between non-adjacent cells are 2-regular.
* **Intersection Law** (`inducedL23_inter_law`): two distinct induced `L_2(3)` subgraphs
  intersect in `0`, `1`, or `3` vertices (`∅`, `K_1`, or `K_3`).
* **Outer Graph Laws** on `W = V \ H` (`90` vertices):
  * Matrix identity `A_W^2 + A_W - 12 I = 2 J - B_H` over any commutative ring `R`.
  * Every triangle in `G[W]` is rainbow across the 9 cells.
  * `tr(A_W^3) = 1080` and `G[W]` has exactly `180` triangles.
  * Rainbow `H`-type triangle counts satisfy `t_0 + t_1 + t_2 + t_3 = 180` and
    `t_1 + 2 t_2 + 3 t_3 = 180`, hence `t_0 = 2 t_3 + t_2` and `t_1 = 180 - 3 t_3 - 2 t_2`.
* **Local `P_3 ⊔ K_1` Bounds** (`p3k1_triple_empty`, `p3k1_a_le_one`, `p3k1_b_le_two`).
-/

open scoped BigOperators Matrix
open Matrix SimpleGraph

namespace Graphs.Conway99

/-- A 9-vertex subset `H` of `V` induces an `L_2(3)` (`srg(9, 4, 1, 2)`) subgraph of `G`. -/
structure IsInducedL23 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) : Prop where
  card_eq : H.card = 9
  deg : ∀ x ∈ H, (G.neighborFinset x ∩ H).card = 4
  adj_common : ∀ x ∈ H, ∀ y ∈ H, G.Adj x y →
    (G.neighborFinset x ∩ G.neighborFinset y ∩ H).card = 1
  nonadj_common : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ¬ G.Adj x y →
    (G.neighborFinset x ∩ G.neighborFinset y ∩ H).card = 2

section TightSubgraphAndEquitablePartition

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In any `srg(v, k, 1, 2)`, common neighbors of distinct vertices in an induced `L_2(3)`
subgraph `H` all lie inside `H`. -/
lemma commonNeighbors_subset_of_inducedL23 {k : ℕ} (hG : IsConwayFamily G k)
    {H : Finset V} (hH : IsInducedL23 G H)
    {x y : V} (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y) :
    G.neighborFinset x ∩ G.neighborFinset y ⊆ H := by
  by_cases hadj : G.Adj x y
  · have hEq : G.neighborFinset x ∩ G.neighborFinset y ∩ H =
        G.neighborFinset x ∩ G.neighborFinset y :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [hH.adj_common x hx y hy hadj, hG.adj_common hadj])
    rw [← hEq]
    exact Finset.inter_subset_right
  · have hEq : G.neighborFinset x ∩ G.neighborFinset y ∩ H =
        G.neighborFinset x ∩ G.neighborFinset y :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [hH.nonadj_common x hx y hy hxy hadj, hG.nonadj_common hxy hadj])
    rw [← hEq]
    exact Finset.inter_subset_right

/-- **Tight-Subgraph Theorem (upper bound)**: in any `srg(v, k, 1, 2)`, every vertex outside
an induced `L_2(3)` subgraph `H` has at most `1` neighbor in `H`. -/
theorem tight_subgraph_le_one {k : ℕ} (hG : IsConwayFamily G k)
    {H : Finset V} (hH : IsInducedL23 G H) {u : V} (hu : u ∉ H) :
    (G.neighborFinset u ∩ H).card ≤ 1 := by
  by_contra hgt
  have hge : 1 < (G.neighborFinset u ∩ H).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hge
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx hy
  have hsub := commonNeighbors_subset_of_inducedL23 hG hH hx.2 hy.2 hxy
  have hu_mem : u ∈ G.neighborFinset x ∩ G.neighborFinset y := by
    simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_symm hx.1, G.adj_symm hy.1]
  exact hu (hsub hu_mem)

/-- **Tight-Subgraph Theorem (Conway-99 exactness)**: in Conway-99, every vertex outside
an induced `L_2(3)` subgraph `H` has exactly `1` neighbor in `H`. -/
theorem tight_subgraph_eq_one (hG : IsConway99 G)
    {H : Finset V} (hH : IsInducedL23 G H) {u : V} (hu : u ∉ H) :
    (G.neighborFinset u ∩ H).card = 1 := by
  let W : Finset V := Finset.univ \ H
  have hW_card : W.card = 90 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
    rw [Finset.card_univ, hG.card_eq, hH.card_eq] at h
    change W.card + 9 = 99 at h
    omega
  -- Double count edges between `H` and `W`
  let E : Finset (V × V) := (H ×ˢ W).filter (fun p => G.Adj p.1 p.2)
  have hE_from_H : E.card = 90 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := H) (by
      intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    have hfib : ∀ x ∈ H, (E.filter (fun p => p.1 = x)).card = 10 := by
      intro x hx
      have hbi : E.filter (fun p => p.1 = x) =
          (G.neighborFinset x \ H).image (fun w => (x, w)) := by
        ext ⟨a, b⟩
        simp only [E, W, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
          Finset.mem_univ, true_and, Finset.mem_image, SimpleGraph.mem_neighborFinset,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, hb⟩, hab⟩, rfl⟩
          exact ⟨b, ⟨hab, hb⟩, rfl, rfl⟩
        · rintro ⟨w, ⟨hxw, hwH⟩, rfl, rfl⟩
          exact ⟨⟨⟨hx, hwH⟩, hxw⟩, rfl⟩
      rw [hbi, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      have hsub : G.neighborFinset x ∩ H ⊆ G.neighborFinset x := Finset.inter_subset_left
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      have hsdiff : G.neighborFinset x \ (G.neighborFinset x ∩ H) = G.neighborFinset x \ H := by
        ext y; simp
      rw [hsdiff, hH.deg x hx, hG.srg.deg x] at h1
      omega
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hH.card_eq]
  have hE_from_W : E.card = ∑ w ∈ W, (G.neighborFinset w ∩ H).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := W) (by
      intro p hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
    apply Finset.sum_congr rfl
    intro w hw
    have hbi : E.filter (fun p => p.2 = w) =
        (G.neighborFinset w ∩ H).image (fun x => (x, w)) := by
      ext ⟨a, b⟩
      simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
        Finset.mem_inter, SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, _⟩, hab⟩, rfl⟩
        exact ⟨a, ⟨G.adj_symm hab, ha⟩, rfl, rfl⟩
      · rintro ⟨x, ⟨hwx, hxH⟩, rfl, rfl⟩
        exact ⟨⟨⟨hxH, hw⟩, G.adj_symm hwx⟩, rfl⟩
    rw [hbi, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  have hsum_eq : ∑ w ∈ W, (G.neighborFinset w ∩ H).card = ∑ _w ∈ W, 1 := by
    rw [← hE_from_W, hE_from_H, Finset.sum_const, smul_eq_mul, mul_one, hW_card]
  have hle : ∀ w ∈ W, (G.neighborFinset w ∩ H).card ≤ 1 := by
    intro w hw
    have hwH : w ∉ H := (Finset.mem_sdiff.mp hw).2
    exact tight_subgraph_le_one hG.srg hH hwH
  have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq
  exact hall u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)

/-- The outer cell `C_x = N(x) \ H` attached to `x ∈ H`. -/
def cell (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (x : V) : Finset V :=
  G.neighborFinset x \ H

lemma card_cell (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H)
    {x : V} (hx : x ∈ H) :
    (cell G H x).card = 10 := by
  have hsub : G.neighborFinset x ∩ H ⊆ G.neighborFinset x := Finset.inter_subset_left
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  have hsdiff : G.neighborFinset x \ (G.neighborFinset x ∩ H) = cell G H x := by
    ext y; simp [cell]
  rw [hsdiff, hH.deg x hx, hG.srg.deg x] at h1
  omega

lemma cell_disjoint {k : ℕ} (hG : IsConwayFamily G k) {H : Finset V} (hH : IsInducedL23 G H)
    {x y : V} (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y) :
    Disjoint (cell G H x) (cell G H y) := by
  rw [Finset.disjoint_left]
  intro u hux huy
  simp only [cell, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hux huy
  have hsub := commonNeighbors_subset_of_inducedL23 hG hH hx hy hxy
  exact hux.2 (hsub (by simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hux.1, huy.1]))

/-- Every external vertex `u ∉ H` in Conway-99 has a unique anchor `x ∈ H` with `G.Adj u x`. -/
lemma existsUnique_cellAnchor (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H)
    {u : V} (hu : u ∉ H) :
    ∃! x : V, x ∈ H ∧ G.Adj u x := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (tight_subgraph_eq_one hG hH hu)
  refine ⟨x, ?_, ?_⟩
  · have hmem : x ∈ G.neighborFinset u ∩ H := by rw [hx]; simp
    simpa [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm] using hmem
  · intro y hy
    have hmem : y ∈ G.neighborFinset u ∩ H := by
      simpa [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm] using hy
    rw [hx] at hmem
    exact Finset.mem_singleton.mp hmem

/-- The unique anchor in `H` adjacent to an external vertex `u ∉ H`. -/
noncomputable def cellAnchor (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H)
    (u : V) : V :=
  if hu : u ∉ H then (existsUnique_cellAnchor hG hH hu).choose else u

lemma cellAnchor_mem (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H)
    {u : V} (hu : u ∉ H) :
    cellAnchor hG hH u ∈ H := by
  simp only [cellAnchor, dif_pos hu]
  exact ((existsUnique_cellAnchor hG hH hu).choose_spec.1).1

lemma cellAnchor_adj (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H)
    {u : V} (hu : u ∉ H) :
    G.Adj u (cellAnchor hG hH u) := by
  simp only [cellAnchor, dif_pos hu]
  exact ((existsUnique_cellAnchor hG hH hu).choose_spec.1).2

lemma cellAnchor_eq_of_adj (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H)
    {u x : V} (hu : u ∉ H) (hx : x ∈ H) (hux : G.Adj u x) :
    cellAnchor hG hH u = x := by
  simp only [cellAnchor, dif_pos hu]
  exact ((existsUnique_cellAnchor hG hH hu).choose_spec.2 x ⟨hx, hux⟩).symm

lemma mem_cell_iff_cellAnchor (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H)
    {x : V} (hx : x ∈ H) {u : V} :
    u ∈ cell G H x ↔ u ∉ H ∧ cellAnchor hG hH u = x := by
  constructor
  · intro hu
    simp only [cell, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hu
    exact ⟨hu.2, cellAnchor_eq_of_adj hG hH hu.2 hx (G.adj_symm hu.1)⟩
  · rintro ⟨hu, hanc⟩
    simp only [cell, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    refine ⟨?_, hu⟩
    rw [← hanc]
    exact G.adj_symm (cellAnchor_adj hG hH hu)

/-- **Equitable partition (intra-cell degree = 1)**: each cell `C_x` induces a 1-regular graph (`5 K_2`). -/
theorem card_neighbor_cell_self (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H)
    {x u : V} (hx : x ∈ H) (hu : u ∈ cell G H x) :
    (G.neighborFinset u ∩ cell G H x).card = 1 := by
  have hu' : u ∉ H ∧ G.Adj x u := by
    simpa [cell, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_comm] using hu
  have hEq : G.neighborFinset u ∩ cell G H x = G.neighborFinset u ∩ G.neighborFinset x := by
    ext w
    simp only [cell, Finset.mem_inter, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨huw, hxw, _⟩; exact ⟨huw, hxw⟩
    · rintro ⟨huw, hxw⟩
      refine ⟨huw, hxw, ?_⟩
      intro hwH
      have h1 := cellAnchor_eq_of_adj hG hH hu'.1 hx (G.adj_symm hu'.2)
      have h2 := cellAnchor_eq_of_adj hG hH hu'.1 hwH huw
      have hwx : w = x := h2.symm.trans h1
      rw [hwx] at hxw
      exact G.loopless.irrefl x hxw
  rw [hEq, hG.srg.adj_common (G.adj_symm hu'.2)]

/-- **Equitable partition (adjacent-cell degree = 1)**: for `x ~ y` in `H`, every `u ∈ C_x`
has exactly `1` neighbor in `C_y`. -/
theorem card_neighbor_cell_adj (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H)
    {x y u : V} (hx : x ∈ H) (hy : y ∈ H) (hxy : G.Adj x y) (hu : u ∈ cell G H x) :
    (G.neighborFinset u ∩ cell G H y).card = 1 := by
  obtain ⟨huH, hanc⟩ := (mem_cell_iff_cellAnchor hG hH hx).mp hu
  have huy_ne : u ≠ y := fun h => huH (h ▸ hy)
  have huy_nadj : ¬ G.Adj u y := by
    intro huy
    have := cellAnchor_eq_of_adj hG hH huH hy huy
    rw [hanc] at this
    exact G.loopless.irrefl x (this ▸ hxy)
  have h2 : (G.neighborFinset u ∩ G.neighborFinset y).card = 2 :=
    hG.srg.nonadj_common huy_ne huy_nadj
  have hx_mem : x ∈ G.neighborFinset u ∩ G.neighborFinset y := by
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    exact ⟨by rw [← hanc]; exact cellAnchor_adj hG hH huH, G.adj_symm hxy⟩
  have hEq : G.neighborFinset u ∩ cell G H y =
      (G.neighborFinset u ∩ G.neighborFinset y).erase x := by
    ext w
    simp only [cell, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨huw, hyw, hwH⟩
      exact ⟨fun h => hwH (h ▸ hx), huw, hyw⟩
    · rintro ⟨hwx, huw, hyw⟩
      refine ⟨huw, hyw, ?_⟩
      intro hwH
      have h1 := cellAnchor_eq_of_adj hG hH huH hwH huw
      rw [hanc] at h1
      exact hwx h1.symm
  rw [hEq]
  have := Finset.card_erase_add_one hx_mem
  omega

/-- **Equitable partition (non-adjacent-cell degree = 2)**: for distinct non-adjacent `x, y ∈ H`,
every `u ∈ C_x` has exactly `2` neighbors in `C_y`. -/
theorem card_neighbor_cell_nonadj (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H)
    {x y u : V} (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y) (hxy_nadj : ¬ G.Adj x y)
    (hu : u ∈ cell G H x) :
    (G.neighborFinset u ∩ cell G H y).card = 2 := by
  obtain ⟨huH, hanc⟩ := (mem_cell_iff_cellAnchor hG hH hx).mp hu
  have huy_ne : u ≠ y := fun h => huH (h ▸ hy)
  have huy_nadj : ¬ G.Adj u y := by
    intro huy
    have := cellAnchor_eq_of_adj hG hH huH hy huy
    rw [hanc] at this
    exact hxy this
  have hEq : G.neighborFinset u ∩ cell G H y = G.neighborFinset u ∩ G.neighborFinset y := by
    ext w
    simp only [cell, Finset.mem_inter, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨huw, hyw, _⟩; exact ⟨huw, hyw⟩
    · rintro ⟨huw, hyw⟩
      refine ⟨huw, hyw, ?_⟩
      intro hwH
      have h1 := cellAnchor_eq_of_adj hG hH huH hwH huw
      rw [hanc] at h1
      exact hxy_nadj (h1 ▸ G.adj_symm hyw)
  rw [hEq, hG.srg.nonadj_common huy_ne huy_nadj]

end TightSubgraphAndEquitablePartition

section IntersectionLaw

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Any subset `I ⊆ H` of an induced `L_2(3)` subgraph closed under common neighbors in `H`
must be `∅`, a singleton, a triangle `K_3`, or all of `H`. -/
theorem closed_subset_L23_dichotomy {H I : Finset V} (hH : IsInducedL23 G H)
    (hsub : I ⊆ H)
    (hclosed : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → G.neighborFinset x ∩ G.neighborFinset y ∩ H ⊆ I) :
    I = ∅ ∨ I.card = 1 ∨
    (I.card = 3 ∧ ∀ u ∈ I, ∀ v ∈ I, u ≠ v → G.Adj u v) ∨
    I = H := by
  by_cases hI0 : I.card = 0
  · exact Or.inl (Finset.card_eq_zero.mp hI0)
  by_cases hI1 : I.card = 1
  · exact Or.inr (Or.inl hI1)
  have hge2 : 1 < I.card := by omega
  -- Case split on whether `I` is a clique or contains a non-adjacent pair
  by_cases hclique : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → G.Adj u v
  · -- `I` is a clique of size ≥ 2: pick `x ≠ y` in `I`, their unique common neighbor `z ∈ I`
    obtain ⟨x, hxI, y, hyI, hxy⟩ := Finset.one_lt_card.mp hge2
    have hadj : G.Adj x y := hclique x hxI y hyI hxy
    have hcard1 := hH.adj_common x (hsub hxI) y (hsub hyI) hadj
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard1
    have hz_mem : z ∈ G.neighborFinset x ∩ G.neighborFinset y ∩ H := by rw [hz_eq]; simp
    have hzI : z ∈ I := hclosed x hxI y hyI hxy hz_mem
    have hxz : x ≠ z := by
      rintro rfl
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz_mem
      exact G.loopless.irrefl x hz_mem.1.1
    have hyz : y ≠ z := by
      rintro rfl
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz_mem
      exact G.loopless.irrefl y hz_mem.1.2
    have hI_eq : I = {x, y, z} := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hwI
        by_cases hwx : w = x
        · exact Or.inl hwx
        by_cases hwy : w = y
        · exact Or.inr (Or.inl hwy)
        right; right
        have hw_mem : w ∈ G.neighborFinset x ∩ G.neighborFinset y ∩ H := by
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
          exact ⟨⟨hclique x hxI w hwI (Ne.symm hwx), hclique y hyI w hwI (Ne.symm hwy)⟩, hsub hwI⟩
        rw [hz_eq] at hw_mem
        exact Finset.mem_singleton.mp hw_mem
      · rintro (rfl | rfl | rfl) <;> assumption
    right; right; left
    refine ⟨?_, hclique⟩
    rw [hI_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hyz]
    · simp [hxy, hxz]
  · -- `I` contains a non-adjacent pair `x ≠ y`: show `I = H`
    push Not at hclique
    obtain ⟨x, hxI, y, hyI, hxy, hnadj⟩ := hclique
    have hxH : x ∈ H := hsub hxI
    have hyH : y ∈ H := hsub hyI
    -- Step 1: common neighbors `{a, b}` of `x, y` in `H` lie in `I` and are non-adjacent
    have hcard2 := hH.nonadj_common x hxH y hyH hxy hnadj
    obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hcard2
    have ha_mem : a ∈ G.neighborFinset x ∩ G.neighborFinset y ∩ H := by rw [hab_eq]; simp
    have hb_mem : b ∈ G.neighborFinset x ∩ G.neighborFinset y ∩ H := by rw [hab_eq]; simp
    have haI : a ∈ I := hclosed x hxI y hyI hxy ha_mem
    have hbI : b ∈ I := hclosed x hxI y hyI hxy hb_mem
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha_mem hb_mem
    have hab_nadj : ¬ G.Adj a b := by
      intro hadj_ab
      have h1 := hH.adj_common a ha_mem.2 b hb_mem.2 hadj_ab
      have hx_in : x ∈ G.neighborFinset a ∩ G.neighborFinset b ∩ H := by
        simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          G.adj_symm ha_mem.1.1, G.adj_symm hb_mem.1.1, hxH]
      have hy_in : y ∈ G.neighborFinset a ∩ G.neighborFinset b ∩ H := by
        simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          G.adj_symm ha_mem.1.2, G.adj_symm hb_mem.1.2, hyH]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      rw [hw] at hx_in hy_in
      exact hxy ((Finset.mem_singleton.mp hx_in).trans (Finset.mem_singleton.mp hy_in).symm)
    -- Step 2: triangle mates `c` of `(x, a)` and `d` of `(x, b)` in `H` lie in `I`
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (hH.adj_common x hxH a ha_mem.2 ha_mem.1.1)
    have hc_mem : c ∈ G.neighborFinset x ∩ G.neighborFinset a ∩ H := by rw [hc_eq]; simp
    have hxa_ne : x ≠ a := fun h => G.loopless.irrefl x (h ▸ ha_mem.1.1)
    have hcI : c ∈ I := hclosed x hxI a haI hxa_ne hc_mem
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hc_mem
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp (hH.adj_common x hxH b hb_mem.2 hb_mem.1.1)
    have hd_mem : d ∈ G.neighborFinset x ∩ G.neighborFinset b ∩ H := by rw [hd_eq]; simp
    have hxb_ne : x ≠ b := fun h => G.loopless.irrefl x (h ▸ hb_mem.1.1)
    have hdI : d ∈ I := hclosed x hxI b hbI hxb_ne hd_mem
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hd_mem
    -- Show `{a, b, c, d}` are 4 distinct elements of `N(x) ∩ H`, hence `N(x) ∩ H ⊆ I`
    have hac : a ≠ c := fun h => G.loopless.irrefl a (h ▸ hc_mem.1.2)
    have hbc : b ≠ c := fun h => hab_nadj (h ▸ hc_mem.1.2)
    have had : a ≠ d := fun h => hab_nadj (G.adj_symm (h ▸ hd_mem.1.2))
    have hbd : b ≠ d := fun h => G.loopless.irrefl b (h ▸ hd_mem.1.2)
    have hcd : c ≠ d := by
      rintro rfl
      have h1 := hH.adj_common x hxH c hc_mem.2 hc_mem.1.1
      have ha_in : a ∈ G.neighborFinset x ∩ G.neighborFinset c ∩ H := by
        simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          ha_mem.1.1, G.adj_symm hc_mem.1.2, ha_mem.2]
      have hb_in : b ∈ G.neighborFinset x ∩ G.neighborFinset c ∩ H := by
        simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          hb_mem.1.1, G.adj_symm hd_mem.1.2, hb_mem.2]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      rw [hw] at ha_in hb_in
      exact hab ((Finset.mem_singleton.mp ha_in).trans (Finset.mem_singleton.mp hb_in).symm)
    have hNxH_sub : G.neighborFinset x ∩ H ⊆ I := by
      have h4_sub : ({a, b, c, d} : Finset V) ⊆ G.neighborFinset x ∩ H := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x _).mpr ha_mem.1.1, ha_mem.2⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x _).mpr hb_mem.1.1, hb_mem.2⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x _).mpr hc_mem.1.1, hc_mem.2⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x _).mpr hd_mem.1.1, hd_mem.2⟩
      have h4_card : ({a, b, c, d} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hcd]
        · simp [hbc, hbd]
        · simp [hab, hac, had]
      have hEq4 : ({a, b, c, d} : Finset V) = G.neighborFinset x ∩ H :=
        Finset.eq_of_subset_of_card_le h4_sub (by rw [h4_card, hH.deg x hxH])
      rw [← hEq4]
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    -- Step 3: Every `z ∈ H` now lies in `I`
    right; right; right
    apply Finset.Subset.antisymm hsub
    intro z hzH
    by_cases hzx : z = x
    · exact hzx ▸ hxI
    by_cases hxz_adj : G.Adj x z
    · exact hNxH_sub (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x z).mpr hxz_adj, hzH⟩)
    · obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp
        (hH.nonadj_common x hxH z hzH (Ne.symm hzx) hxz_adj)
      have hp_mem : p ∈ G.neighborFinset x ∩ G.neighborFinset z ∩ H := by rw [hpq_eq]; simp
      have hq_mem : q ∈ G.neighborFinset x ∩ G.neighborFinset z ∩ H := by rw [hpq_eq]; simp
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hp_mem hq_mem
      have hpI : p ∈ I := hNxH_sub (Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G x p).mpr hp_mem.1.1, hp_mem.2⟩)
      have hqI : q ∈ I := hNxH_sub (Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G x q).mpr hq_mem.1.1, hq_mem.2⟩)
      have hz_in : z ∈ G.neighborFinset p ∩ G.neighborFinset q ∩ H := by
        simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          G.adj_symm hp_mem.1.2, G.adj_symm hq_mem.1.2, hzH]
      exact hclosed p hpI q hqI hpq hz_in

/-- **Intersection Law**: two distinct induced `L_2(3)` subgraphs in any `srg(v, k, 1, 2)`
intersect in `0`, `1`, or `3` vertices (`∅`, `K_1`, or `K_3`). -/
theorem inducedL23_inter_law {k : ℕ} (hG : IsConwayFamily G k)
    {H₁ H₂ : Finset V} (hH₁ : IsInducedL23 G H₁) (hH₂ : IsInducedL23 G H₂)
    (hne : H₁ ≠ H₂) :
    (H₁ ∩ H₂).card = 0 ∨ (H₁ ∩ H₂).card = 1 ∨
    ((H₁ ∩ H₂).card = 3 ∧ ∀ u ∈ H₁ ∩ H₂, ∀ v ∈ H₁ ∩ H₂, u ≠ v → G.Adj u v) := by
  have hclosed : ∀ x ∈ H₁ ∩ H₂, ∀ y ∈ H₁ ∩ H₂, x ≠ y →
      G.neighborFinset x ∩ G.neighborFinset y ∩ H₁ ⊆ H₁ ∩ H₂ := by
    intro x hx y hy hxy w hw
    rw [Finset.mem_inter] at hx hy hw ⊢
    refine ⟨hw.2, ?_⟩
    exact commonNeighbors_subset_of_inducedL23 hG hH₂ hx.2 hy.2 hxy hw.1
  rcases closed_subset_L23_dichotomy hH₁ Finset.inter_subset_left hclosed with
    hemp | h1 | h3 | hfull
  · left; rw [hemp, Finset.card_empty]
  · right; left; exact h1
  · right; right; exact h3
  · exfalso
    have hsub12 : H₁ ⊆ H₂ := by
      rw [← hfull]; exact Finset.inter_subset_right
    have hEq : H₁ = H₂ := Finset.eq_of_subset_of_card_le hsub12
      (by rw [hH₁.card_eq, hH₂.card_eq])
    exact hne hEq

end IntersectionLaw

section OuterGraphLaws

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The 90-vertex outer adjacency matrix `A_W` on `{u : V // u ∉ H}`. -/
def outerAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (R : Type*) [Zero R] [One R] : Matrix {u : V // u ∉ H} {u : V // u ∉ H} R :=
  Matrix.of (fun u v => if G.Adj u.1 v.1 then 1 else 0)

/-- The 9-block cell indicator matrix `B_H` on `{u : V // u ∉ H}`: entry `(u, v)` is `1`
iff `u` and `v` share the same anchor in `H`. -/
noncomputable def outerBlockMatrix (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H)
    (R : Type*) [Zero R] [One R] : Matrix {u : V // u ∉ H} {u : V // u ∉ H} R :=
  Matrix.of (fun u v => if cellAnchor hG hH u.1 = cellAnchor hG hH v.1 then 1 else 0)

lemma card_outer_subtype (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H) :
    Fintype.card {u : V // u ∉ H} = 90 := by
  have h1 : Fintype.card {u : V // u ∉ H} = (Finset.univ \ H).card := by
    rw [Fintype.card_subtype]
    congr 1; ext u; simp
  have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
  rw [Finset.card_univ, hG.card_eq, hH.card_eq] at h2
  omega

/-- **Outer Graph Matrix Identity**: over any commutative ring `R`,
`A_W^2 + A_W - 12 I = 2 J - B_H`. -/
theorem outerAdjMatrix_sq_add (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H)
    (R : Type*) [CommRing R] :
    outerAdjMatrix G H R * outerAdjMatrix G H R + outerAdjMatrix G H R -
      (12 : R) • (1 : Matrix {u : V // u ∉ H} {u : V // u ∉ H} R) =
      (2 : R) • allOnesMatrix {u : V // u ∉ H} R - outerBlockMatrix hG hH R := by
  ext u v
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply, mul_one, outerBlockMatrix, Matrix.of_apply]
  -- Evaluate `(A_W^2) u v = |(N(u) ∩ N(v)) \ H|`
  have hsq : (outerAdjMatrix G H R * outerAdjMatrix G H R) u v =
      (((G.neighborFinset u.1 ∩ G.neighborFinset v.1) \ H).card : R) := by
    rw [Matrix.mul_apply]
    have hterm : ∀ w : {w : V // w ∉ H},
        outerAdjMatrix G H R u w * outerAdjMatrix G H R w v =
          if w.1 ∈ (G.neighborFinset u.1 ∩ G.neighborFinset v.1) \ H then (1 : R) else 0 := by
      intro w
      simp only [outerAdjMatrix, Matrix.of_apply, Finset.mem_sdiff, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset, w.2, not_false_eq_true, and_true]
      by_cases hu : G.Adj u.1 w.1 <;> by_cases hv : G.Adj v.1 w.1
      · simp [hu, hv, G.adj_symm hv]
      · have hwv : ¬ G.Adj w.1 v.1 := fun h => hv (G.adj_symm h)
        simp [hu, hv, hwv]
      · simp [hu]
      · simp [hu]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    have hbi : (Finset.univ.filter (fun w : {w : V // w ∉ H} =>
        w.1 ∈ (G.neighborFinset u.1 ∩ G.neighborFinset v.1) \ H)).card =
        ((G.neighborFinset u.1 ∩ G.neighborFinset v.1) \ H).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw; exact (Finset.mem_filter.mp hw).2
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro w hw
        exact ⟨⟨w, (Finset.mem_sdiff.mp hw).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
    rw [hbi]
  -- Split `N(u) ∩ N(v)` into `H` and `W`
  have hsplit : ((G.neighborFinset u.1 ∩ G.neighborFinset v.1) \ H).card +
      (G.neighborFinset u.1 ∩ G.neighborFinset v.1 ∩ H).card =
      (G.neighborFinset u.1 ∩ G.neighborFinset v.1).card := by
    have hsub : G.neighborFinset u.1 ∩ G.neighborFinset v.1 ∩ H ⊆
        G.neighborFinset u.1 ∩ G.neighborFinset v.1 := Finset.inter_subset_left
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    have h2 : (G.neighborFinset u.1 ∩ G.neighborFinset v.1) \
        (G.neighborFinset u.1 ∩ G.neighborFinset v.1 ∩ H) =
        (G.neighborFinset u.1 ∩ G.neighborFinset v.1) \ H := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rwa [h2] at h1
  -- Compute `|N(u) ∩ N(v) ∩ H| = if cellAnchor u = cellAnchor v then 1 else 0`
  have hHin : (G.neighborFinset u.1 ∩ G.neighborFinset v.1 ∩ H).card =
      if cellAnchor hG hH u.1 = cellAnchor hG hH v.1 then 1 else 0 := by
    by_cases hanc : cellAnchor hG hH u.1 = cellAnchor hG hH v.1
    · rw [if_pos hanc]
      have hEq : G.neighborFinset u.1 ∩ G.neighborFinset v.1 ∩ H = {cellAnchor hG hH u.1} := by
        ext x
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hux, _⟩, hxH⟩
          exact (cellAnchor_eq_of_adj hG hH u.2 hxH hux).symm
        · rintro rfl
          exact ⟨⟨cellAnchor_adj hG hH u.2, by rw [hanc]; exact cellAnchor_adj hG hH v.2⟩,
            cellAnchor_mem hG hH u.2⟩
      rw [hEq, Finset.card_singleton]
    · rw [if_neg hanc]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
      have h1 := cellAnchor_eq_of_adj hG hH u.2 hx.2 hx.1.1
      have h2 := cellAnchor_eq_of_adj hG hH v.2 hx.2 hx.1.2
      exact hanc (h1.trans h2.symm)
  rw [hsq]
  have hcast : (((G.neighborFinset u.1 ∩ G.neighborFinset v.1) \ H).card : R) =
      ((G.neighborFinset u.1 ∩ G.neighborFinset v.1).card : R) -
        (if cellAnchor hG hH u.1 = cellAnchor hG hH v.1 then (1 : R) else 0) := by
    have hsplitR : (((G.neighborFinset u.1 ∩ G.neighborFinset v.1) \ H).card : R) +
        ((G.neighborFinset u.1 ∩ G.neighborFinset v.1 ∩ H).card : R) =
        ((G.neighborFinset u.1 ∩ G.neighborFinset v.1).card : R) := by
      rw [← Nat.cast_add, hsplit]
    rw [hHin] at hsplitR
    split_ifs at hsplitR ⊢ <;>
    · simp only [Nat.cast_one, Nat.cast_zero] at hsplitR
      exact eq_sub_of_add_eq hsplitR
  rw [hcast]
  by_cases huv : u = v
  · subst huv
    simp only [Finset.inter_self, hG.srg.deg u.1, outerAdjMatrix, Matrix.of_apply,
      SimpleGraph.irrefl, ↓reduceIte, Matrix.one_apply_eq, mul_one]
    norm_num
  · have huv1 : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
    simp only [Matrix.one_apply_ne huv, mul_zero, sub_zero, outerAdjMatrix, Matrix.of_apply]
    by_cases hadj : G.Adj u.1 v.1
    · rw [hG.srg.adj_common hadj]
      simp only [hadj, ↓reduceIte, Nat.cast_one]
      ring
    · rw [hG.srg.nonadj_common huv1 hadj]
      simp only [hadj, ↓reduceIte, Nat.cast_ofNat]
      ring

/-- Every triangle in the outer graph `G[W]` is rainbow: its three vertices lie in three
distinct cells of `H`. -/
theorem outer_triangle_rainbow (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H)
    {u v w : V} (hu : u ∉ H) (hv : v ∉ H) (hw : w ∉ H)
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    cellAnchor hG hH u ≠ cellAnchor hG hH v ∧
    cellAnchor hG hH v ≠ cellAnchor hG hH w ∧
    cellAnchor hG hH w ≠ cellAnchor hG hH u := by
  have hne : ∀ {a b c : V} (ha : a ∉ H) (hb : b ∉ H) (hc : c ∉ H),
      G.Adj a b → G.Adj a c → G.Adj b c → cellAnchor hG hH a ≠ cellAnchor hG hH b := by
    intro a b c ha hb hc hab hac hbc hanc
    let x := cellAnchor hG hH a
    have hxH : x ∈ H := cellAnchor_mem hG hH ha
    have hax : G.Adj a x := cellAnchor_adj hG hH ha
    have hbx : G.Adj b x := by rw [show x = cellAnchor hG hH b from hanc]; exact cellAnchor_adj hG hH hb
    have h1 := triMate_eq_of_adj hG.srg hab hax hbx
    have h2 := triMate_eq_of_adj hG.srg hab hac hbc
    have hcx : c = x := h2.trans h1.symm
    exact hc (hcx ▸ hxH)
  exact ⟨hne hu hv hw huv (G.adj_symm hwu) hvw,
         hne hv hw hu hvw (G.adj_symm huv) hwu,
         hne hw hu hv hwu (G.adj_symm hvw) huv⟩

/-- Exact cube trace of the 90-vertex outer adjacency matrix: `tr(A_W^3) = 1080`. -/
theorem trace_outerAdjMatrix_cube (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H) :
    (outerAdjMatrix G H ℤ * outerAdjMatrix G H ℤ * outerAdjMatrix G H ℤ).trace = 1080 := by
  let A := outerAdjMatrix G H ℤ
  let J := allOnesMatrix {u : V // u ∉ H} ℤ
  let B := outerBlockMatrix hG hH ℤ
  have hquad := outerAdjMatrix_sq_add hG hH ℤ
  have hA2 : A * A = (12 : ℤ) • (1 : Matrix {u : V // u ∉ H} {u : V // u ∉ H} ℤ) - A +
      (2 : ℤ) • J - B := by
    ext u v
    have := congrArg (fun M => M u v) hquad
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
    linarith
  have hA3 : A * A * A = (12 : ℤ) • A - A * A + (2 : ℤ) • (J * A) - B * A := by
    conv_lhs => rw [hA2]
    simp only [sub_mul, add_mul, Matrix.smul_mul, Matrix.one_mul]
  have hdeg_W : ∀ u : {u : V // u ∉ H}, ∑ v : {v : V // v ∉ H}, A u v = 13 := by
    intro u
    have hterm : ∀ v : {v : V // v ∉ H}, A u v =
        if v.1 ∈ G.neighborFinset u.1 \ H then (1 : ℤ) else 0 := by
      intro v
      simp [A, outerAdjMatrix, SimpleGraph.mem_neighborFinset, v.2]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun v : {v : V // v ∉ H} =>
        v.1 ∈ G.neighborFinset u.1 \ H)).card = (G.neighborFinset u.1 \ H).card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro v hv
        exact ⟨⟨v, (Finset.mem_sdiff.mp hv).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    rw [hcard]
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := G.neighborFinset u.1) (s₂ := H))
    have h2 : G.neighborFinset u.1 \ (G.neighborFinset u.1 ∩ H) = G.neighborFinset u.1 \ H := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [h2, tight_subgraph_eq_one hG hH u.2, hG.srg.deg u.1] at h1
    have h13 : (G.neighborFinset u.1 \ H).card = 13 := by omega
    rw [h13]; rfl
  have htrA : A.trace = 0 := by
    simp [Matrix.trace, Matrix.diag, A, outerAdjMatrix]
  have htrA2 : (A * A).trace = 1170 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have hrow : ∀ u : {u : V // u ∉ H}, ∑ v : {v : V // v ∉ H}, A u v * A v u = 13 := by
      intro u
      have hterm : ∀ v : {v : V // v ∉ H}, A u v * A v u = A u v := by
        intro v
        simp only [A, outerAdjMatrix, Matrix.of_apply]
        by_cases h : G.Adj u.1 v.1
        · simp [h, G.adj_symm h]
        · simp [h]
      simp_rw [hterm]
      exact hdeg_W u
    rw [Finset.sum_congr rfl (fun u _ => hrow u), Finset.sum_const, Finset.card_univ,
      card_outer_subtype hG hH]
    norm_num
  have htrJA : (J * A).trace = 1170 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, J, allOnesMatrix_apply, one_mul]
    have hsym : ∀ u : {u : V // u ∉ H}, ∑ v : {v : V // v ∉ H}, A v u = 13 := by
      intro u
      have hEq : ∀ v : {v : V // v ∉ H}, A v u = A u v := by
        intro v; simp [A, outerAdjMatrix, adj_comm]
      simp_rw [hEq]
      exact hdeg_W u
    rw [Finset.sum_congr rfl (fun u _ => hsym u), Finset.sum_const, Finset.card_univ,
      card_outer_subtype hG hH]
    norm_num
  have htrBA : (B * A).trace = 90 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have hrow : ∀ u : {u : V // u ∉ H}, ∑ v : {v : V // v ∉ H}, B u v * A v u = 1 := by
      intro u
      let x := cellAnchor hG hH u.1
      have hxH : x ∈ H := cellAnchor_mem hG hH u.2
      have hu_cell : u.1 ∈ cell G H x := (mem_cell_iff_cellAnchor hG hH hxH).mpr ⟨u.2, rfl⟩
      have hterm : ∀ v : {v : V // v ∉ H}, B u v * A v u =
          if v.1 ∈ G.neighborFinset u.1 ∩ cell G H x then (1 : ℤ) else 0 := by
        intro v
        simp only [B, A, outerBlockMatrix, outerAdjMatrix, Matrix.of_apply, Finset.mem_inter,
          SimpleGraph.mem_neighborFinset, mem_cell_iff_cellAnchor hG hH hxH, v.2, true_and]
        by_cases h1 : x = cellAnchor hG hH v.1 <;> by_cases h2 : G.Adj u.1 v.1
        · have h1s : cellAnchor hG hH v.1 = x := h1.symm
          have h2s : G.Adj v.1 u.1 := G.adj_symm h2
          simp [x, ← h1, h2, h2s]
        · have h2' : ¬ G.Adj v.1 u.1 := fun h => h2 (G.adj_symm h)
          simp [x, ← h1, h2, h2']
        · have h1' : cellAnchor hG hH v.1 ≠ x := fun h => h1 h.symm
          simp [x, h1, h1', h2]
        · simp [x, h1, h2]
      simp_rw [hterm]
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun v : {v : V // v ∉ H} =>
          v.1 ∈ G.neighborFinset u.1 ∩ cell G H x)).card =
          (G.neighborFinset u.1 ∩ cell G H x).card := by
        refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv; exact (Finset.mem_filter.mp hv).2
        · intro v₁ _ v₂ _ h; exact Subtype.ext h
        · intro v hv
          have hvH : v ∉ H := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2
          exact ⟨⟨v, hvH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
      rw [hcard, card_neighbor_cell_self hG hH hxH hu_cell]
      rfl
    rw [Finset.sum_congr rfl (fun u _ => hrow u), Finset.sum_const, Finset.card_univ,
      card_outer_subtype hG hH]
    norm_num
  change (A * A * A).trace = 1080
  rw [hA3, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, htrA, htrA2, htrJA, htrBA]
  norm_num

/-- The set of unordered triangles (3-element cliques) in the outer graph `G[V \ H]`. -/
def outerTriangles (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) : Finset (Finset V) :=
  ((Finset.univ \ H).powersetCard 3).filter (fun T => ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v)

/-- Exact count of ordered triangles in `G[W]` equals `tr(A_W^3) = 1080`, hence `G[W]` has
exactly `180` unordered triangles. -/
theorem card_outerTriangles (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H) :
    (outerTriangles G H).card = 180 := by
  let W : Finset V := Finset.univ \ H
  let OrdTri : Finset (V × V × V) :=
    (W ×ˢ (W ×ˢ W)).filter (fun p => G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 p.1)
  -- Step 1: `OrdTri.card = tr(A_W^3) = 1080`
  have hOrd_eq_tr : (OrdTri.card : ℤ) =
      (outerAdjMatrix G H ℤ * outerAdjMatrix G H ℤ * outerAdjMatrix G H ℤ).trace := by
    let A := outerAdjMatrix G H ℤ
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    have hsum : ∑ u : {u : V // u ∉ H}, ∑ w : {w : V // w ∉ H}, ∑ v : {v : V // v ∉ H},
        A u v * A v w * A w u =
        ∑ p : {u : V // u ∉ H} × {v : V // v ∉ H} × {w : V // w ∉ H},
          if G.Adj p.1.1 p.2.1.1 ∧ G.Adj p.2.1.1 p.2.2.1 ∧ G.Adj p.2.2.1 p.1.1 then (1 : ℤ) else 0 := by
      symm
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      symm
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      apply Finset.sum_congr rfl; intro w _
      simp only [A, outerAdjMatrix, Matrix.of_apply]
      by_cases h1 : G.Adj u.1 v.1 <;> by_cases h2 : G.Adj v.1 w.1 <;> by_cases h3 : G.Adj w.1 u.1 <;>
        simp [h1, h2, h3]
    change (OrdTri.card : ℤ) =
      ∑ u : {u : V // u ∉ H}, ∑ w : {w : V // w ∉ H}, ∑ v : {v : V // v ∉ H},
        A u v * A v w * A w u
    rw [hsum, Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun p _ => (⟨p.1, (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp ‹_›).1).1).2⟩,
        ⟨p.2.1, (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ‹_›).1).2).1).2⟩,
        ⟨p.2.2, (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ‹_›).1).2).2).2⟩)) ?_ ?_ ?_
    · intro p hp
      simp only [OrdTri, Finset.mem_filter] at hp
      simp [hp.2]
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨a₁, b₁, c₁⟩; rcases p₂ with ⟨a₂, b₂, c₂⟩
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      simp [h]
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      refine ⟨(a, b, c), ?_, rfl⟩
      simp [OrdTri, W, ha, hb, hc, hmem]
  -- Step 2: `OrdTri.card = 6 * (outerTriangles G H).card` via `p ↦ {p.1, p.2.1, p.2.2}`
  have hOrd_eq_6 : OrdTri.card = 6 * (outerTriangles G H).card := by
    let toSet : V × V × V → Finset V := fun p => {p.1, p.2.1, p.2.2}
    have hmem : ∀ p ∈ OrdTri, toSet p ∈ outerTriangles G H := by
      intro ⟨a, b, c⟩ hp
      simp only [OrdTri, W, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨ha, hb, hc⟩, hab, hbc, hca⟩
      have hne1 : a ≠ b := G.ne_of_adj hab
      have hne2 : b ≠ c := G.ne_of_adj hbc
      have hne3 : a ≠ c := (G.ne_of_adj hca).symm
      simp only [outerTriangles, Finset.mem_filter, Finset.mem_powersetCard, toSet]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [ha, hb, hc]
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne2]
        · simp [hne1, hne3]
      · intro u hu v hv huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact (huv rfl).elim
        · exact hab
        · exact G.adj_symm hca
        · exact G.adj_symm hab
        · exact (huv rfl).elim
        · exact hbc
        · exact hca
        · exact G.adj_symm hbc
        · exact (huv rfl).elim
    rw [Finset.card_eq_sum_card_fiberwise hmem]
    have hfib : ∀ T ∈ outerTriangles G H, (OrdTri.filter (fun p => toSet p = T)).card = 6 := by
      intro T hT
      simp only [outerTriangles, Finset.mem_filter, Finset.mem_powersetCard] at hT
      rcases hT with ⟨⟨hTW, hT3⟩, hTclique⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
      have hfib_eq : OrdTri.filter (fun p => toSet p = {a, b, c}) =
          {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
        ext ⟨x, y, z⟩
        simp only [Finset.mem_filter, OrdTri, Finset.mem_product, toSet, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, hxy, hyz, hzx⟩, hEq⟩
          have hx : x ∈ ({a, b, c} : Finset V) := by rw [← hEq]; simp
          have hy : y ∈ ({a, b, c} : Finset V) := by rw [← hEq]; simp
          have hz : z ∈ ({a, b, c} : Finset V) := by rw [← hEq]; simp
          have hne1 : x ≠ y := G.ne_of_adj hxy
          have hne2 : y ≠ z := G.ne_of_adj hyz
          have hne3 : z ≠ x := G.ne_of_adj hzx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            rcases hz with rfl | rfl | rfl
          all_goals first
            | exact (hne1 rfl).elim | exact (hne2 rfl).elim | exact (hne3 rfl).elim
            | simp
        · intro hcases
          have haW : a ∈ W := hTW (by simp)
          have hbW : b ∈ W := hTW (by simp)
          have hcW : c ∈ W := hTW (by simp)
          have h_ab : G.Adj a b := hTclique a (by simp) b (by simp) hab
          have h_ac : G.Adj a c := hTclique a (by simp) c (by simp) hac
          have h_bc : G.Adj b c := hTclique b (by simp) c (by simp) hbc
          rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          all_goals
            refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
            all_goals first
              | rfl | assumption | exact G.adj_symm h_ab | exact G.adj_symm h_ac | exact G.adj_symm h_bc
              | (ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      rw [hfib_eq]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      all_goals simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [trace_outerAdjMatrix_cube hG hH] at hOrd_eq_tr
  have h1080 : OrdTri.card = 1080 := by omega
  omega

/-- Number of edges in `H` induced by the cell anchors of an outer triangle `T`:
equals half the number of ordered pairs `(u, v) ∈ T × T` with `G.Adj (anchor u) (anchor v)`. -/
noncomputable def triHType (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H)
    (T : Finset V) : ℕ :=
  ((T ×ˢ T).filter (fun p => G.Adj (cellAnchor hG hH p.1) (cellAnchor hG hH p.2))).card / 2

/-- Number of outer triangles of `H`-type `i ∈ {0, 1, 2, 3}`. -/
noncomputable def triTypeCount (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H)
    (i : ℕ) : ℕ :=
  ((outerTriangles G H).filter (fun T => triHType hG hH T = i)).card

/-- **Rainbow Triangle `H`-Type Equations**:
Let `t_i = triTypeCount hG hH i` for `i = 0, 1, 2, 3`. Then:
* `t_0 + t_1 + t_2 + t_3 = 180`
* `t_1 + 2 t_2 + 3 t_3 = 180`
* `t_0 = 2 t_3 + t_2` and `t_1 = 180 - 3 t_3 - 2 t_2`. -/
theorem rainbow_triangle_type_equations (hG : IsConway99 G) {H : Finset V} (hH : IsInducedL23 G H) :
    let t0 := triTypeCount hG hH 0
    let t1 := triTypeCount hG hH 1
    let t2 := triTypeCount hG hH 2
    let t3 := triTypeCount hG hH 3
    t0 + t1 + t2 + t3 = 180 ∧
    t1 + 2 * t2 + 3 * t3 = 180 ∧
    t0 = 2 * t3 + t2 ∧
    t1 + 3 * t3 + 2 * t2 = 180 := by
  -- For any outer triangle `T`, the ordered anchor-adjacent pairs in `T × T` have even size ≤ 6
  have htype_props : ∀ T ∈ outerTriangles G H,
      ((T ×ˢ T).filter (fun p => G.Adj (cellAnchor hG hH p.1) (cellAnchor hG hH p.2))).card =
        2 * triHType hG hH T ∧ triHType hG hH T ≤ 3 := by
    intro T hT
    let P := (T ×ˢ T).filter (fun p => G.Adj (cellAnchor hG hH p.1) (cellAnchor hG hH p.2))
    have hdvd : 2 ∣ P.card := by
      refine two_dvd_card_of_fpf_invol P.card P Prod.swap rfl ?_ ?_ ?_
      · intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_product, Prod.swap] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, G.adj_symm hp.2⟩
      · intro ⟨a, b⟩ _; rfl
      · intro ⟨a, b⟩ hp h
        simp only [P, Finset.mem_filter] at hp
        have hab : a = b := (Prod.mk.inj h).2
        rw [hab] at hp
        exact G.loopless.irrefl _ hp.2
    have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
    have hle6 : P.card ≤ 6 := by
      have hsub : P ⊆ (T ×ˢ T).filter (fun p => p.1 ≠ p.2) := by
        intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp ⊢
        refine ⟨hp.1, fun h => G.loopless.irrefl _ (h ▸ hp.2)⟩
      have hdiag : ((T ×ˢ T).filter (fun p => p.1 = p.2)).card = T.card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ ha
          have hb1 : a₁ = b₁ := (Finset.mem_filter.mp h₁).2
          have hb2 : a₂ = b₂ := (Finset.mem_filter.mp h₂).2
          ext <;> [exact ha; exact hb1.symm.trans (ha.trans hb2)]
        · intro a ha; exact ⟨(a, a), by simp [ha], rfl⟩
      have hsplit : ((T ×ˢ T).filter (fun p => p.1 = p.2)).card +
          ((T ×ˢ T).filter (fun p => p.1 ≠ p.2)).card = (T ×ˢ T).card := by
        have hdisj : Disjoint ((T ×ˢ T).filter (fun p => p.1 = p.2))
            ((T ×ˢ T).filter (fun p => p.1 ≠ p.2)) := by
          rw [Finset.disjoint_left]
          intro p h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hunion : (T ×ˢ T).filter (fun p => p.1 = p.2) ∪
            (T ×ˢ T).filter (fun p => p.1 ≠ p.2) = T ×ˢ T := by
          ext p; simp; tauto
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rw [hdiag, Finset.card_product, hT3] at hsplit
      have hle := Finset.card_le_card hsub
      omega
    rcases hdvd with ⟨q, hq⟩
    dsimp only [P] at hq hle6
    dsimp only [triHType]
    omega
  -- Sum 1: `t0 + t1 + t2 + t3 = 180`
  have hsum1 : triTypeCount hG hH 0 + triTypeCount hG hH 1 +
      triTypeCount hG hH 2 + triTypeCount hG hH 3 = 180 := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := outerTriangles G H)
      (t := ({0, 1, 2, 3} : Finset ℕ)) (f := triHType hG hH) (by
        intro T hT
        have hle := (htype_props T hT).2
        change triHType hG hH T ∈ ({0, 1, 2, 3} : Finset ℕ)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega)
    rw [card_outerTriangles hG hH] at hpart
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hpart
    dsimp [triTypeCount]
    omega
  -- Sum 2: Double-count ordered pairs `(u, v)` in `W × W` with `G.Adj u v` and `G.Adj (anchor u) (anchor v)`
  let W : Finset V := Finset.univ \ H
  let AdjArcs : Finset (V × V) :=
    (W ×ˢ W).filter (fun p => G.Adj p.1 p.2 ∧ G.Adj (cellAnchor hG hH p.1) (cellAnchor hG hH p.2))
  -- Count `AdjArcs.card = 360` directly from the equitable partition
  have hArcs_card : AdjArcs.card = 360 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := W) (by
      intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    have hrow : ∀ u ∈ W, (AdjArcs.filter (fun p => p.1 = u)).card = 4 := by
      intro u hu
      have huH : u ∉ H := (Finset.mem_sdiff.mp hu).2
      let x := cellAnchor hG hH u
      have hxH : x ∈ H := cellAnchor_mem hG hH huH
      have hu_cell : u ∈ cell G H x := (mem_cell_iff_cellAnchor hG hH hxH).mpr ⟨huH, rfl⟩
      -- Map `(u, v)` to `y = cellAnchor v ∈ N(x) ∩ H`; each of the 4 such `y` has fiber size 1
      let φ : V × V → V := fun p => cellAnchor hG hH p.2
      have hφ_mem : ∀ p ∈ AdjArcs.filter (fun p => p.1 = u), φ p ∈ G.neighborFinset x ∩ H := by
        intro p hp
        simp only [AdjArcs, W, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
          Finset.mem_univ, true_and] at hp
        rcases hp with ⟨⟨⟨_, hvH⟩, _, hanc_adj⟩, rfl⟩
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x _).mpr hanc_adj,
          cellAnchor_mem hG hH hvH⟩
      rw [Finset.card_eq_sum_card_fiberwise hφ_mem]
      have hfib1 : ∀ y ∈ G.neighborFinset x ∩ H,
          ((AdjArcs.filter (fun p => p.1 = u)).filter (fun p => φ p = y)).card = 1 := by
        intro y hy
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
        have hbi : (AdjArcs.filter (fun p => p.1 = u)).filter (fun p => φ p = y) =
            (G.neighborFinset u ∩ cell G H y).image (fun v => (u, v)) := by
          ext ⟨a, b⟩
          simp only [AdjArcs, W, φ, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_inter,
            SimpleGraph.mem_neighborFinset, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨⟨_, hbH⟩, hab, _⟩, rfl⟩, hby⟩
            exact ⟨b, ⟨hab, (mem_cell_iff_cellAnchor hG hH hy.2).mpr ⟨hbH, hby⟩⟩, rfl, rfl⟩
          · rintro ⟨v, ⟨huv, hv_cell⟩, rfl, rfl⟩
            obtain ⟨hvH, hv_anc⟩ := (mem_cell_iff_cellAnchor hG hH hy.2).mp hv_cell
            exact ⟨⟨⟨⟨huH, hvH⟩, huv, by rw [hv_anc]; exact hy.1⟩, rfl⟩, hv_anc⟩
        rw [hbi, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        exact card_neighbor_cell_adj hG hH hxH hy.2 hy.1 hu_cell
      rw [Finset.sum_congr rfl hfib1, Finset.sum_const, smul_eq_mul, mul_one, hH.deg x hxH]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
    have hW90 : W.card = 90 := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
      rw [Finset.card_univ, hG.card_eq, hH.card_eq] at h
      change W.card + 9 = 99 at h
      omega
    rw [hW90]
  -- Count `AdjArcs.card = 2 * ∑ T ∈ outerTriangles, triHType T` via mapping `(u, v)` to `{u, v, triMate u v}`
  have hArcs_tri : AdjArcs.card = 2 * (triTypeCount hG hH 1 + 2 * triTypeCount hG hH 2 +
      3 * triTypeCount hG hH 3) := by
    let toTri : V × V → Finset V := fun p => {p.1, p.2, triMate hG.srg p.1 p.2}
    have htoTri_mem : ∀ p ∈ AdjArcs, toTri p ∈ outerTriangles G H := by
      intro ⟨u, v⟩ hp
      simp only [AdjArcs, W, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨huH, hvH⟩, huv, hanc_adj⟩
      let w := triMate hG.srg u v
      have huw : G.Adj u w := triMate_adj_left hG.srg huv
      have hvw : G.Adj v w := triMate_adj_right hG.srg huv
      have hwH : w ∉ H := by
        intro hw_in
        have h1 := cellAnchor_eq_of_adj hG hH huH hw_in huw
        have h2 := cellAnchor_eq_of_adj hG hH hvH hw_in hvw
        rw [h1, h2] at hanc_adj
        exact G.loopless.irrefl w hanc_adj
      have hne1 : u ≠ v := G.ne_of_adj huv
      have hne2 : v ≠ w := G.ne_of_adj hvw
      have hne3 : u ≠ w := G.ne_of_adj huw
      simp only [outerTriangles, Finset.mem_filter, Finset.mem_powersetCard, toTri]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huH⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvH⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwH⟩
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa [w] using hne2
        · simp [w, hne1, hne3]
      · intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact huv
        · exact huw
        · exact G.adj_symm huv
        · exact (hab rfl).elim
        · exact hvw
        · exact G.adj_symm huw
        · exact G.adj_symm hvw
        · exact (hab rfl).elim
    rw [Finset.card_eq_sum_card_fiberwise htoTri_mem]
    have hfib : ∀ T ∈ outerTriangles G H,
        (AdjArcs.filter (fun p => toTri p = T)).card = 2 * triHType hG hH T := by
      intro T hT
      rw [← (htype_props T hT).1]
      congr 1
      ext ⟨u, v⟩
      simp only [AdjArcs, W, toTri, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      simp only [outerTriangles, Finset.mem_filter, Finset.mem_powersetCard] at hT
      rcases hT with ⟨⟨hTW, hT3⟩, hTclique⟩
      constructor
      · rintro ⟨⟨_, _, hanc_adj⟩, hEq⟩
        have huT : u ∈ T := by rw [← hEq]; simp
        have hvT : v ∈ T := by rw [← hEq]; simp
        exact ⟨⟨huT, hvT⟩, hanc_adj⟩
      · rintro ⟨⟨huT, hvT⟩, hanc_adj⟩
        have huv_ne : u ≠ v := fun h => G.loopless.irrefl _ (h ▸ hanc_adj)
        have huv : G.Adj u v := hTclique u huT v hvT huv_ne
        have huH : u ∉ H := (Finset.mem_sdiff.mp (hTW huT)).2
        have hvH : v ∉ H := (Finset.mem_sdiff.mp (hTW hvT)).2
        refine ⟨⟨⟨huH, hvH⟩, huv, hanc_adj⟩, ?_⟩
        obtain ⟨a, b, c, hab, hac, hbc, hT_eq⟩ := Finset.card_eq_three.mp hT3
        -- Show `{u, v, triMate u v} = T` since `T` has a 3rd vertex `z` adjacent to both `u` and `v`
        have hsub3 : ({u, v, triMate hG.srg u v} : Finset V) ⊆ T := by
          -- Pick the unique element `z ∈ T \ {u, v}`
          have hpair_sub : ({u, v} : Finset V) ⊆ T := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hdiff_card : (T \ {u, v}).card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card hpair_sub
            rw [Finset.card_pair huv_ne, hT3] at this
            omega
          obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hdiff_card
          have hz_mem : z ∈ T \ {u, v} := by rw [hz_eq]; simp
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz_mem
          push Not at hz_mem
          have huz : G.Adj u z := hTclique u huT z hz_mem.1 (Ne.symm hz_mem.2.1)
          have hvz : G.Adj v z := hTclique v hvT z hz_mem.1 (Ne.symm hz_mem.2.2)
          have hm_eq : triMate hG.srg u v = z := (triMate_eq_of_adj hG.srg huv huz hvz).symm
          rw [hm_eq]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact huT
          · exact hvT
          · exact hz_mem.1
        apply Finset.eq_of_subset_of_card_le hsub3
        rw [hT3, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm (triMate_ne_right hG.srg huv)]
        · simp [huv_ne, G.ne_of_adj (triMate_adj_left hG.srg huv)]
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
    congr 1
    -- Partition `∑ T ∈ outerTriangles, triHType T` by fiber values `{0, 1, 2, 3}`
    have hsum_fib := Finset.sum_fiberwise_of_maps_to (s := outerTriangles G H)
      (t := ({0, 1, 2, 3} : Finset ℕ)) (g := triHType hG hH) (f := triHType hG hH) (by
        intro T hT
        have hle := (htype_props T hT).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega)
    rw [← hsum_fib]
    have hconst : ∀ i ∈ ({0, 1, 2, 3} : Finset ℕ),
        ∑ T ∈ (outerTriangles G H).filter (fun T => triHType hG hH T = i), triHType hG hH T =
          triTypeCount hG hH i * i := by
      intro i _
      rw [Finset.sum_congr rfl (fun T hT => (Finset.mem_filter.mp hT).2),
        Finset.sum_const, smul_eq_mul]
      rfl
    rw [Finset.sum_congr rfl hconst]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  dsimp only
  omega

end OuterGraphLaws

section LocalP3K1Bounds

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Four vertices `(v₁, v₂, v₃, v₄)` induce `P_3 ⊔ K_1`: a 2-edge path `v₁ - v₂ - v₃`
together with an isolated vertex `v₄`. -/
structure IsInducedP3K1 (G : SimpleGraph V) (v₁ v₂ v₃ v₄ : V) : Prop where
  adj12 : G.Adj v₁ v₂
  adj23 : G.Adj v₂ v₃
  nadj13 : ¬ G.Adj v₁ v₃
  nadj14 : ¬ G.Adj v₁ v₄
  nadj24 : ¬ G.Adj v₂ v₄
  nadj34 : ¬ G.Adj v₃ v₄
  ne13 : v₁ ≠ v₃
  ne14 : v₁ ≠ v₄
  ne24 : v₂ ≠ v₄
  ne34 : v₃ ≠ v₄

/-- In any `srg(v, k, 1, 2)`, the three path vertices of an induced `P_3 ⊔ K_1` have no
common neighbor (`N(v₁) ∩ N(v₂) ∩ N(v₃) = ∅`). -/
theorem p3k1_triple_empty {k : ℕ} (hG : IsConwayFamily G k) {v₁ v₂ v₃ v₄ : V}
    (hP : IsInducedP3K1 G v₁ v₂ v₃ v₄) :
    G.neighborFinset v₁ ∩ G.neighborFinset v₂ ∩ G.neighborFinset v₃ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
  have h1 := triMate_eq_of_adj hG hx.1.2 (G.adj_symm hP.adj12) (G.adj_symm hx.1.1)
  have h2 := triMate_eq_of_adj hG hx.1.2 hP.adj23 (G.adj_symm hx.2)
  exact hP.ne13 (h1.trans h2.symm)

/-- In any `srg(v, k, 1, 2)`, `a = |N(v₁) ∩ N(v₃) ∩ N(v₄)| ≤ 1`. -/
theorem p3k1_a_le_one {k : ℕ} (hG : IsConwayFamily G k) {v₁ v₂ v₃ v₄ : V}
    (hP : IsInducedP3K1 G v₁ v₂ v₃ v₄) :
    (G.neighborFinset v₁ ∩ G.neighborFinset v₃ ∩ G.neighborFinset v₄).card ≤ 1 := by
  have hv₂_mem : v₂ ∈ G.neighborFinset v₁ ∩ G.neighborFinset v₃ := by
    simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hP.adj12, G.adj_symm hP.adj23]
  have hsub : G.neighborFinset v₁ ∩ G.neighborFinset v₃ ∩ G.neighborFinset v₄ ⊆
      (G.neighborFinset v₁ ∩ G.neighborFinset v₃).erase v₂ := by
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx ⊢
    refine ⟨?_, hx.1.1, hx.1.2⟩
    rintro rfl
    exact hP.nadj24 (G.adj_symm hx.2)
  have hcard1 : ((G.neighborFinset v₁ ∩ G.neighborFinset v₃).erase v₂).card = 1 := by
    have h1 := Finset.card_erase_add_one hv₂_mem
    have h2 := hG.nonadj_common hP.ne13 hP.nadj13
    omega
  exact (Finset.card_le_card hsub).trans_eq hcard1

/-- In any `srg(v, k, 1, 2)`, `b₁ = |N(v₁) ∩ N(v₂) ∩ N(v₄)| ≤ 1`. -/
theorem p3k1_b1_le_one {k : ℕ} (hG : IsConwayFamily G k) {v₁ v₂ v₃ v₄ : V}
    (hP : IsInducedP3K1 G v₁ v₂ v₃ v₄) :
    (G.neighborFinset v₁ ∩ G.neighborFinset v₂ ∩ G.neighborFinset v₄).card ≤ 1 := by
  calc (G.neighborFinset v₁ ∩ G.neighborFinset v₂ ∩ G.neighborFinset v₄).card
      ≤ (G.neighborFinset v₁ ∩ G.neighborFinset v₂).card := Finset.card_le_card Finset.inter_subset_left
    _ = 1 := hG.adj_common hP.adj12

/-- In any `srg(v, k, 1, 2)`, `b₂ = |N(v₂) ∩ N(v₃) ∩ N(v₄)| ≤ 1`. -/
theorem p3k1_b2_le_one {k : ℕ} (hG : IsConwayFamily G k) {v₁ v₂ v₃ v₄ : V}
    (hP : IsInducedP3K1 G v₁ v₂ v₃ v₄) :
    (G.neighborFinset v₂ ∩ G.neighborFinset v₃ ∩ G.neighborFinset v₄).card ≤ 1 := by
  calc (G.neighborFinset v₂ ∩ G.neighborFinset v₃ ∩ G.neighborFinset v₄).card
      ≤ (G.neighborFinset v₂ ∩ G.neighborFinset v₃).card := Finset.card_le_card Finset.inter_subset_left
    _ = 1 := hG.adj_common hP.adj23

/-- In any `srg(v, k, 1, 2)`, `b = b₁ + b₂ ≤ 2`. -/
theorem p3k1_b_le_two {k : ℕ} (hG : IsConwayFamily G k) {v₁ v₂ v₃ v₄ : V}
    (hP : IsInducedP3K1 G v₁ v₂ v₃ v₄) :
    (G.neighborFinset v₁ ∩ G.neighborFinset v₂ ∩ G.neighborFinset v₄).card +
    (G.neighborFinset v₂ ∩ G.neighborFinset v₃ ∩ G.neighborFinset v₄).card ≤ 2 := by
  have h1 := p3k1_b1_le_one hG hP
  have h2 := p3k1_b2_le_one hG hP
  omega

end LocalP3K1Bounds

end Graphs.Conway99
