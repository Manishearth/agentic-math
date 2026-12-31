import Graphs.Conway99.L23Involution

/-!
# Disjoint Involution-Stabilized `L_2(3)` Pair Theory and `K_5 ⇒ K_5 ∪ K_2`

Building on `Graphs.Conway99.L23Involution` (`InvolutionFrame`), this module develops the
combinatorial structure of disjoint `t`-stabilized induced `L_2(3)` subgraphs `H_{ij}` and
`H_{kl}` (`{i, j} ∩ {k, l} = ∅`) in a Conway-99 graph `srg(99, 14, 1, 2)` and proves the
`K_5 ⇒ K_5 ∪ K_2` forcing theorem in `G_{L_2(3)}`:

1. **Master `Γ_2` Partition & Rank-1 Double Counting** (`gamma2_split_subset`,
   `gamma2_double_count_subset`): for any `S ⊆ Fin 7` and `x ∈ SO_{ij}` (`i, j ∉ S`),
   `2 * |N(x) ∩ pairBlock S| + |N(x) ∩ crossBlock S Sᶜ| = 4 * |S|`.
2. **Claim 1 (`4 K_2` Matching) & Claim 2 (`μ = 2` Saturation)**
   (`disj_l23_matching_and_mu_saturation`, `disjSame_iff`): the bipartite graph between
   `SO_{ij}` and `SO_{kl}` is a `4 K_2` perfect matching respecting `t`-orbits and governed
   by a single parity bit `same = disjSame F i j k l`; every forbidden cross-pair has its
   `2` common neighbors saturated inside `SO_{ij} ∪ SO_{kl}`, hence `0` common neighbors
   outside (in particular in `V_rem`).
3. **Claim 3 (Exact-`3` Split in `V_rem`) & `6`-Vertex Union**
   (`disj_l23_vRem_deg_eq_three`, `disj_l23_vRem_forbidden_union_six`): every vertex of
   `SO_{ij} ∪ SO_{kl}` has exact degree `3` in the `12`-vertex remaining block `V_rem`, and
   every forbidden cross-pair has disjoint `3`-element neighborhoods in `V_rem` (union `6`).
4. **`K_5 ⇒ K_5 ∪ K_2`** (`k5_forces_k2`, `k5_01234_forces_56`): if all `10` pairs inside a
   `5`-subset of `Fin 7` satisfy `IsQ2Pair`, then the complementary pair `{p, q}` is forced
   to satisfy `IsQ2Pair`.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section L23Disjoint

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-! ### Section 1: Basic SRG Helpers, `IsQ2Pair`, and `Γ_2(v₀)` Pair-Block Decomposition -/

private lemma disj_sum_inter_comm (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  simp_rw [Finset.card_eq_sum_ones]
  have hL : ∑ a ∈ A, ∑ _b ∈ G.neighborFinset a ∩ B, (1 : ℕ) =
      ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter]; congr 1; ext b; simp [SimpleGraph.mem_neighborFinset, and_comm]
  have hR : ∑ b ∈ B, ∑ _a ∈ G.neighborFinset b ∩ A, (1 : ℕ) =
      ∑ b ∈ B, ∑ a ∈ A, if G.Adj a b then 1 else 0 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_filter]; congr 1; ext a
    simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
  rw [hL, hR, Finset.sum_comm]

lemma zVert_comm (F : InvolutionFrame G t) {i j : Fin 7} (hij : i ≠ j) (s₁ s₂ : Bool) :
    zVert F i s₁ j s₂ = zVert F j s₂ i s₁ :=
  (zVert_eq_iff F hij hij.symm s₁ s₂ s₂ s₁).mpr (Or.inr ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)

lemma zVert_nadj_t (F : InvolutionFrame G t) {i j : Fin 7} (hij : i ≠ j) (s₁ s₂ : Bool) :
    ¬ G.Adj (zVert F i s₁ j s₂) (t (zVert F i s₁ j s₂)) := by
  rw [F.adj_t_iff]
  have hm := zVert_mem_gamma2 F hij s₁ s₂
  simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
    SimpleGraph.mem_neighborFinset, true_and] at hm
  push Not at hm
  exact hm.2

lemma zVert_adj_edge_iff (F : InvolutionFrame G t) {i j k : Fin 7} (hij : i ≠ j)
    (s₁ s₂ sk : Bool) :
    G.Adj (F.edge k sk) (zVert F i s₁ j s₂) ↔ (k = i ∧ sk = s₁) ∨ (k = j ∧ sk = s₂) := by
  constructor
  · intro hadj
    have hm : F.edge k sk ∈ G.neighborFinset (zVert F i s₁ j s₂) ∩ G.neighborFinset F.v₀ :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj.symm,
        (SimpleGraph.mem_neighborFinset G _ _).mpr (F.edge_adj k sk)⟩
    rw [zVert_neighbors_in_N0 F hij s₁ s₂] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2
    · exact Or.inl (Prod.mk.inj (F.edge_inj h1))
    · exact Or.inr (Prod.mk.inj (F.edge_inj h2))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (zVert_spec F hij sk s₂).2.1
    · exact (zVert_spec F hij s₁ sk).2.2

/-- Predicate `q_2(S_{ij}) = O_{ij}`: `S_{ij}` and `O_{ij}` form a `C_4` (equivalently `H_{ij}`
is an induced `L_2(3)` subgraph). -/
def IsQ2Pair (F : InvolutionFrame G t) (i j : Fin 7) : Prop :=
  q2 G t (zVert F i false j false) = oppOrbit F i j

lemma isQ2Pair_iff_adj (F : InvolutionFrame G t) {i j : Fin 7} (hij : i ≠ j) :
    IsQ2Pair F i j ↔
      G.Adj (zVert F i false j false) (zVert F i false j true) ∧
      G.Adj (zVert F i false j false) (zVert F i true j false) := by
  set sLL := zVert F i false j false
  set oLR := zVert F i false j true
  set oRL := zVert F i true j false
  have ho_t : t oLR = oRL := zVert_t_apply F hij false true
  have hs_ne : sLL ≠ t sLL := by
    rw [zVert_t_apply F hij false false, ne_eq, zVert_eq_iff F hij hij]; simp
  have hs_na : ¬ G.Adj sLL (t sLL) := zVert_nadj_t F hij false false
  have ho_ne : oLR ≠ oRL := by
    rw [ne_eq, zVert_eq_iff F hij hij]; simp [hij]
  constructor
  · intro hq
    have h1 : oLR ∈ q2 G t sLL := by rw [hq]; simp [oppOrbit, oLR]
    have h2 : oRL ∈ q2 G t sLL := by rw [hq]; simp [oppOrbit, oRL]
    exact ⟨(SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp h1).1,
      (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp h2).1⟩
  · rintro ⟨h1, h2⟩
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      simp only [oppOrbit, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h1,
          (SimpleGraph.mem_neighborFinset G _ _).mpr ?_⟩
        change G.Adj (t sLL) oLR
        rw [show oLR = t oRL by rw [← ho_t, F.ht2]]
        exact t.map_rel_iff.mpr h2
      · refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h2,
          (SimpleGraph.mem_neighborFinset G _ _).mpr ?_⟩
        change G.Adj (t sLL) oRL
        rw [← ho_t]
        exact t.map_rel_iff.mpr h1
    · rw [q2, F.hG.srg.nonadj_common hs_ne hs_na, oppOrbit, Finset.card_pair ho_ne]

lemma isQ2Pair_symm (F : InvolutionFrame G t) {i j : Fin 7} (hij : i ≠ j)
    (hq : IsQ2Pair F i j) : IsQ2Pair F j i := by
  rw [isQ2Pair_iff_adj F hij.symm]
  obtain ⟨h1, h2⟩ := (isQ2Pair_iff_adj F hij).mp hq
  rw [zVert_comm F hij.symm false false, zVert_comm F hij.symm false true,
    zVert_comm F hij.symm true false]
  exact ⟨h2, h1⟩

/-- The `4`-vertex `Γ_2`-block `SO_{ij} = S_{ij} ∪ O_{ij}` attached to `{i, j}`. -/
noncomputable def soBlock (F : InvolutionFrame G t) (i j : Fin 7) : Finset V :=
  sameOrbit F i j ∪ oppOrbit F i j

/-- All ordered pairs `(a, b)` with `a < b` in `S ⊆ Fin 7`. -/
def ordPairsIn (S : Finset (Fin 7)) : Finset (Fin 7 × Fin 7) :=
  (S ×ˢ S).filter fun p => p.1 < p.2

/-- Union of `SO_{ab}` over all unordered pairs `{a, b} ⊆ S`. -/
noncomputable def pairBlock (F : InvolutionFrame G t) (S : Finset (Fin 7)) : Finset V :=
  (ordPairsIn S).biUnion fun p => soBlock F p.1 p.2

/-- Union of `SO_{ab}` over all pairs `(a, b) ∈ S × T`. -/
noncomputable def crossBlock (F : InvolutionFrame G t) (S T : Finset (Fin 7)) : Finset V :=
  (S ×ˢ T).biUnion fun p => soBlock F p.1 p.2

lemma mem_soBlock_iff (F : InvolutionFrame G t) (i j : Fin 7) (w : V) :
    w ∈ soBlock F i j ↔ ∃ sa sb : Bool, w = zVert F i sa j sb := by
  simp only [soBlock, sameOrbit, oppOrbit, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((rfl | rfl) | (rfl | rfl))
    · exact ⟨false, false, rfl⟩
    · exact ⟨true, true, rfl⟩
    · exact ⟨false, true, rfl⟩
    · exact ⟨true, false, rfl⟩
  · rintro ⟨sa, sb, rfl⟩; cases sa <;> cases sb <;> simp

lemma soBlock_comm (F : InvolutionFrame G t) {i j : Fin 7} (hij : i ≠ j) :
    soBlock F i j = soBlock F j i := by
  ext w; simp only [mem_soBlock_iff]
  exact ⟨fun ⟨a, b, h⟩ => ⟨b, a, h.trans (zVert_comm F hij a b)⟩,
    fun ⟨a, b, h⟩ => ⟨b, a, h.trans (zVert_comm F hij.symm a b)⟩⟩

lemma soBlock_card (F : InvolutionFrame G t) {i j : Fin 7} (hij : i ≠ j) :
    (soBlock F i j).card = 4 := by
  have heq : soBlock F i j =
      Finset.univ.image (fun p : Bool × Bool => zVert F i p.1 j p.2) := by
    ext w; rw [mem_soBlock_iff, Finset.mem_image]
    exact ⟨fun ⟨a, b, h⟩ => ⟨(a, b), Finset.mem_univ _, h.symm⟩,
      fun ⟨⟨a, b⟩, _, h⟩ => ⟨a, b, h.symm⟩⟩
  rw [heq, Finset.card_image_of_injective]
  · simp
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    rw [zVert_eq_iff F hij hij] at h
    rcases h with ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | ⟨⟨hi, _⟩, _⟩
    · rfl
    · exact absurd hi hij

lemma soBlock_disjoint (F : InvolutionFrame G t)
    {a b c d : Fin 7} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    Disjoint (soBlock F a b) (soBlock F c d) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  obtain ⟨s1, s2, rfl⟩ := (mem_soBlock_iff F a b w).mp h1
  obtain ⟨r1, r2, h⟩ := (mem_soBlock_iff F c d _).mp h2
  rw [zVert_eq_iff F hab hcd] at h
  exact hne (h.imp (fun p => ⟨p.1.1, p.2.1⟩) (fun p => ⟨p.1.1, p.2.1⟩))

lemma soBlock_subset_gamma2 (F : InvolutionFrame G t) {i j : Fin 7} (hij : i ≠ j) :
    soBlock F i j ⊆ gamma2 G F.v₀ := by
  intro w hw
  obtain ⟨sa, sb, rfl⟩ := (mem_soBlock_iff F i j w).mp hw
  exact zVert_mem_gamma2 F hij sa sb

lemma mem_gamma2_iff_soBlock (F : InvolutionFrame G t) (w : V) :
    w ∈ gamma2 G F.v₀ ↔ ∃ a b : Fin 7, a < b ∧ w ∈ soBlock F a b := by
  constructor
  · intro hw
    simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset, true_and] at hw
    push Not at hw
    obtain ⟨hwv, hwna⟩ := hw
    have hcn2 := F.hG.srg.nonadj_common hwv.symm hwna
    obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset F.v₀ ∩ G.neighborFinset w).card)
    have hu₁' : u₁ ∈ Finset.univ.image (Function.uncurry F.edge) := by
      rw [← F.neighborFinset_v0_eq]; exact (Finset.mem_inter.mp hu₁).1
    have hu₂' : u₂ ∈ Finset.univ.image (Function.uncurry F.edge) := by
      rw [← F.neighborFinset_v0_eq]; exact (Finset.mem_inter.mp hu₂).1
    obtain ⟨⟨a, sa⟩, _, rfl⟩ := Finset.mem_image.mp hu₁'
    obtain ⟨⟨b, sb⟩, _, rfl⟩ := Finset.mem_image.mp hu₂'
    have hwa : G.Adj (F.edge a sa) w :=
      ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hu₁).2).symm
    have hwb : G.Adj (F.edge b sb) w :=
      ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hu₂).2).symm
    have hab : a ≠ b := by
      rintro rfl
      have hsne : sa ≠ sb := fun h => hne12 (by rw [h])
      have hsb : sb = !sa := by cases sa <;> cases sb <;> simp_all
      have h12 : G.Adj (F.edge a sa) (F.edge a sb) := hsb ▸ F.edge_adj_edge_same a sa
      have hv_in : F.v₀ ∈ G.neighborFinset (F.edge a sa) ∩ G.neighborFinset (F.edge a sb) :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (F.edge_adj a sa).symm,
          (SimpleGraph.mem_neighborFinset G _ _).mpr (F.edge_adj a sb).symm⟩
      have hw_in : w ∈ G.neighborFinset (F.edge a sa) ∩ G.neighborFinset (F.edge a sb) :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwa,
          (SimpleGraph.mem_neighborFinset G _ _).mpr hwb⟩
      exact hwv (Finset.card_le_one.mp (by rw [F.hG.srg.adj_common h12]) w hw_in F.v₀ hv_in)
    have hw_eq : w = zVert F a sa b sb := zVert_unique F hab sa sb hwv hwa hwb
    subst hw_eq
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, (mem_soBlock_iff F a b _).mpr ⟨sa, sb, rfl⟩⟩
    · refine ⟨b, a, hgt, (mem_soBlock_iff F b a _).mpr ⟨sb, sa, zVert_comm F hab sa sb⟩⟩
  · rintro ⟨a, b, hlt, hw⟩
    exact soBlock_subset_gamma2 F (ne_of_lt hlt) hw

lemma mem_pairBlock_iff (F : InvolutionFrame G t) (S : Finset (Fin 7)) (w : V) :
    w ∈ pairBlock F S ↔ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ w ∈ soBlock F a b := by
  simp only [pairBlock, ordPairsIn, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hlt⟩, hw⟩; exact ⟨a, ha, b, hb, ne_of_lt hlt, hw⟩
  · rintro ⟨a, ha, b, hb, hne, hw⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(a, b), ⟨⟨ha, hb⟩, hlt⟩, hw⟩
    · exact ⟨(b, a), ⟨⟨hb, ha⟩, hgt⟩, soBlock_comm F hne ▸ hw⟩

lemma mem_crossBlock_iff (F : InvolutionFrame G t) (S T : Finset (Fin 7)) (w : V) :
    w ∈ crossBlock F S T ↔ ∃ a ∈ S, ∃ b ∈ T, w ∈ soBlock F a b := by
  simp [crossBlock, Finset.mem_biUnion]

lemma gamma2_eq_pairBlock_univ (F : InvolutionFrame G t) :
    gamma2 G F.v₀ = pairBlock F Finset.univ := by
  ext w; rw [mem_gamma2_iff_soBlock, mem_pairBlock_iff]
  constructor
  · rintro ⟨a, b, hlt, hw⟩; exact ⟨a, Finset.mem_univ _, b, Finset.mem_univ _, ne_of_lt hlt, hw⟩
  · rintro ⟨a, _, b, _, hne, hw⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, b, hlt, hw⟩
    · exact ⟨b, a, hgt, soBlock_comm F hne ▸ hw⟩

lemma pairBlock_pairwiseDisjoint (F : InvolutionFrame G t) (S : Finset (Fin 7)) :
    (ordPairsIn S : Set (Fin 7 × Fin 7)).PairwiseDisjoint (fun p => soBlock F p.1 p.2) := by
  rintro ⟨a, b⟩ h1 ⟨c, d⟩ h2 hne
  have hab : a < b := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
  have hcd : c < d := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
  refine soBlock_disjoint F (ne_of_lt hab) (ne_of_lt hcd) ?_
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact hne rfl
  · exact absurd (lt_trans hab hcd) (lt_irrefl _)

lemma pairBlock_pair (F : InvolutionFrame G t) {a b : Fin 7} (hab : a ≠ b) :
    pairBlock F {a, b} = soBlock F a b := by
  ext w; rw [mem_pairBlock_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, hw⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hw
    · exact soBlock_comm F hxy ▸ hw
    · exact absurd rfl hxy
  · intro hw; exact ⟨a, by simp, b, by simp, hab, hw⟩

lemma zVert_deg_gamma2 (F : InvolutionFrame G t) {x : V} (hx : x ∈ gamma2 G F.v₀) :
    (G.neighborFinset x ∩ gamma2 G F.v₀).card = 12 := by
  simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
    SimpleGraph.mem_neighborFinset, true_and] at hx
  push Not at hx
  obtain ⟨hxv, hxna⟩ := hx
  have heq : G.neighborFinset x ∩ gamma2 G F.v₀ = G.neighborFinset x \ G.neighborFinset F.v₀ := by
    ext w
    simp only [gamma2, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      true_and, not_or]
    refine ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => ?_, h2⟩⟩
    exact hxna (h ▸ ((SimpleGraph.mem_neighborFinset G _ _).mp h1).symm)
  have hsp := Finset.card_sdiff_add_card_inter (G.neighborFinset x) (G.neighborFinset F.v₀)
  rw [heq]
  have hcn := F.hG.srg.nonadj_common hxv (fun h => hxna h.symm)
  have hd := F.hG.srg.deg x
  omega

/-- Master `Γ_2` subset partition for any `S : Finset (Fin 7)`:
`Γ_2 = pairBlock S ⊔ crossBlock S Sᶜ ⊔ pairBlock Sᶜ`. -/
lemma gamma2_split_subset (F : InvolutionFrame G t) (S : Finset (Fin 7)) :
    gamma2 G F.v₀ = pairBlock F S ∪ crossBlock F S Sᶜ ∪ pairBlock F Sᶜ ∧
    Disjoint (pairBlock F S) (crossBlock F S Sᶜ) ∧
    Disjoint (pairBlock F S) (pairBlock F Sᶜ) ∧
    Disjoint (crossBlock F S Sᶜ) (pairBlock F Sᶜ) := by
  have h12 : Disjoint (pairBlock F S) (crossBlock F S Sᶜ) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨a, ha, b, hb, hab, h1⟩ := (mem_pairBlock_iff F S w).mp hw1
    obtain ⟨c, hc, d, hd, h2⟩ := (mem_crossBlock_iff F S Sᶜ w).mp hw2
    have hdc : c ≠ d := fun h => (Finset.mem_compl.mp hd) (h ▸ hc)
    refine Finset.disjoint_left.mp (soBlock_disjoint F hab hdc ?_) h1 h2
    rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
    · exact (Finset.mem_compl.mp hd) hb
    · exact (Finset.mem_compl.mp hd) ha
  have h13 : Disjoint (pairBlock F S) (pairBlock F Sᶜ) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨a, ha, b, hb, hab, h1⟩ := (mem_pairBlock_iff F S w).mp hw1
    obtain ⟨c, hc, d, hd, hcd, h2⟩ := (mem_pairBlock_iff F Sᶜ w).mp hw2
    refine Finset.disjoint_left.mp (soBlock_disjoint F hab hcd ?_) h1 h2
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact (Finset.mem_compl.mp hc) ha
    · exact (Finset.mem_compl.mp hd) ha
  have h23 : Disjoint (crossBlock F S Sᶜ) (pairBlock F Sᶜ) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨a, ha, b, hb, h1⟩ := (mem_crossBlock_iff F S Sᶜ w).mp hw1
    obtain ⟨c, hc, d, hd, hcd, h2⟩ := (mem_pairBlock_iff F Sᶜ w).mp hw2
    have hab : a ≠ b := fun h => (Finset.mem_compl.mp hb) (h ▸ ha)
    refine Finset.disjoint_left.mp (soBlock_disjoint F hab hcd ?_) h1 h2
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact (Finset.mem_compl.mp hc) ha
    · exact (Finset.mem_compl.mp hd) ha
  refine ⟨?_, h12, h13, h23⟩
  ext w
  rw [mem_gamma2_iff_soBlock, Finset.mem_union, Finset.mem_union,
    mem_pairBlock_iff, mem_crossBlock_iff, mem_pairBlock_iff]
  constructor
  · rintro ⟨a, b, hlt, hw⟩
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · exact Or.inl (Or.inl ⟨a, ha, b, hb, ne_of_lt hlt, hw⟩)
    · exact Or.inl (Or.inr ⟨a, ha, b, Finset.mem_compl.mpr hb, hw⟩)
    · exact Or.inl (Or.inr ⟨b, hb, a, Finset.mem_compl.mpr ha,
        soBlock_comm F (ne_of_lt hlt) ▸ hw⟩)
    · exact Or.inr ⟨a, Finset.mem_compl.mpr ha, b, Finset.mem_compl.mpr hb, ne_of_lt hlt, hw⟩
  · rintro ((⟨a, _, b, _, hne, hw⟩ | ⟨a, ha, b, hb, hw⟩) | ⟨a, _, b, _, hne, hw⟩)
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨a, b, hlt, hw⟩
      · exact ⟨b, a, hgt, soBlock_comm F hne ▸ hw⟩
    · have hne : a ≠ b := fun h => (Finset.mem_compl.mp hb) (h ▸ ha)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨a, b, hlt, hw⟩
      · exact ⟨b, a, hgt, soBlock_comm F hne ▸ hw⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨a, b, hlt, hw⟩
      · exact ⟨b, a, hgt, soBlock_comm F hne ▸ hw⟩

/-- Exact rank-`1` linear `μ = 2` double-counting identity over `Γ_1(S)`:
for any `S ⊆ Fin 7` and any `x ∈ SO_{ij}` with `i ≠ j` and `i, j ∉ S`,
`2 * |N(x) ∩ pairBlock S| + |N(x) ∩ crossBlock S Sᶜ| = 4 * |S|`. -/
theorem gamma2_double_count_subset (F : InvolutionFrame G t)
    (S : Finset (Fin 7)) {i j : Fin 7} (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S)
    {x : V} (hx : x ∈ soBlock F i j) :
    2 * (G.neighborFinset x ∩ pairBlock F S).card +
      (G.neighborFinset x ∩ crossBlock F S Sᶜ).card = 4 * S.card := by
  obtain ⟨si, sj, rfl⟩ := (mem_soBlock_iff F i j x).mp hx
  let GS : Finset V := (S ×ˢ (Finset.univ : Finset Bool)).image (fun p => F.edge p.1 p.2)
  have hGS_inj : Function.Injective (fun p : Fin 7 × Bool => F.edge p.1 p.2) :=
    fun _ _ h => F.edge_inj h
  have hGS_card : GS.card = 2 * S.card := by
    rw [Finset.card_image_of_injective _ hGS_inj, Finset.card_product,
      Finset.card_univ, Fintype.card_bool, mul_comm]
  have hL : ∑ u ∈ GS,
      (G.neighborFinset u ∩ (G.neighborFinset (zVert F i si j sj) ∩ gamma2 G F.v₀)).card =
      4 * S.card := by
    have hterm : ∀ u ∈ GS,
        (G.neighborFinset u ∩ (G.neighborFinset (zVert F i si j sj) ∩ gamma2 G F.v₀)).card = 2 := by
      intro u hu
      obtain ⟨⟨c, sc⟩, hcs, rfl⟩ := Finset.mem_image.mp hu
      have hcS : c ∈ S := (Finset.mem_product.mp hcs).1
      have hci : c ≠ i := fun h => hi (h ▸ hcS)
      have hcj : c ≠ j := fun h => hj (h ▸ hcS)
      have hna : ¬ G.Adj (F.edge c sc) (zVert F i si j sj) := by
        rw [zVert_adj_edge_iff F hij]; simp [hci, hcj]
      have hzm := zVert_mem_gamma2 F hij si sj
      have hzm' : zVert F i si j sj ≠ F.v₀ ∧ ¬ G.Adj F.v₀ (zVert F i si j sj) := by
        simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset, true_and] at hzm
        push Not at hzm; exact hzm
      have hne : F.edge c sc ≠ zVert F i si j sj := fun h =>
        hzm'.2 (h ▸ F.edge_adj c sc)
      have heq : G.neighborFinset (F.edge c sc) ∩
          (G.neighborFinset (zVert F i si j sj) ∩ gamma2 G F.v₀) =
          G.neighborFinset (F.edge c sc) ∩ G.neighborFinset (zVert F i si j sj) := by
        refine Finset.Subset.antisymm (fun w hw => by
          rcases Finset.mem_inter.mp hw with ⟨h1, h2⟩
          exact Finset.mem_inter.mpr ⟨h1, (Finset.mem_inter.mp h2).1⟩) (fun w hw => ?_)
        rcases Finset.mem_inter.mp hw with ⟨h1, h2⟩
        refine Finset.mem_inter.mpr ⟨h1, Finset.mem_inter.mpr ⟨h2, ?_⟩⟩
        have hwx : G.Adj (zVert F i si j sj) w := (SimpleGraph.mem_neighborFinset G _ _).mp h2
        simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset, true_and, not_or]
        refine ⟨fun h => hzm'.2 (h ▸ hwx.symm), fun hvw => ?_⟩
        have hw_in : w ∈ G.neighborFinset (zVert F i si j sj) ∩ G.neighborFinset F.v₀ :=
          Finset.mem_inter.mpr ⟨h2, (SimpleGraph.mem_neighborFinset G _ _).mpr hvw⟩
        rw [zVert_neighbors_in_N0 F hij si sj] at hw_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | rfl
        · exact F.edge_not_adj_of_ne hci sc si ((SimpleGraph.mem_neighborFinset G _ _).mp h1)
        · exact F.edge_not_adj_of_ne hcj sc sj ((SimpleGraph.mem_neighborFinset G _ _).mp h1)
      rw [heq, F.hG.srg.nonadj_common hne hna]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hGS_card]; omega
  rw [← hL, disj_sum_inter_comm]
  obtain ⟨hsplit, h12, h13, h23⟩ := gamma2_split_subset F S
  set Nx := G.neighborFinset (zVert F i si j sj)
  have hinter_eq : Nx ∩ gamma2 G F.v₀ =
      (Nx ∩ pairBlock F S) ∪ (Nx ∩ crossBlock F S Sᶜ) ∪ (Nx ∩ pairBlock F Sᶜ) := by
    rw [hsplit, Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
  rw [hinter_eq,
    Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨h13.mono Finset.inter_subset_right Finset.inter_subset_right,
       h23.mono Finset.inter_subset_right Finset.inter_subset_right⟩),
    Finset.sum_union (h12.mono Finset.inter_subset_right Finset.inter_subset_right)]
  have hdeg_z : ∀ {a b : Fin 7} (hab : a ≠ b) (sa sb : Bool),
      (G.neighborFinset (zVert F a sa b sb) ∩ GS).card =
        (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) := by
    intro a b hab sa sb
    have heq : G.neighborFinset (zVert F a sa b sb) ∩ GS =
        ({F.edge a sa, F.edge b sb} : Finset V).filter (· ∈ GS) := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, huG⟩
        obtain ⟨⟨c, sc⟩, _, rfl⟩ := Finset.mem_image.mp huG
        have := (zVert_adj_edge_iff F hab sa sb sc).mp
          ((SimpleGraph.mem_neighborFinset G _ _).mp hu).symm
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl rfl, huG⟩
        · exact ⟨Or.inr rfl, huG⟩
      · rintro ⟨rfl | rfl, huG⟩
        · exact ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (zVert_spec F hab sa sb).2.1.symm, huG⟩
        · exact ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (zVert_spec F hab sa sb).2.2.symm, huG⟩
    have hmem_gs : ∀ c sc, F.edge c sc ∈ GS ↔ c ∈ S := fun c sc => by
      simp only [GS, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨fun ⟨⟨c', _⟩, hc', h⟩ => (Prod.mk.inj (F.edge_inj h)).1 ▸ hc',
        fun hc => ⟨(c, sc), hc, rfl⟩⟩
    rw [heq]
    have hne : F.edge a sa ≠ F.edge b sb := F.edge_ne_of_ne (fun h => hab (Prod.mk.inj h).1)
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
      simp [ha, hb, hmem_gs, Finset.filter_insert, Finset.filter_singleton, hne]
  have hs1 : ∑ w ∈ Nx ∩ pairBlock F S, (G.neighborFinset w ∩ GS).card =
      2 * (Nx ∩ pairBlock F S).card := by
    rw [Finset.sum_congr rfl fun w hw => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
    obtain ⟨a, ha, b, hb, hab, hso⟩ := (mem_pairBlock_iff F S w).mp (Finset.mem_inter.mp hw).2
    obtain ⟨sa, sb, rfl⟩ := (mem_soBlock_iff F a b w).mp hso
    simp [hdeg_z hab sa sb, ha, hb]
  have hs2 : ∑ w ∈ Nx ∩ crossBlock F S Sᶜ, (G.neighborFinset w ∩ GS).card =
      (Nx ∩ crossBlock F S Sᶜ).card := by
    rw [Finset.sum_congr rfl fun w hw => ?_, Finset.sum_const, smul_eq_mul, mul_one]
    obtain ⟨a, ha, b, hb, hso⟩ := (mem_crossBlock_iff F S Sᶜ w).mp (Finset.mem_inter.mp hw).2
    have hbn : b ∉ S := Finset.mem_compl.mp hb
    have hab : a ≠ b := fun h => hbn (h ▸ ha)
    obtain ⟨sa, sb, rfl⟩ := (mem_soBlock_iff F a b w).mp hso
    simp [hdeg_z hab sa sb, ha, hbn]
  have hs3 : ∑ w ∈ Nx ∩ pairBlock F Sᶜ, (G.neighborFinset w ∩ GS).card = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    obtain ⟨a, ha, b, hb, hab, hso⟩ := (mem_pairBlock_iff F Sᶜ w).mp (Finset.mem_inter.mp hw).2
    obtain ⟨sa, sb, rfl⟩ := (mem_soBlock_iff F a b w).mp hso
    simp [hdeg_z hab sa sb, Finset.mem_compl.mp ha, Finset.mem_compl.mp hb]
  rw [hs1, hs2, hs3, add_zero]

/-! ### Helper Lemmas on `IsQ2Pair` Internal `C_4` and Tightness -/

lemma isQ2Pair_c4_adj (F : InvolutionFrame G t) {i j : Fin 7} (hij : i ≠ j) (hq : IsQ2Pair F i j)
    {x : V} (hx : x ∈ sameOrbit F i j) {y : V} (hy : y ∈ oppOrbit F i j) :
    G.Adj x y := by
  obtain ⟨h1, h2⟩ := (isQ2Pair_iff_adj F hij).mp hq
  have hs_t : t (zVert F i false j false) = zVert F i true j true := zVert_t_apply F hij false false
  have ho_t : t (zVert F i false j true) = zVert F i true j false := zVert_t_apply F hij false true
  simp only [sameOrbit, Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [oppOrbit, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact h1
  · exact h2
  · rw [show zVert F i true j true = t (zVert F i false j false) from hs_t.symm,
      show zVert F i false j true = t (zVert F i true j false) by rw [← ho_t, F.ht2]]
    exact t.map_rel_iff.mpr h2
  · rw [show zVert F i true j true = t (zVert F i false j false) from hs_t.symm,
      show zVert F i true j false = t (zVert F i false j true) from ho_t.symm]
    exact t.map_rel_iff.mpr h1

lemma isQ2Pair_soBlock_deg_eq_two (F : InvolutionFrame G t)
    {i j : Fin 7} (hij : i ≠ j) (hq : IsQ2Pair F i j)
    {x : V} (hx : x ∈ soBlock F i j) :
    (G.neighborFinset x ∩ soBlock F i j).card = 2 := by
  have hs_n : ¬ G.Adj (zVert F i false j false) (zVert F i true j true) := by
    have ht : t (zVert F i false j false) = zVert F i true j true := zVert_t_apply F hij false false
    rw [← ht]; exact zVert_nadj_t F hij false false
  have ho_n : ¬ G.Adj (zVert F i false j true) (zVert F i true j false) := by
    have ht : t (zVert F i false j true) = zVert F i true j false := zVert_t_apply F hij false true
    rw [← ht]; exact zVert_nadj_t F hij false true
  have hs_ne : zVert F i false j false ≠ zVert F i true j true := by
    rw [ne_eq, zVert_eq_iff F hij hij]; simp
  have ho_ne : zVert F i false j true ≠ zVert F i true j false := by
    rw [ne_eq, zVert_eq_iff F hij hij]; simp [hij]
  rcases Finset.mem_union.mp hx with hxS | hxO
  · have heq : G.neighborFinset x ∩ soBlock F i j = oppOrbit F i j := by
      ext w; simp only [Finset.mem_inter, soBlock, Finset.mem_union]
      constructor
      · rintro ⟨hwx, hwS | hwO⟩
        · exfalso
          simp only [sameOrbit, Finset.mem_insert, Finset.mem_singleton] at hxS hwS
          rcases hxS with rfl | rfl <;> rcases hwS with rfl | rfl
          · exact G.loopless.irrefl _ ((SimpleGraph.mem_neighborFinset G _ _).mp hwx)
          · exact hs_n ((SimpleGraph.mem_neighborFinset G _ _).mp hwx)
          · exact hs_n ((SimpleGraph.mem_neighborFinset G _ _).mp hwx).symm
          · exact G.loopless.irrefl _ ((SimpleGraph.mem_neighborFinset G _ _).mp hwx)
        · exact hwO
      · intro hwO
        exact ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (isQ2Pair_c4_adj F hij hq hxS hwO),
          Or.inr hwO⟩
    rw [heq, oppOrbit, Finset.card_pair ho_ne]
  · have heq : G.neighborFinset x ∩ soBlock F i j = sameOrbit F i j := by
      ext w; simp only [Finset.mem_inter, soBlock, Finset.mem_union]
      constructor
      · rintro ⟨hwx, hwS | hwO⟩
        · exact hwS
        · exfalso
          simp only [oppOrbit, Finset.mem_insert, Finset.mem_singleton] at hxO hwO
          rcases hxO with rfl | rfl <;> rcases hwO with rfl | rfl
          · exact G.loopless.irrefl _ ((SimpleGraph.mem_neighborFinset G _ _).mp hwx)
          · exact ho_n ((SimpleGraph.mem_neighborFinset G _ _).mp hwx)
          · exact ho_n ((SimpleGraph.mem_neighborFinset G _ _).mp hwx).symm
          · exact G.loopless.irrefl _ ((SimpleGraph.mem_neighborFinset G _ _).mp hwx)
      · intro hwS
        exact ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (isQ2Pair_c4_adj F hij hq hwS hxO).symm,
          Or.inl hwS⟩
    rw [heq, sameOrbit, Finset.card_pair hs_ne]

private lemma isQ2Pair_tight_soBlock (F : InvolutionFrame G t)
    {i j a b : Fin 7} (hij : i ≠ j) (hab : a ≠ b) (sa sb : Bool)
    (hq : IsQ2Pair F i j) (hnot : zVert F a sa b sb ∉ soBlock F i j) :
    ((a = i ∨ a = j ∨ b = i ∨ b = j) →
      (G.neighborFinset (zVert F a sa b sb) ∩ soBlock F i j).card = 0) ∧
    ((a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j) →
      (G.neighborFinset (zVert F a sa b sb) ∩ soBlock F i j).card = 1) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact tight_subgraph_clause_soundness F hlt hab sa sb hq hnot
  · have hq' : IsQ2Pair F j i := isQ2Pair_symm F hij hq
    have hcomm := soBlock_comm F hij
    have hnot' : zVert F a sa b sb ∉ sameOrbit F j i ∪ oppOrbit F j i := by
      change zVert F a sa b sb ∉ soBlock F j i
      rwa [← hcomm]
    have h := tight_subgraph_clause_soundness F hgt hab sa sb hq' hnot'
    change ((a = i ∨ a = j ∨ b = i ∨ b = j) →
      (G.neighborFinset (zVert F a sa b sb) ∩ soBlock F i j).card = 0) ∧
      ((a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j) →
      (G.neighborFinset (zVert F a sa b sb) ∩ soBlock F i j).card = 1)
    rw [hcomm]
    exact ⟨fun hor => h.1 (by tauto), fun hand => h.2 (by tauto)⟩

lemma isQ2Pair_cross_empty (F : InvolutionFrame G t)
    {i j : Fin 7} (hij : i ≠ j) (hq : IsQ2Pair F i j)
    {x : V} (hx : x ∈ soBlock F i j) :
    G.neighborFinset x ∩ crossBlock F {i, j} ({i, j} : Finset (Fin 7))ᶜ = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
  rcases Finset.mem_inter.mp hu with ⟨hxu, huc⟩
  obtain ⟨a, ha, b, hb, huso⟩ := (mem_crossBlock_iff F _ _ u).mp huc
  have hbn : b ≠ i ∧ b ≠ j := by
    have := Finset.mem_compl.mp hb; simpa using this
  have hab : a ≠ b := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> [exact hbn.1.symm; exact hbn.2.symm]
  obtain ⟨sa, sb, rfl⟩ := (mem_soBlock_iff F a b u).mp huso
  have hnot : zVert F a sa b sb ∉ soBlock F i j := fun hm =>
    Finset.disjoint_left.mp (soBlock_disjoint F hab hij (by simp [hbn.1, hbn.2])) huso hm
  have hcard0 := (isQ2Pair_tight_soBlock F hij hab sa sb hq hnot).1 (by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha; tauto)
  have hemp : G.neighborFinset (zVert F a sa b sb) ∩ soBlock F i j = ∅ :=
    Finset.card_eq_zero.mp hcard0
  exact Finset.notMem_empty x (hemp ▸ Finset.mem_inter.mpr
    ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr ((SimpleGraph.mem_neighborFinset G _ _).mp hxu).symm,
      hx⟩)

lemma isQ2Pair_disj_soBlock_deg_one (F : InvolutionFrame G t)
    {i j a b : Fin 7} (hij : i ≠ j) (hab : a ≠ b) (hq : IsQ2Pair F i j)
    (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j)
    {u : V} (hu : u ∈ soBlock F a b) :
    (G.neighborFinset u ∩ soBlock F i j).card = 1 := by
  obtain ⟨sa, sb, rfl⟩ := (mem_soBlock_iff F a b u).mp hu
  have hnot : zVert F a sa b sb ∉ soBlock F i j := fun hm =>
    Finset.disjoint_left.mp (soBlock_disjoint F hab hij (by simp [hai, hbi])) hu hm
  exact (isQ2Pair_tight_soBlock F hij hab sa sb hq hnot).2 ⟨hai, haj, hbi, hbj⟩

/-! ### Section 2: Claim 1 (`4 K_2` Matching), Claim 2 (`μ = 2` Saturation), Claim 3 (Exact-`3` in `V_rem`) -/

/-- Remaining `3`-element index set `rem = Fin 7 \ {i, j, k, l}` for two disjoint pairs. -/
def remIdx (i j k l : Fin 7) : Finset (Fin 7) :=
  ({i, j, k, l} : Finset (Fin 7))ᶜ

/-- The `12`-vertex (`6`-orbit) block `V_rem` supported on `Fin 7 \ {i, j, k, l}`. -/
noncomputable def vRem (F : InvolutionFrame G t) (i j k l : Fin 7) : Finset V :=
  pairBlock F (remIdx i j k l)

/-- **Parity Boolean `same` for a disjoint pair of tight `L_2(3)`s `H_{ij}, H_{kl}`:**
`true` when `S_{ij}` matches `S_{kl}` (and `O_{ij}` matches `O_{kl}`), `false` when
`S_{ij}` matches `O_{kl}` (and `O_{ij}` matches `S_{kl}`). -/
noncomputable def disjSame (F : InvolutionFrame G t) (i j k l : Fin 7) : Bool :=
  decide (G.Adj (zVert F i false j false) (zVert F k false l false) ∨
    G.Adj (zVert F i false j false) (zVert F k true l true))

/-- Orbit-level matching characterization between two `4`-vertex blocks partitioned into
`t`-orbits `(A, B)` and `(C, D)` where every vertex has exact degree `1` in the opposite block. -/
private lemma four_k2_orbit_parity
    {va vb vc vd : V} (ht2 : ∀ w : V, t (t w) = w)
    (hab : va ≠ vb) (habt : va ≠ t vb) (hcd : vc ≠ vd) (hcdt : vc ≠ t vd)
    (hdegL : ∀ x ∈ ({va, t va, vb, t vb} : Finset V),
      (G.neighborFinset x ∩ ({vc, t vc, vd, t vd} : Finset V)).card = 1)
    (hdegR : ∀ y ∈ ({vc, t vc, vd, t vd} : Finset V),
      (G.neighborFinset y ∩ ({va, t va, vb, t vb} : Finset V)).card = 1)
    (hadj : G.Adj va vc ∨ G.Adj va (t vc)) :
    (∀ x ∈ ({va, t va} : Finset V), (G.neighborFinset x ∩ {vc, t vc}).card = 1 ∧
      ∀ y ∈ ({vd, t vd} : Finset V), ¬ G.Adj x y) ∧
    (∀ x ∈ ({vb, t vb} : Finset V), (G.neighborFinset x ∩ {vd, t vd}).card = 1 ∧
      ∀ y ∈ ({vc, t vc} : Finset V), ¬ G.Adj x y) ∧
    (∀ y ∈ ({vd, t vd} : Finset V), (G.neighborFinset y ∩ {vb, t vb}).card = 1) := by
  let L : Finset V := {va, t va, vb, t vb}
  let R : Finset V := {vc, t vc, vd, t vd}
  have huniqL : ∀ x ∈ L, ∀ y₁ ∈ R, ∀ y₂ ∈ R, G.Adj x y₁ → G.Adj x y₂ → y₁ = y₂ :=
    fun x hx y₁ hy₁ y₂ hy₂ h1 h2 =>
      Finset.card_le_one.mp (by rw [hdegL x hx])
        y₁ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h1, hy₁⟩)
        y₂ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h2, hy₂⟩)
  have huniqR : ∀ y ∈ R, ∀ x₁ ∈ L, ∀ x₂ ∈ L, G.Adj x₁ y → G.Adj x₂ y → x₁ = x₂ :=
    fun y hy x₁ hx₁ x₂ hx₂ h1 h2 =>
      Finset.card_le_one.mp (by rw [hdegR y hy])
        x₁ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h1.symm, hx₁⟩)
        x₂ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h2.symm, hx₂⟩)
  have htab : t va ≠ vb := fun h => habt (by rw [← ht2 va, h])
  have htabt : t va ≠ t vb := fun h => hab (t.injective h)
  have htcd : t vc ≠ vd := fun h => hcdt (by rw [← ht2 vc, h])
  have htcdt : t vc ≠ t vd := fun h => hcd (t.injective h)
  have hA_eq : ∀ u₁ u₂ : V, u₁ ∈ ({vc, t vc} : Finset V) → u₂ ∈ ({vc, t vc} : Finset V) →
      G.Adj va u₁ → G.Adj (t va) u₂ →
      ∀ x ∈ ({va, t va} : Finset V), (G.neighborFinset x ∩ {vc, t vc}).card = 1 ∧
        ∀ y ∈ ({vd, t vd} : Finset V), ¬ G.Adj x y := by
    intro u₁ u₂ hu₁ hu₂ ha₁ ha₂ x hx
    have hstep : ∀ x' ∈ L, ∀ u ∈ ({vc, t vc} : Finset V), G.Adj x' u →
        (G.neighborFinset x' ∩ {vc, t vc}).card = 1 ∧
          ∀ y ∈ ({vd, t vd} : Finset V), ¬ G.Adj x' y := by
      intro x' hx' u hu hxu
      have huR : u ∈ R := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with h | h <;> simp [R, h]
      refine ⟨?_, fun y hy hxy => ?_⟩
      · refine Finset.card_eq_one.mpr ⟨u, ?_⟩
        ext w; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun ⟨hwx, hwc⟩ => huniqL x' hx' w
          (by simp only [Finset.mem_insert, Finset.mem_singleton] at hwc
              rcases hwc with h | h <;> simp [R, h])
          u huR ((SimpleGraph.mem_neighborFinset G _ _).mp hwx) hxu,
          fun h => h ▸ ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxu, hu⟩⟩
      · have hyR : y ∈ R := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with h | h <;> simp [R, h]
        have heq := huniqL x' hx' u huR y hyR hxu hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hy
        rcases hu with rfl | rfl <;> rcases hy with rfl | rfl <;> contradiction
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · rw [h]; exact hstep va (by simp [L]) u₁ hu₁ ha₁
    · rw [h]; exact hstep (t va) (by simp [L]) u₂ hu₂ ha₂
  have hA : (∀ x ∈ ({va, t va} : Finset V), (G.neighborFinset x ∩ {vc, t vc}).card = 1 ∧
        ∀ y ∈ ({vd, t vd} : Finset V), ¬ G.Adj x y) ∧
      (∀ x ∈ ({vb, t vb} : Finset V), ∀ y ∈ ({vc, t vc} : Finset V), ¬ G.Adj x y) := by
    have hkill : ∀ y ∈ ({vc, t vc} : Finset V), (∃ x ∈ ({va, t va} : Finset V), G.Adj x y) →
        ∀ z ∈ ({vb, t vb} : Finset V), ¬ G.Adj z y := by
      rintro y hy ⟨x, hx, hxy⟩ z hz hzy
      have hyR : y ∈ R := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with h | h <;> simp [R, h]
      have hxL : x ∈ L := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h <;> simp [L, h]
      have hzL : z ∈ L := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h <;> simp [L, h]
      have heq := huniqR y hyR x hxL z hzL hxy hzy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hz
      rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;> contradiction
    rcases hadj with h | h
    · have h' : G.Adj (t va) (t vc) := t.map_rel_iff.mpr h
      refine ⟨hA_eq vc (t vc) (by simp) (by simp) h h', fun z hz y hy => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy' | hy'
      · rw [hy']; exact hkill vc (by simp) ⟨va, by simp, h⟩ z hz
      · rw [hy']; exact hkill (t vc) (by simp) ⟨t va, by simp, h'⟩ z hz
    · have h' : G.Adj (t va) vc := by rw [← ht2 vc]; exact t.map_rel_iff.mpr h
      refine ⟨hA_eq (t vc) vc (by simp) (by simp) h h', fun z hz y hy => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hy' | hy'
      · rw [hy']; exact hkill vc (by simp) ⟨t va, by simp, h'⟩ z hz
      · rw [hy']; exact hkill (t vc) (by simp) ⟨va, by simp, h⟩ z hz
  refine ⟨hA.1, fun x hx => ⟨?_, hA.2 x hx⟩, fun y hy => ?_⟩
  · have hxL : x ∈ L := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h <;> simp [L, h]
    have heq : G.neighborFinset x ∩ {vd, t vd} = G.neighborFinset x ∩ R := by
      ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, R]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by tauto⟩, fun ⟨h1, h2⟩ => ⟨h1, by
        rcases h2 with rfl | rfl | rfl | rfl
        · exact absurd ((SimpleGraph.mem_neighborFinset G _ _).mp h1) (hA.2 x hx w (by simp))
        · exact absurd ((SimpleGraph.mem_neighborFinset G _ _).mp h1) (hA.2 x hx (t vc) (by simp))
        · exact Or.inl rfl
        · exact Or.inr rfl⟩⟩
    rw [heq, hdegL x hxL]
  · have hyR : y ∈ R := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with h | h <;> simp [R, h]
    have heq : G.neighborFinset y ∩ {vb, t vb} = G.neighborFinset y ∩ L := by
      ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, L]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by tauto⟩, fun ⟨h1, h2⟩ => ⟨h1, by
        rcases h2 with rfl | rfl | rfl | rfl
        · exact absurd ((SimpleGraph.mem_neighborFinset G _ _).mp h1).symm
            ((hA.1 w (by simp)).2 y hy)
        · exact absurd ((SimpleGraph.mem_neighborFinset G _ _).mp h1).symm
            ((hA.1 (t va) (by simp)).2 y hy)
        · exact Or.inl rfl
        · exact Or.inr rfl⟩⟩
    rw [heq, hdegR y hyR]

private lemma four_k2_sat_mu (hG : IsConway99 G) {U : Finset V} {x y b c : V}
    (hxy : x ≠ y) (hna : ¬ G.Adj x y) (hbc : b ≠ c)
    (hb : b ∈ U ∧ G.Adj x b ∧ G.Adj b y)
    (hc : c ∈ U ∧ G.Adj x c ∧ G.Adj c y) :
    (G.neighborFinset x ∩ G.neighborFinset y ∩ U).card = 2 ∧
    ∀ z : V, z ∉ U → ¬ (G.Adj x z ∧ G.Adj y z) := by
  have hsub : ({b, c} : Finset V) ⊆ G.neighborFinset x ∩ G.neighborFinset y ∩ U := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hb.2.1,
         (SimpleGraph.mem_neighborFinset G _ _).mpr hb.2.2.symm⟩, hb.1⟩
    · exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hc.2.1,
         (SimpleGraph.mem_neighborFinset G _ _).mpr hc.2.2.symm⟩, hc.1⟩
  have h2 := hG.srg.nonadj_common hxy hna
  have hle : (G.neighborFinset x ∩ G.neighborFinset y ∩ U).card ≤ 2 :=
    h2 ▸ Finset.card_le_card Finset.inter_subset_left
  have hge : 2 ≤ (G.neighborFinset x ∩ G.neighborFinset y ∩ U).card :=
    Finset.card_pair hbc ▸ Finset.card_le_card hsub
  have heq : G.neighborFinset x ∩ G.neighborFinset y ∩ U = G.neighborFinset x ∩ G.neighborFinset y :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  refine ⟨by omega, fun z hz ⟨hxz, hyz⟩ => hz ?_⟩
  have hm : z ∈ G.neighborFinset x ∩ G.neighborFinset y :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxz,
      (SimpleGraph.mem_neighborFinset G _ _).mpr hyz⟩
  rw [← heq] at hm; exact (Finset.mem_inter.mp hm).2

/-- **Claim 1 (`4 K_2` perfect matching governed by `same`) and Claim 2 (`μ = 2` saturation on
`V \ (SO₁ ∪ SO₂)`):**
For pairwise distinct `i, j, k, l : Fin 7` with `IsQ2Pair F i j` and `IsQ2Pair F k l`, set
`same = disjSame F i j k l`.
1. Every vertex of `SO_{ij}` has exact `1` neighbor in `SO_{kl}` and vice versa (`4 K_2` matching).
2. If `same = true`, `S_{ij}` matches `S_{kl}` and `O_{ij}` matches `O_{kl}` (no `(S_{ij}, O_{kl})`
   or `(O_{ij}, S_{kl})` edges), and every cross-pair `(x, y)` in `(S_{ij} × O_{kl}) ∪ (O_{ij} × S_{kl})`
   has exact `2` common neighbors inside `SO_{ij} ∪ SO_{kl}`, hence `0` common neighbors outside
   (in particular in `V_rem`).
3. If `same = false`, `S_{ij}` matches `O_{kl}` and `O_{ij}` matches `S_{kl}`, and every cross-pair
   `(x, y)` in `(S_{ij} × S_{kl}) ∪ (O_{ij} × O_{kl})` has exact `2` common neighbors inside
   `SO_{ij} ∪ SO_{kl}`, hence `0` common neighbors outside (in particular in `V_rem`). -/
theorem disj_l23_matching_and_mu_saturation (F : InvolutionFrame G t)
    {i j k l : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hq₁ : IsQ2Pair F i j) (hq₂ : IsQ2Pair F k l) :
    let S1 := sameOrbit F i j
    let O1 := oppOrbit F i j
    let S2 := sameOrbit F k l
    let O2 := oppOrbit F k l
    let U := soBlock F i j ∪ soBlock F k l
    let same := disjSame F i j k l
    (∀ x ∈ soBlock F i j, (G.neighborFinset x ∩ soBlock F k l).card = 1) ∧
    (∀ y ∈ soBlock F k l, (G.neighborFinset y ∩ soBlock F i j).card = 1) ∧
    (same = true →
      (∀ x ∈ S1, (G.neighborFinset x ∩ S2).card = 1 ∧ ∀ y ∈ O2, ¬ G.Adj x y) ∧
      (∀ x ∈ O1, (G.neighborFinset x ∩ O2).card = 1 ∧ ∀ y ∈ S2, ¬ G.Adj x y) ∧
      (∀ x ∈ S1, ∀ y ∈ O2, (G.neighborFinset x ∩ G.neighborFinset y ∩ U).card = 2 ∧
        ∀ z ∉ U, ¬ (G.Adj x z ∧ G.Adj y z)) ∧
      (∀ x ∈ O1, ∀ y ∈ S2, (G.neighborFinset x ∩ G.neighborFinset y ∩ U).card = 2 ∧
        ∀ z ∉ U, ¬ (G.Adj x z ∧ G.Adj y z))) ∧
    (same = false →
      (∀ x ∈ S1, (G.neighborFinset x ∩ O2).card = 1 ∧ ∀ y ∈ S2, ¬ G.Adj x y) ∧
      (∀ x ∈ O1, (G.neighborFinset x ∩ S2).card = 1 ∧ ∀ y ∈ O2, ¬ G.Adj x y) ∧
      (∀ x ∈ S1, ∀ y ∈ S2, (G.neighborFinset x ∩ G.neighborFinset y ∩ U).card = 2 ∧
        ∀ z ∉ U, ¬ (G.Adj x z ∧ G.Adj y z)) ∧
      (∀ x ∈ O1, ∀ y ∈ O2, (G.neighborFinset x ∩ G.neighborFinset y ∩ U).card = 2 ∧
        ∀ z ∉ U, ¬ (G.Adj x z ∧ G.Adj y z))) := by
  intro S1 O1 S2 O2 U same
  set s1L := zVert F i false j false
  set o1L := zVert F i false j true
  set s2L := zVert F k false l false
  set o2L := zVert F k false l true
  have hs1_t : t s1L = zVert F i true j true := zVert_t_apply F hij false false
  have ho1_t : t o1L = zVert F i true j false := zVert_t_apply F hij false true
  have hs2_t : t s2L = zVert F k true l true := zVert_t_apply F hkl false false
  have ho2_t : t o2L = zVert F k true l false := zVert_t_apply F hkl false true
  have hS1_eq : S1 = {s1L, t s1L} := by simp [S1, sameOrbit, s1L, hs1_t]
  have hO1_eq : O1 = {o1L, t o1L} := by simp [O1, oppOrbit, o1L, ho1_t]
  have hS2_eq : S2 = {s2L, t s2L} := by simp [S2, sameOrbit, s2L, hs2_t]
  have hO2_eq : O2 = {o2L, t o2L} := by simp [O2, oppOrbit, o2L, ho2_t]
  have hL_eq : soBlock F i j = {s1L, t s1L, o1L, t o1L} := by
    ext w; change w ∈ S1 ∪ O1 ↔ _; rw [hS1_eq, hO1_eq]; simp; tauto
  have hR_eq : soBlock F k l = {s2L, t s2L, o2L, t o2L} := by
    ext w; change w ∈ S2 ∪ O2 ↔ _; rw [hS2_eq, hO2_eq]; simp; tauto
  have hR_eq' : soBlock F k l = {o2L, t o2L, s2L, t s2L} := by
    rw [hR_eq]; ext w; simp; tauto
  have hdeg1 : ∀ x ∈ soBlock F i j, (G.neighborFinset x ∩ soBlock F k l).card = 1 :=
    fun _ hx => isQ2Pair_disj_soBlock_deg_one F hkl hij hq₂ hik hil hjk hjl hx
  have hdeg2 : ∀ y ∈ soBlock F k l, (G.neighborFinset y ∩ soBlock F i j).card = 1 :=
    fun _ hy => isQ2Pair_disj_soBlock_deg_one F hij hkl hq₁ hik.symm hjk.symm hil.symm hjl.symm hy
  have hdisj12 : Disjoint (soBlock F i j) (soBlock F k l) :=
    soBlock_disjoint F hij hkl (by simp [hik, hil])
  have hne_z1 : s1L ≠ o1L ∧ s1L ≠ t o1L ∧ s1L ≠ t s1L ∧ o1L ≠ t o1L := by
    simp [s1L, o1L, hs1_t, ho1_t, zVert_eq_iff F hij hij, hij]
  have hne_z2 : s2L ≠ o2L ∧ s2L ≠ t o2L ∧ s2L ≠ t s2L ∧ o2L ≠ t o2L := by
    simp [s2L, o2L, hs2_t, ho2_t, zVert_eq_iff F hkl hkl, hkl]
  have hne_z2' : o2L ≠ s2L ∧ o2L ≠ t s2L := by
    simp [s2L, o2L, hs2_t, zVert_eq_iff F hkl hkl, hkl]
  have hdegS_to_R : ∀ y ∈ S2, (G.neighborFinset y ∩ soBlock F i j).card = 1 :=
    fun y hy => hdeg2 y (Finset.mem_union_left _ hy)
  refine ⟨hdeg1, hdeg2, ?_, ?_⟩
  · intro hsame
    have hadj : G.Adj s1L s2L ∨ G.Adj s1L (t s2L) := by
      rw [hs2_t]; exact of_decide_eq_true hsame
    have hpar := four_k2_orbit_parity F.ht2 hne_z1.1 hne_z1.2.1 hne_z2.1 hne_z2.2.1
      (hL_eq ▸ hR_eq ▸ hdeg1) (hR_eq ▸ hL_eq ▸ hdeg2) hadj
    rw [← hS1_eq, ← hO1_eq, ← hS2_eq, ← hO2_eq] at hpar
    have hS2_in_S1 : ∀ y ∈ S2, (G.neighborFinset y ∩ S1).card = 1 := fun y hy => by
      have heq : G.neighborFinset y ∩ S1 = G.neighborFinset y ∩ soBlock F i j := by
        ext w; simp only [Finset.mem_inter, soBlock, Finset.mem_union]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Or.inl h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.elim id fun hwO =>
          absurd ((SimpleGraph.mem_neighborFinset G _ _).mp h1).symm ((hpar.2.1 w hwO).2 y hy)⟩⟩
      rw [heq, hdegS_to_R y hy]
    refine ⟨hpar.1, hpar.2.1, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
    · obtain ⟨c, hc⟩ := Finset.card_pos.mp
        (by rw [(hpar.1 x hx).1]; decide : 0 < (G.neighborFinset x ∩ S2).card)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp
        (by rw [hpar.2.2 y hy]; decide : 0 < (G.neighborFinset y ∩ O1).card)
      have hx1 : x ∈ soBlock F i j := Finset.mem_union_left _ hx
      have hy2 : y ∈ soBlock F k l := Finset.mem_union_right _ hy
      have hb1 : b ∈ soBlock F i j := Finset.mem_union_right _ (Finset.mem_inter.mp hb).2
      have hc2 : c ∈ soBlock F k l := Finset.mem_union_left _ (Finset.mem_inter.mp hc).2
      exact four_k2_sat_mu F.hG (by rintro rfl; exact Finset.disjoint_left.mp hdisj12 hx1 hy2)
        ((hpar.1 x hx).2 y hy) (by rintro rfl; exact Finset.disjoint_left.mp hdisj12 hb1 hc2)
        ⟨Finset.mem_union_left _ hb1, isQ2Pair_c4_adj F hij hq₁ hx (Finset.mem_inter.mp hb).2,
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hb).1).symm⟩
        ⟨Finset.mem_union_right _ hc2,
          (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hc).1,
          isQ2Pair_c4_adj F hkl hq₂ (Finset.mem_inter.mp hc).2 hy⟩
    · obtain ⟨c, hc⟩ := Finset.card_pos.mp
        (by rw [(hpar.2.1 x hx).1]; decide : 0 < (G.neighborFinset x ∩ O2).card)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp
        (by rw [hS2_in_S1 y hy]; decide : 0 < (G.neighborFinset y ∩ S1).card)
      have hx1 : x ∈ soBlock F i j := Finset.mem_union_right _ hx
      have hy2 : y ∈ soBlock F k l := Finset.mem_union_left _ hy
      have hb1 : b ∈ soBlock F i j := Finset.mem_union_left _ (Finset.mem_inter.mp hb).2
      have hc2 : c ∈ soBlock F k l := Finset.mem_union_right _ (Finset.mem_inter.mp hc).2
      exact four_k2_sat_mu F.hG (by rintro rfl; exact Finset.disjoint_left.mp hdisj12 hx1 hy2)
        ((hpar.2.1 x hx).2 y hy) (by rintro rfl; exact Finset.disjoint_left.mp hdisj12 hb1 hc2)
        ⟨Finset.mem_union_left _ hb1,
          (isQ2Pair_c4_adj F hij hq₁ (Finset.mem_inter.mp hb).2 hx).symm,
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hb).1).symm⟩
        ⟨Finset.mem_union_right _ hc2,
          (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hc).1,
          (isQ2Pair_c4_adj F hkl hq₂ hy (Finset.mem_inter.mp hc).2).symm⟩
  · intro hsame
    have hns : ¬ (G.Adj s1L s2L ∨ G.Adj s1L (t s2L)) := by
      rw [hs2_t]; exact of_decide_eq_false hsame
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by
      rw [hdeg1 s1L (by rw [hL_eq]; simp)]; decide :
        0 < (G.neighborFinset s1L ∩ soBlock F k l).card)
    have hadj : G.Adj s1L o2L ∨ G.Adj s1L (t o2L) := by
      rcases Finset.mem_inter.mp hw with ⟨hsw, hwr⟩
      rw [hR_eq] at hwr; simp only [Finset.mem_insert, Finset.mem_singleton] at hwr
      have h' := (SimpleGraph.mem_neighborFinset G _ _).mp hsw
      rcases hwr with rfl | rfl | rfl | rfl
      · exact absurd (Or.inl h') hns
      · exact absurd (Or.inr h') hns
      · exact Or.inl h'
      · exact Or.inr h'
    have hpar := four_k2_orbit_parity F.ht2 hne_z1.1 hne_z1.2.1 hne_z2'.1 hne_z2'.2
      (hL_eq ▸ hR_eq' ▸ hdeg1) (hR_eq' ▸ hL_eq ▸ hdeg2) hadj
    rw [← hS1_eq, ← hO1_eq, ← hS2_eq, ← hO2_eq] at hpar
    have hO2_in_S1 : ∀ y ∈ O2, (G.neighborFinset y ∩ S1).card = 1 := fun y hy => by
      have heq : G.neighborFinset y ∩ S1 = G.neighborFinset y ∩ soBlock F i j := by
        ext w; simp only [Finset.mem_inter, soBlock, Finset.mem_union]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Or.inl h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.elim id fun hwO =>
          absurd ((SimpleGraph.mem_neighborFinset G _ _).mp h1).symm ((hpar.2.1 w hwO).2 y hy)⟩⟩
      rw [heq, hdeg2 y (Finset.mem_union_right _ hy)]
    refine ⟨hpar.1, hpar.2.1, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
    · obtain ⟨c, hc⟩ := Finset.card_pos.mp
        (by rw [(hpar.1 x hx).1]; decide : 0 < (G.neighborFinset x ∩ O2).card)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp
        (by rw [hpar.2.2 y hy]; decide : 0 < (G.neighborFinset y ∩ O1).card)
      have hx1 : x ∈ soBlock F i j := Finset.mem_union_left _ hx
      have hy2 : y ∈ soBlock F k l := Finset.mem_union_left _ hy
      have hb1 : b ∈ soBlock F i j := Finset.mem_union_right _ (Finset.mem_inter.mp hb).2
      have hc2 : c ∈ soBlock F k l := Finset.mem_union_right _ (Finset.mem_inter.mp hc).2
      exact four_k2_sat_mu F.hG (by rintro rfl; exact Finset.disjoint_left.mp hdisj12 hx1 hy2)
        ((hpar.1 x hx).2 y hy) (by rintro rfl; exact Finset.disjoint_left.mp hdisj12 hb1 hc2)
        ⟨Finset.mem_union_left _ hb1, isQ2Pair_c4_adj F hij hq₁ hx (Finset.mem_inter.mp hb).2,
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hb).1).symm⟩
        ⟨Finset.mem_union_right _ hc2,
          (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hc).1,
          (isQ2Pair_c4_adj F hkl hq₂ hy (Finset.mem_inter.mp hc).2).symm⟩
    · obtain ⟨c, hc⟩ := Finset.card_pos.mp
        (by rw [(hpar.2.1 x hx).1]; decide : 0 < (G.neighborFinset x ∩ S2).card)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp
        (by rw [hO2_in_S1 y hy]; decide : 0 < (G.neighborFinset y ∩ S1).card)
      have hx1 : x ∈ soBlock F i j := Finset.mem_union_right _ hx
      have hy2 : y ∈ soBlock F k l := Finset.mem_union_right _ hy
      have hb1 : b ∈ soBlock F i j := Finset.mem_union_left _ (Finset.mem_inter.mp hb).2
      have hc2 : c ∈ soBlock F k l := Finset.mem_union_left _ (Finset.mem_inter.mp hc).2
      exact four_k2_sat_mu F.hG (by rintro rfl; exact Finset.disjoint_left.mp hdisj12 hx1 hy2)
        ((hpar.2.1 x hx).2 y hy) (by rintro rfl; exact Finset.disjoint_left.mp hdisj12 hb1 hc2)
        ⟨Finset.mem_union_left _ hb1,
          (isQ2Pair_c4_adj F hij hq₁ (Finset.mem_inter.mp hb).2 hx).symm,
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hb).1).symm⟩
        ⟨Finset.mem_union_right _ hc2,
          (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hc).1,
          isQ2Pair_c4_adj F hkl hq₂ (Finset.mem_inter.mp hc).2 hy⟩

/-- Exact SAT-clause parity equivalences for `same = disjSame F i j k l`. -/
theorem disjSame_iff (F : InvolutionFrame G t) {i j k l : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hq₁ : IsQ2Pair F i j) (hq₂ : IsQ2Pair F k l) :
    let same := disjSame F i j k l
    (same = true ↔ (G.Adj (zVert F i false j false) (zVert F k false l false) ∨
      G.Adj (zVert F i false j false) (zVert F k true l true))) ∧
    (same = true ↔ (G.Adj (zVert F i false j true) (zVert F k false l true) ∨
      G.Adj (zVert F i false j true) (zVert F k true l false))) ∧
    (same = false ↔ (G.Adj (zVert F i false j false) (zVert F k false l true) ∨
      G.Adj (zVert F i false j false) (zVert F k true l false))) ∧
    (same = false ↔ (G.Adj (zVert F i false j true) (zVert F k false l false) ∨
      G.Adj (zVert F i false j true) (zVert F k true l true))) := by
  have hm := disj_l23_matching_and_mu_saturation F hij hik hil hjk hjl hkl hq₁ hq₂
  have hmem_s1 : zVert F i false j false ∈ sameOrbit F i j := by simp [sameOrbit]
  have hmem_o1 : zVert F i false j true ∈ oppOrbit F i j := by simp [oppOrbit]
  cases hs : disjSame F i j k l
  · obtain ⟨hs1o, ho1s, _, _⟩ := hm.2.2.2 hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Bool.false_eq_true, false_iff, not_or]
      exact ⟨(hs1o _ hmem_s1).2 _ (by simp [sameOrbit]),
        (hs1o _ hmem_s1).2 _ (by simp [sameOrbit])⟩
    · simp only [Bool.false_eq_true, false_iff, not_or]
      exact ⟨(ho1s _ hmem_o1).2 _ (by simp [oppOrbit]),
        (ho1s _ hmem_o1).2 _ (by simp [oppOrbit])⟩
    · simp only [true_iff]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [(hs1o _ hmem_s1).1]; decide)
      rcases Finset.mem_inter.mp hw with ⟨h1, h2⟩
      simp only [oppOrbit, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      · exact Or.inl ((SimpleGraph.mem_neighborFinset G _ _).mp h1)
      · exact Or.inr ((SimpleGraph.mem_neighborFinset G _ _).mp h1)
    · simp only [true_iff]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [(ho1s _ hmem_o1).1]; decide)
      rcases Finset.mem_inter.mp hw with ⟨h1, h2⟩
      simp only [sameOrbit, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      · exact Or.inl ((SimpleGraph.mem_neighborFinset G _ _).mp h1)
      · exact Or.inr ((SimpleGraph.mem_neighborFinset G _ _).mp h1)
  · obtain ⟨hs1s, ho1o, _, _⟩ := hm.2.2.1 hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [true_iff]; exact of_decide_eq_true hs
    · simp only [true_iff]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [(ho1o _ hmem_o1).1]; decide)
      rcases Finset.mem_inter.mp hw with ⟨h1, h2⟩
      simp only [oppOrbit, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      · exact Or.inl ((SimpleGraph.mem_neighborFinset G _ _).mp h1)
      · exact Or.inr ((SimpleGraph.mem_neighborFinset G _ _).mp h1)
    · simp only [Bool.true_eq_false, false_iff, not_or]
      exact ⟨(hs1s _ hmem_s1).2 _ (by simp [oppOrbit]),
        (hs1s _ hmem_s1).2 _ (by simp [oppOrbit])⟩
    · simp only [Bool.true_eq_false, false_iff, not_or]
      exact ⟨(ho1o _ hmem_o1).2 _ (by simp [sameOrbit]),
        (ho1o _ hmem_o1).2 _ (by simp [sameOrbit])⟩

/-- Helper: partition of `Γ_2` around a disjoint pair `{i, j}` and a second subset `T`
with `R = ({i, j} ∪ T)ᶜ`:
`Γ_2 = SO_{ij} ⊔ cross({i, j}, {i, j}ᶜ) ⊔ pair(T) ⊔ cross(T, R) ⊔ pair(R)`. -/
private lemma deg_five_split (F : InvolutionFrame G t)
    {i j : Fin 7} (hij : i ≠ j) (hq : IsQ2Pair F i j)
    (T : Finset (Fin 7)) (hi : i ∉ T) (hj : j ∉ T)
    {x : V} (hx : x ∈ soBlock F i j) :
    (G.neighborFinset x ∩ pairBlock F T).card +
      (G.neighborFinset x ∩ crossBlock F T ({i, j} ∪ T)ᶜ).card +
      (G.neighborFinset x ∩ pairBlock F ({i, j} ∪ T)ᶜ).card = 10 ∧
    2 * (G.neighborFinset x ∩ pairBlock F T).card +
      (G.neighborFinset x ∩ crossBlock F T ({i, j} ∪ T)ᶜ).card = 4 * T.card := by
  let P : Finset (Fin 7) := {i, j}
  let R : Finset (Fin 7) := (P ∪ T)ᶜ
  set Nx := G.neighborFinset x
  have hcross_eq : Nx ∩ crossBlock F T Tᶜ = Nx ∩ crossBlock F T R := by
    ext w; simp only [Finset.mem_inter, mem_crossBlock_iff]
    constructor
    · rintro ⟨hwx, a, ha, b, hb, hso⟩
      refine ⟨hwx, a, ha, b, ?_, hso⟩
      by_cases hbP : b ∈ P
      · exfalso
        have hwc : w ∈ crossBlock F P Pᶜ := by
          have hab : a ≠ b := by
            rintro rfl
            simp only [P, Finset.mem_insert, Finset.mem_singleton] at hbP
            rcases hbP with rfl | rfl <;> contradiction
          rw [mem_crossBlock_iff]
          exact ⟨b, hbP, a, Finset.mem_compl.mpr (by
            simp only [P, Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl) <;> contradiction), soBlock_comm F hab ▸ hso⟩
        exact Finset.notMem_empty w (isQ2Pair_cross_empty F hij hq hx ▸
          Finset.mem_inter.mpr ⟨hwx, hwc⟩)
      · exact Finset.mem_compl.mpr fun h =>
          (Finset.mem_union.mp h).elim hbP (Finset.mem_compl.mp hb)
    · rintro ⟨hwx, a, ha, b, hb, hso⟩
      exact ⟨hwx, a, ha, b, Finset.mem_compl.mpr fun h =>
        Finset.mem_compl.mp hb (Finset.mem_union_right P h), hso⟩
  have hdc := gamma2_double_count_subset F T hij hi hj hx
  rw [hcross_eq] at hdc
  have htot := zVert_deg_gamma2 F (soBlock_subset_gamma2 F hij hx)
  obtain ⟨hspP, hP12, hP13, hP23⟩ := gamma2_split_subset F P
  have hPc_eq : pairBlock F Pᶜ = pairBlock F T ∪ crossBlock F T R ∪ pairBlock F R := by
    ext w
    simp only [Finset.mem_union, mem_pairBlock_iff, mem_crossBlock_iff]
    constructor
    · rintro ⟨a, ha, b, hb, hab, hso⟩
      have haP : a ∉ P := Finset.mem_compl.mp ha
      have hbP : b ∉ P := Finset.mem_compl.mp hb
      by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T
      · exact Or.inl (Or.inl ⟨a, haT, b, hbT, hab, hso⟩)
      · exact Or.inl (Or.inr ⟨a, haT, b, Finset.mem_compl.mpr (by simp [hbP, hbT]), hso⟩)
      · exact Or.inl (Or.inr ⟨b, hbT, a, Finset.mem_compl.mpr (by simp [haP, haT]),
          soBlock_comm F hab ▸ hso⟩)
      · exact Or.inr ⟨a, Finset.mem_compl.mpr (by simp [haP, haT]),
          b, Finset.mem_compl.mpr (by simp [hbP, hbT]), hab, hso⟩
    · rintro ((⟨a, ha, b, hb, hab, hso⟩ | ⟨a, ha, b, hb, hso⟩) | ⟨a, ha, b, hb, hab, hso⟩)
      · exact ⟨a, Finset.mem_compl.mpr (by
            simp only [P, Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl) <;> contradiction),
          b, Finset.mem_compl.mpr (by
            simp only [P, Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl) <;> contradiction), hab, hso⟩
      · have hb' := Finset.mem_compl.mp hb
        have haP : a ∉ P := by
          simp only [P, Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl) <;> contradiction
        exact ⟨a, Finset.mem_compl.mpr haP, b,
          Finset.mem_compl.mpr (fun h => hb' (Finset.mem_union_left T h)),
          fun h => hb' (Finset.mem_union_right P (h ▸ ha)), hso⟩
      · exact ⟨a, Finset.mem_compl.mpr (fun h => Finset.mem_compl.mp ha (Finset.mem_union_left T h)),
          b, Finset.mem_compl.mpr (fun h => Finset.mem_compl.mp hb (Finset.mem_union_left T h)),
          hab, hso⟩
  have hTR12 : Disjoint (pairBlock F T) (crossBlock F T R) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨a, ha, b, hb, hab, h1⟩ := (mem_pairBlock_iff F T w).mp hw1
    obtain ⟨c, hc, d, hd, h2⟩ := (mem_crossBlock_iff F T R w).mp hw2
    have hdn : d ∉ T := fun h => Finset.mem_compl.mp hd (Finset.mem_union_right P h)
    refine Finset.disjoint_left.mp (soBlock_disjoint F hab (by rintro rfl; exact hdn hc) ?_) h1 h2
    rintro (⟨_, rfl⟩ | ⟨rfl, _⟩) <;> contradiction
  have hTR13 : Disjoint (pairBlock F T) (pairBlock F R) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨a, ha, b, hb, hab, h1⟩ := (mem_pairBlock_iff F T w).mp hw1
    obtain ⟨c, hc, d, hd, hcd, h2⟩ := (mem_pairBlock_iff F R w).mp hw2
    have hcn : c ∉ T := fun h => Finset.mem_compl.mp hc (Finset.mem_union_right P h)
    have hdn : d ∉ T := fun h => Finset.mem_compl.mp hd (Finset.mem_union_right P h)
    refine Finset.disjoint_left.mp (soBlock_disjoint F hab hcd ?_) h1 h2
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction
  have hTR23 : Disjoint (crossBlock F T R) (pairBlock F R) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨a, ha, b, hb, h1⟩ := (mem_crossBlock_iff F T R w).mp hw1
    obtain ⟨c, hc, d, hd, hcd, h2⟩ := (mem_pairBlock_iff F R w).mp hw2
    have hbn : b ∉ T := fun h => Finset.mem_compl.mp hb (Finset.mem_union_right P h)
    have hcn : c ∉ T := fun h => Finset.mem_compl.mp hc (Finset.mem_union_right P h)
    have hdn : d ∉ T := fun h => Finset.mem_compl.mp hd (Finset.mem_union_right P h)
    refine Finset.disjoint_left.mp (soBlock_disjoint F (by rintro rfl; exact hbn ha) hcd ?_) h1 h2
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction
  have hcardP : (Nx ∩ gamma2 G F.v₀).card =
      (Nx ∩ pairBlock F P).card + (Nx ∩ crossBlock F P Pᶜ).card +
        (Nx ∩ pairBlock F Pᶜ).card := by
    rw [hspP, Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hP13.mono Finset.inter_subset_right Finset.inter_subset_right,
         hP23.mono Finset.inter_subset_right Finset.inter_subset_right⟩),
      Finset.card_union_of_disjoint (hP12.mono Finset.inter_subset_right Finset.inter_subset_right)]
  have hcardPc : (Nx ∩ pairBlock F Pᶜ).card =
      (Nx ∩ pairBlock F T).card + (Nx ∩ crossBlock F T R).card +
        (Nx ∩ pairBlock F R).card := by
    rw [hPc_eq, Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hTR13.mono Finset.inter_subset_right Finset.inter_subset_right,
         hTR23.mono Finset.inter_subset_right Finset.inter_subset_right⟩),
      Finset.card_union_of_disjoint (hTR12.mono Finset.inter_subset_right Finset.inter_subset_right)]
  have h1 : (Nx ∩ pairBlock F P).card = 2 := by
    rw [show pairBlock F P = soBlock F i j from pairBlock_pair F hij]
    exact isQ2Pair_soBlock_deg_eq_two F hij hq hx
  have h2 : (Nx ∩ crossBlock F P Pᶜ).card = 0 := by
    rw [show Nx ∩ crossBlock F P Pᶜ = ∅ from isQ2Pair_cross_empty F hij hq hx]
    exact Finset.card_empty
  refine ⟨?_, hdc⟩
  change (Nx ∩ gamma2 G F.v₀).card = 12 at htot
  change (Nx ∩ pairBlock F T).card + (Nx ∩ crossBlock F T R).card +
    (Nx ∩ pairBlock F R).card = 10
  omega

/-- **Claim 3 (exact-`3` split in `V_rem`):**
For pairwise distinct `i, j, k, l : Fin 7` with `IsQ2Pair F i j` and `IsQ2Pair F k l`, every
`x ∈ S_{ij} ∪ O_{ij} ∪ S_{kl} ∪ O_{kl}` has exact `3` neighbors in `V_rem` (the `12`-vertex
block on `Fin 7 \ {i, j, k, l}`). -/
theorem disj_l23_vRem_deg_eq_three (F : InvolutionFrame G t) {i j k l : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hq₁ : IsQ2Pair F i j) (hq₂ : IsQ2Pair F k l)
    {x : V} (hx : x ∈ soBlock F i j ∪ soBlock F k l) :
    (G.neighborFinset x ∩ vRem F i j k l).card = 3 := by
  have hside : ∀ {a b c d : Fin 7}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      IsQ2Pair F a b → IsQ2Pair F c d →
      ∀ {y : V}, y ∈ soBlock F a b →
        (G.neighborFinset y ∩ pairBlock F ({a, b, c, d} : Finset (Fin 7))ᶜ).card = 3 := by
    intro a b c d hab hac had hbc hbd hcd hqab hqcd y hy
    obtain ⟨hsum, hdc⟩ := deg_five_split F hab hqab {c, d} (by simp [hac, had])
      (by simp [hbc, hbd]) hy
    rw [pairBlock_pair F hcd,
      isQ2Pair_disj_soBlock_deg_one F hcd hab hqcd hac had hbc hbd hy] at hsum hdc
    rw [Finset.card_pair hcd] at hdc
    have hu : (({a, b} : Finset (Fin 7)) ∪ {c, d}) = {a, b, c, d} := by ext z; simp; tauto
    rw [hu] at hsum hdc; omega
  rcases Finset.mem_union.mp hx with hx1 | hx2
  · exact hside hij hik hil hjk hjl hkl hq₁ hq₂ hx1
  · have h := hside hkl hik.symm hjk.symm hil.symm hjl.symm hij hq₂ hq₁ hx2
    have hu : ({k, l, i, j} : Finset (Fin 7)) = {i, j, k, l} := by ext z; simp; tauto
    simpa [vRem, remIdx, hu] using h

/-- **Orbit-level `V_rem` disjointness & exact `6`-vertex union:**
Under the hypotheses of Claims 1–3, every forbidden cross-pair `(x, y)` has disjoint `3`-element
neighborhoods in `V_rem`, so `|(N(x) ∪ N(y)) ∩ V_rem| = 6` (half of the `12`-vertex `V_rem`). -/
theorem disj_l23_vRem_forbidden_union_six (F : InvolutionFrame G t) {i j k l : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hq₁ : IsQ2Pair F i j) (hq₂ : IsQ2Pair F k l)
    {x y : V} (hx : x ∈ soBlock F i j) (hy : y ∈ soBlock F k l)
    (hforb : (disjSame F i j k l = true ∧
        ((x ∈ sameOrbit F i j ∧ y ∈ oppOrbit F k l) ∨
         (x ∈ oppOrbit F i j ∧ y ∈ sameOrbit F k l))) ∨
      (disjSame F i j k l = false ∧
        ((x ∈ sameOrbit F i j ∧ y ∈ sameOrbit F k l) ∨
         (x ∈ oppOrbit F i j ∧ y ∈ oppOrbit F k l)))) :
    Disjoint (G.neighborFinset x ∩ vRem F i j k l)
      (G.neighborFinset y ∩ vRem F i j k l) ∧
    ((G.neighborFinset x ∪ G.neighborFinset y) ∩ vRem F i j k l).card = 6 := by
  have hm := disj_l23_matching_and_mu_saturation F hij hik hil hjk hjl hkl hq₁ hq₂
  have hdx := disj_l23_vRem_deg_eq_three F hij hik hil hjk hjl hkl hq₁ hq₂ (Finset.mem_union_left _ hx)
  have hdy := disj_l23_vRem_deg_eq_three F hij hik hil hjk hjl hkl hq₁ hq₂ (Finset.mem_union_right _ hy)
  have hnot_u : ∀ z ∈ vRem F i j k l, z ∉ soBlock F i j ∪ soBlock F k l := by
    intro z hz hzu
    obtain ⟨a, ha, b, hb, hab, hzr⟩ := (mem_pairBlock_iff F _ z).mp hz
    have ha' : a ≠ i ∧ a ≠ j ∧ a ≠ k ∧ a ≠ l := by simpa [remIdx] using Finset.mem_compl.mp ha
    rcases Finset.mem_union.mp hzu with h1 | h2
    · exact Finset.disjoint_left.mp (soBlock_disjoint F hab hij (by simp [ha'.1, ha'.2.1])) hzr h1
    · exact Finset.disjoint_left.mp (soBlock_disjoint F hab hkl (by simp [ha'.2.2.1, ha'.2.2.2])) hzr h2
  have hdisj : Disjoint (G.neighborFinset x ∩ vRem F i j k l)
      (G.neighborFinset y ∩ vRem F i j k l) := by
    rw [Finset.disjoint_left]; intro z hzx hzy
    have hzr := (Finset.mem_inter.mp hzx).2
    have hxz := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hzx).1
    have hyz := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hzy).1
    have hnu := hnot_u z hzr
    rcases hforb with ⟨hs, ⟨hx', hy'⟩ | ⟨hx', hy'⟩⟩ | ⟨hs, ⟨hx', hy'⟩ | ⟨hx', hy'⟩⟩
    · exact ((hm.2.2.1 hs).2.2.1 x hx' y hy').2 z hnu ⟨hxz, hyz⟩
    · exact ((hm.2.2.1 hs).2.2.2 x hx' y hy').2 z hnu ⟨hxz, hyz⟩
    · exact ((hm.2.2.2 hs).2.2.1 x hx' y hy').2 z hnu ⟨hxz, hyz⟩
    · exact ((hm.2.2.2 hs).2.2.2 x hx' y hy').2 z hnu ⟨hxz, hyz⟩
  refine ⟨hdisj, ?_⟩
  rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hdisj, hdx, hdy]

/-! ### Section 3: `K_5 ⇒ K_5 ∪ K_2` in `G_{L_2(3)}` -/

private lemma ordPairsIn_card (S : Finset (Fin 7)) :
    2 * (ordPairsIn S).card = S.card * (S.card - 1) := by
  let swap : Fin 7 × Fin 7 → Fin 7 × Fin 7 := fun u => (u.2, u.1)
  have hdisj : Disjoint (ordPairsIn S) ((ordPairsIn S).image swap) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    obtain ⟨⟨c, d⟩, hcd, heq⟩ := Finset.mem_image.mp h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact lt_irrefl _ (lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp hcd).2)
  have hunion : ordPairsIn S ∪ (ordPairsIn S).image swap =
      (S ×ˢ S).filter fun u => u.1 ≠ u.2 := by
    ext ⟨a, b⟩; simp only [Finset.mem_union, ordPairsIn, Finset.mem_filter,
      Finset.mem_product, Finset.mem_image, swap, Prod.mk.injEq]
    constructor
    · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨⟨c, d⟩, ⟨⟨hc, hd⟩, hlt⟩, rfl, rfl⟩)
      · exact ⟨⟨ha, hb⟩, ne_of_lt hlt⟩
      · exact ⟨⟨hd, hc⟩, ne_of_gt hlt⟩
    · rintro ⟨⟨ha, hb⟩, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
      · exact Or.inr ⟨(b, a), ⟨⟨hb, ha⟩, hgt⟩, rfl, rfl⟩
  have hfilt : (S ×ˢ S) \ S.image (fun a => (a, a)) = (S ×ˢ S).filter fun u => u.1 ≠ u.2 := by
    ext ⟨a, b⟩; simp [eq_comm]; tauto
  have hs := Finset.card_sdiff_add_card_eq_card (show S.image (fun a => (a, a)) ⊆ S ×ˢ S from
    fun u hu => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu; simp [ha])
  rw [hfilt, Finset.card_product,
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at hs
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun u v h => by rcases u; rcases v; simp_all [swap])] at hc
  cases hn : S.card with
  | zero => rw [hn] at hs; simp only [Nat.mul_zero, Nat.add_eq_zero_iff] at hs; omega
  | succ m => rw [hn] at hs; simp only [Nat.add_sub_cancel]; nlinarith

/-- **General `K_5 ⇒ K_5 ∪ K_2`:** if `p ≠ q : Fin 7` and every distinct pair in
`Fin 7 \ {p, q}` satisfies `IsQ2Pair`, then `IsQ2Pair F p q` is forced. -/
theorem k5_forces_k2 (F : InvolutionFrame G t) {p q : Fin 7} (hpq : p ≠ q)
    (hk5 : ∀ a b : Fin 7, a ≠ p → a ≠ q → b ≠ p → b ≠ q → a ≠ b → IsQ2Pair F a b) :
    IsQ2Pair F p q := by
  let A : Finset (Fin 7) := ({p, q} : Finset (Fin 7))ᶜ
  have hA_card : A.card = 5 := by
    rw [Finset.card_compl, Finset.card_pair hpq, Fintype.card_fin]
  have hSOpq_card : (soBlock F p q).card = 4 := soBlock_card F hpq
  have hordA_card : (ordPairsIn A).card = 10 := by
    have h2 := ordPairsIn_card A; rw [hA_card] at h2; omega
  have hpA_card : (pairBlock F A).card = 40 := by
    have hterm : ∀ u ∈ ordPairsIn A, (soBlock F u.1 u.2).card = 4 := fun u hu =>
      soBlock_card F (ne_of_lt (Finset.mem_filter.mp hu).2)
    rw [pairBlock, Finset.card_biUnion (pairBlock_pairwiseDisjoint F A),
      Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hordA_card]
  have hx_deg1 : ∀ x ∈ pairBlock F A, (G.neighborFinset x ∩ soBlock F p q).card = 1 := by
    intro x hx
    obtain ⟨i, hi, j, hj, hij, hxso⟩ := (mem_pairBlock_iff F A x).mp hx
    have hi' : i ≠ p ∧ i ≠ q := by simpa [A] using Finset.mem_compl.mp hi
    have hj' : j ≠ p ∧ j ≠ q := by simpa [A] using Finset.mem_compl.mp hj
    let T : Finset (Fin 7) := (A.erase i).erase j
    have hT_card : T.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
        Finset.card_erase_of_mem hi, hA_card]
    have hcomp : ({i, j} ∪ T)ᶜ = ({p, q} : Finset (Fin 7)) := by
      ext c; simp only [T, A, Finset.mem_compl, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_erase, not_or]
      constructor
      · intro h; by_contra hc; push Not at hc
        exact h.2 ⟨h.1.2, h.1.1, hc.1, hc.2⟩
      · rintro (rfl | rfl)
        · exact ⟨⟨hi'.1.symm, hj'.1.symm⟩, fun h => h.2.2.1 rfl⟩
        · exact ⟨⟨hi'.2.symm, hj'.2.symm⟩, fun h => h.2.2.2 rfl⟩
    obtain ⟨hsum, hdc⟩ := deg_five_split F hij (hk5 i j hi'.1 hi'.2 hj'.1 hj'.2 hij)
      T (by simp [T]) (by simp [T]) hxso
    rw [hcomp] at hsum hdc
    rw [pairBlock_pair F hpq] at hsum
    rw [hT_card] at hdc
    have hordT_card : (ordPairsIn T).card = 3 := by
      have h2 := ordPairsIn_card T; rw [hT_card] at h2; omega
    have hxT : (G.neighborFinset x ∩ pairBlock F T).card = 3 := by
      have hdisjT : (ordPairsIn T : Set (Fin 7 × Fin 7)).PairwiseDisjoint
          (fun u => G.neighborFinset x ∩ soBlock F u.1 u.2) :=
        fun _ h₁ _ h₂ hne =>
          (pairBlock_pairwiseDisjoint F T h₁ h₂ hne).mono
            Finset.inter_subset_right Finset.inter_subset_right
      rw [pairBlock, Finset.inter_biUnion, Finset.card_biUnion hdisjT]
      have hterm : ∀ u ∈ ordPairsIn T, (G.neighborFinset x ∩ soBlock F u.1 u.2).card = 1 := by
        rintro ⟨a, b⟩ hu
        obtain ⟨hp, hab⟩ := Finset.mem_filter.mp hu
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
        have ha' : a ≠ j ∧ a ≠ i ∧ a ≠ p ∧ a ≠ q := by simpa [T, A] using ha
        have hb' : b ≠ j ∧ b ≠ i ∧ b ≠ p ∧ b ≠ q := by simpa [T, A] using hb
        exact isQ2Pair_disj_soBlock_deg_one F (ne_of_lt hab) hij
          (hk5 a b ha'.2.2.1 ha'.2.2.2 hb'.2.2.1 hb'.2.2.2 (ne_of_lt hab))
          ha'.2.1.symm hb'.2.1.symm ha'.1.symm hb'.1.symm hxso
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hordT_card, mul_one]
    omega
  have hsum40 : ∑ z ∈ soBlock F p q, (G.neighborFinset z ∩ pairBlock F A).card = 40 := by
    rw [disj_sum_inter_comm, Finset.sum_congr rfl hx_deg1, Finset.sum_const, smul_eq_mul,
      hpA_card, mul_one]
  have hle10 : ∀ z ∈ soBlock F p q, (G.neighborFinset z ∩ pairBlock F A).card ≤ 10 := by
    intro z hz
    have hdc := gamma2_double_count_subset F A hpq (by simp [A]) (by simp [A]) hz
    rw [hA_card] at hdc; omega
  have heq10 : ∀ z ∈ soBlock F p q, (G.neighborFinset z ∩ pairBlock F A).card = 10 := by
    have h40 : ∑ z ∈ soBlock F p q, (G.neighborFinset z ∩ pairBlock F A).card =
        ∑ _z ∈ soBlock F p q, 10 := by
      rw [hsum40, Finset.sum_const, smul_eq_mul, hSOpq_card]
    exact (Finset.sum_eq_sum_iff_of_le hle10).mp h40
  let z0 := zVert F p false q false
  have hz0 : z0 ∈ soBlock F p q := by simp [z0, soBlock, sameOrbit]
  have hdc0 := gamma2_double_count_subset F A hpq (by simp [A]) (by simp [A]) hz0
  rw [heq10 z0 hz0, hA_card] at hdc0
  have hcross0 : (G.neighborFinset z0 ∩ crossBlock F A Aᶜ).card = 0 := by omega
  obtain ⟨hspA, hA12, hA13, hA23⟩ := gamma2_split_subset F A
  have htot0 := zVert_deg_gamma2 F (soBlock_subset_gamma2 F hpq hz0)
  have hAc_eq : Aᶜ = ({p, q} : Finset (Fin 7)) := by simp [A]
  have hcard0 : (G.neighborFinset z0 ∩ gamma2 G F.v₀).card =
      (G.neighborFinset z0 ∩ pairBlock F A).card +
        (G.neighborFinset z0 ∩ crossBlock F A Aᶜ).card +
        (G.neighborFinset z0 ∩ pairBlock F Aᶜ).card := by
    rw [hspA, Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hA13.mono Finset.inter_subset_right Finset.inter_subset_right,
         hA23.mono Finset.inter_subset_right Finset.inter_subset_right⟩),
      Finset.card_union_of_disjoint (hA12.mono Finset.inter_subset_right Finset.inter_subset_right)]
  rw [heq10 z0 hz0, hcross0, hAc_eq, pairBlock_pair F hpq] at hcard0
  have hso_deg2 : (G.neighborFinset z0 ∩ soBlock F p q).card = 2 := by omega
  have hsubO : G.neighborFinset z0 ∩ soBlock F p q ⊆ oppOrbit F p q := by
    intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwz, hws⟩
    rcases Finset.mem_union.mp hws with hwS | hwO
    · exfalso; simp only [sameOrbit, Finset.mem_insert, Finset.mem_singleton] at hwS
      rcases hwS with rfl | rfl
      · exact G.loopless.irrefl _ ((SimpleGraph.mem_neighborFinset G _ _).mp hwz)
      · exact zVert_nadj_t F hpq false false (by
          rw [zVert_t_apply F hpq false false]
          exact (SimpleGraph.mem_neighborFinset G _ _).mp hwz)
    · exact hwO
  have heqO : G.neighborFinset z0 ∩ soBlock F p q = oppOrbit F p q :=
    Finset.eq_of_subset_of_card_le hsubO (by rw [hso_deg2]; exact Finset.card_le_two)
  rw [isQ2Pair_iff_adj F hpq]
  have h1 : zVert F p false q true ∈ G.neighborFinset z0 ∩ soBlock F p q := by
    rw [heqO]; simp [oppOrbit]
  have h2 : zVert F p true q false ∈ G.neighborFinset z0 ∩ soBlock F p q := by
    rw [heqO]; simp [oppOrbit]
  exact ⟨(SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp h1).1,
    (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp h2).1⟩

/-- Concrete `K_5 ⇒ K_5 ∪ K_2` on `{0, 1, 2, 3, 4} ⊂ Fin 7`: if all `10` edges of `K_5` on
`{0..4}` satisfy `IsQ2Pair`, then `IsQ2Pair F 5 6` (`q_2(S_{56}) = O_{56}`) is forced. -/
theorem k5_01234_forces_56 (F : InvolutionFrame G t)
    (hk5 : ∀ a b : Fin 7, a.val < 5 → b.val < 5 → a ≠ b → IsQ2Pair F a b) :
    IsQ2Pair F 5 6 :=
  k5_forces_k2 F (by decide) fun a b ha5 ha6 hb5 hb6 hab =>
    hk5 a b (by omega) (by omega) hab

end L23Disjoint

end Graphs.Conway99
