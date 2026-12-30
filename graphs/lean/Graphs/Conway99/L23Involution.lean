import Graphs.Conway99.Basic
import Graphs.Conway99.Involution
import Graphs.Conway99.L23Structure
import Graphs.Conway99.L23Order3

/-!
# Involution-Stabilized `L_2(3)` Subgraphs, Clause Soundness, and the `K_7` Turán Lemma

For a Conway-99 graph `G` with a nontrivial involution `t ∈ Aut(G)` and canonical frame
`(v₀, 7 K_2)`:

1. **Canonical Involution Frame** (`InvolutionFrame`, `exists_involutionFrame`): indexes the
   14 vertices of `N(v₀) ≅ 7 K_2` as `edge i s` (`i : Fin 7`, `s : Bool`) with
   `t (edge i s) = edge i (!s)`, and indexes the 84 vertices of `Γ_2(v₀)` as
   `zVert (i, s₁) (j, s₂)` (`i ≠ j`), grouped into same-sign orbits `S_{ij}` and
   opposite-sign orbits `O_{ij}`, with 9-vertex candidates `H_{ij}`.
2. **Exact Bijection Theorem** (`involution_stabilized_L23_iff`): an induced `H ≅ L_2(3)`
   is `t`-stabilized iff `H = H_{ij}` for a unique pair `i < j : Fin 7` satisfying
   `q_2(S_{ij}) = O_{ij}` (which in particular forces `v₀ ∈ H`).
3. **Tight-Subgraph Clause Soundness** (`tight_subgraph_clause_soundness`): for any
   `u = zVert (a, s_a) (b, s_b) ∉ S_{ij} ∪ O_{ij}`, `|N(u) ∩ (S_{ij} ∪ O_{ij})|` equals `0`
   if `{a, b} ∩ {i, j} ≠ ∅` and `1` if `{a, b} ∩ {i, j} = ∅`.
4. **Combinatorial `K_7` Turán Lemma** (`k7_turan_universal_avoid_P3`): any graph on `Fin 7`
   with a universal vertex whose 6 non-universal vertices avoid `P_3` (`K_{1,6} ∪ P_3`-free)
   has at most `9` edges.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section InvolutionFrameDef

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A canonical coordinate frame `(v₀, 7 K_2)` for a nontrivial involution `t` of Conway-99. -/
structure InvolutionFrame (G : SimpleGraph V) [DecidableRel G.Adj] (t : G ≃g G) where
  hG : IsConway99 G
  ht2 : ∀ v : V, t (t v) = v
  ht_ne : t ≠ Iso.refl
  v₀ : V
  fix_iff : ∀ v : V, t v = v ↔ v = v₀
  adj_t_iff : ∀ v : V, G.Adj v (t v) ↔ G.Adj v₀ v
  edge : Fin 7 → Bool → V
  edge_adj : ∀ i s, G.Adj v₀ (edge i s)
  edge_swap : ∀ i s, t (edge i s) = edge i (!s)
  edge_inj : Function.Injective (Function.uncurry edge)

/-- Every nontrivial involution of a Conway-99 graph admits a canonical frame `(v₀, 7 K_2)`. -/
theorem exists_involutionFrame {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (t : G ≃g G)
    (ht2 : ∀ v : V, t (t v) = v) (ht_ne : t ≠ Iso.refl) :
    Nonempty (InvolutionFrame G t) := by
  obtain ⟨_, _, _, _, v₀, hfix, hadj_t, _, _, _⟩ :=
    conway99_involution_unique hG t ht2 ht_ne
  let orb : V → Finset V := fun y => {y, t y}
  let Orbs : Finset (Finset V) := (G.neighborFinset v₀).image orb
  have hOrbs_card : Orbs.card = 7 := by
    have hfib : ∀ B ∈ Orbs, ((G.neighborFinset v₀).filter (fun y => orb y = B)).card = 2 := by
      intro B hB
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
      have hy_adj : G.Adj v₀ y := (SimpleGraph.mem_neighborFinset G v₀ y).mp hy
      have hyt : G.Adj y (t y) := (hadj_t y).mpr hy_adj
      have hyne : y ≠ t y := G.ne_of_adj hyt
      have htv₀ : t v₀ = v₀ := (hfix v₀).mpr rfl
      have hty_adj : G.Adj v₀ (t y) := by rw [← htv₀]; exact t.map_rel_iff.mpr hy_adj
      have hEq : (G.neighborFinset v₀).filter (fun w => orb w = orb y) = {y, t y} := by
        ext w
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hEq⟩
          have hw : w ∈ orb y := by rw [← hEq]; simp [orb]
          simpa [orb] using hw
        · rintro (rfl | rfl)
          · exact ⟨hy_adj, rfl⟩
          · refine ⟨hty_adj, ?_⟩
            simp [orb, ht2 y, Finset.pair_comm]
      rw [hEq, Finset.card_pair hyne]
    have hsum := Finset.card_eq_sum_card_fiberwise (s := G.neighborFinset v₀) (t := Orbs) (f := orb)
      (fun y hy => Finset.mem_image_of_mem orb hy)
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hG.srg.deg v₀] at hsum
    omega
  let eFin : Fin 7 ≃ {B : Finset V // B ∈ Orbs} :=
    (Orbs.equivFinOfCardEq hOrbs_card).symm
  -- Pick a representative `rep i ∈ (eFin i).1` for each `i : Fin 7`
  have hrep_ex : ∀ i : Fin 7, ∃ y : V, G.Adj v₀ y ∧ orb y = (eFin i).1 := by
    intro i
    obtain ⟨y, hy, hyEq⟩ := Finset.mem_image.mp (eFin i).2
    exact ⟨y, (SimpleGraph.mem_neighborFinset G v₀ y).mp hy, hyEq⟩
  let edge : Fin 7 → Bool → V := fun i s =>
    let y := (hrep_ex i).choose
    if s then t y else y
  have htv₀ : t v₀ = v₀ := (hfix v₀).mpr rfl
  refine ⟨{
    hG := hG
    ht2 := ht2
    ht_ne := ht_ne
    v₀ := v₀
    fix_iff := hfix
    adj_t_iff := hadj_t
    edge := edge
    edge_adj := by
      intro i s
      set y := (hrep_ex i).choose
      have hy : G.Adj v₀ y := (hrep_ex i).choose_spec.1
      cases s
      · simpa [edge] using hy
      · dsimp [edge]
        exact (congrArg (fun z => G.Adj z (t y)) htv₀).mp (t.map_rel_iff.mpr hy)
    edge_swap := by
      intro i s
      cases s <;> simp [edge, ht2]
    edge_inj := by
      rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ heq
      dsimp [Function.uncurry] at heq
      have horb1 : orb (edge i₁ s₁) = (eFin i₁).1 := by
        have hspec := (hrep_ex i₁).choose_spec.2
        cases s₁
        · simpa [edge] using hspec
        · dsimp [edge, orb]; rw [ht2, Finset.pair_comm]; exact hspec
      have horb2 : orb (edge i₂ s₂) = (eFin i₂).1 := by
        have hspec := (hrep_ex i₂).choose_spec.2
        cases s₂
        · simpa [edge] using hspec
        · dsimp [edge, orb]; rw [ht2, Finset.pair_comm]; exact hspec
      have hi : i₁ = i₂ := eFin.injective (Subtype.ext (by rw [← horb1, ← horb2, heq]))
      subst hi
      have hy := (hrep_ex i₁).choose_spec.1
      have hne : (hrep_ex i₁).choose ≠ t ((hrep_ex i₁).choose) :=
        G.ne_of_adj ((hadj_t _).mpr hy)
      cases s₁ <;> cases s₂ <;> simp [edge] at heq ⊢
      · exact (hne heq).elim
      · exact (hne heq.symm).elim
  }⟩

end InvolutionFrameDef

section FrameProperties

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G} (F : InvolutionFrame G t)

lemma InvolutionFrame.t_v0 : t F.v₀ = F.v₀ := (F.fix_iff F.v₀).mpr rfl

lemma InvolutionFrame.edge_adj_edge_same (i : Fin 7) (s : Bool) :
    G.Adj (F.edge i s) (F.edge i (!s)) := by
  rw [← F.edge_swap i s]
  exact (F.adj_t_iff _).mpr (F.edge_adj i s)

lemma InvolutionFrame.edge_ne_v0 (i : Fin 7) (s : Bool) : F.edge i s ≠ F.v₀ :=
  (G.ne_of_adj (F.edge_adj i s)).symm

lemma InvolutionFrame.edge_ne_of_ne {i j : Fin 7} {s₁ s₂ : Bool} (h : (i, s₁) ≠ (j, s₂)) :
    F.edge i s₁ ≠ F.edge j s₂ :=
  fun heq => h (F.edge_inj heq)

lemma InvolutionFrame.edge_not_adj_of_ne {i j : Fin 7} (hij : i ≠ j) (s₁ s₂ : Bool) :
    ¬ G.Adj (F.edge i s₁) (F.edge j s₂) := by
  intro hadj
  have h1 := triMate_eq_of_adj F.hG.srg (F.edge_adj i s₁) (F.edge_adj i (!s₁))
    (F.edge_adj_edge_same i s₁)
  have h2 := triMate_eq_of_adj F.hG.srg (F.edge_adj i s₁) (F.edge_adj j s₂) hadj
  have heq : F.edge j s₂ = F.edge i (!s₁) := h2.trans h1.symm
  exact hij ((Prod.mk.inj (F.edge_inj heq)).1).symm

/-- Every neighbor of `v₀` is of the form `F.edge i s` for a unique `(i, s) : Fin 7 × Bool`. -/
lemma InvolutionFrame.neighborFinset_v0_eq :
    G.neighborFinset F.v₀ = Finset.univ.image (Function.uncurry F.edge) := by
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro w hw
    obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.mp hw
    exact (SimpleGraph.mem_neighborFinset G F.v₀ _).mpr (F.edge_adj i s)
  · rw [Finset.card_image_of_injective _ F.edge_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, F.hG.srg.deg F.v₀]

/-- The unique `Γ_2`-vertex adjacent to `F.edge i s₁` and `F.edge j s₂` for `i ≠ j`. -/
noncomputable def zVert (F : InvolutionFrame G t)
    (i : Fin 7) (s₁ : Bool) (j : Fin 7) (s₂ : Bool) : V :=
  if h : i ≠ j then
    (existsUnique_otherCommonNeighbor F.hG.srg
      (F.edge_ne_of_ne (fun heq => h (Prod.mk.inj heq).1))
      (F.edge_not_adj_of_ne h s₁ s₂)
      (G.adj_symm (F.edge_adj i s₁))
      (G.adj_symm (F.edge_adj j s₂))).choose
  else F.v₀

lemma zVert_spec {i j : Fin 7} (hij : i ≠ j) (s₁ s₂ : Bool) :
    zVert F i s₁ j s₂ ≠ F.v₀ ∧
    G.Adj (F.edge i s₁) (zVert F i s₁ j s₂) ∧
    G.Adj (F.edge j s₂) (zVert F i s₁ j s₂) := by
  dsimp only [zVert]
  rw [dite_eq_left_of_eq_true (eq_true hij)]
  exact (existsUnique_otherCommonNeighbor F.hG.srg
    (F.edge_ne_of_ne (fun heq => hij (Prod.mk.inj heq).1))
    (F.edge_not_adj_of_ne hij s₁ s₂)
    (G.adj_symm (F.edge_adj i s₁))
    (G.adj_symm (F.edge_adj j s₂))).choose_spec.1

lemma zVert_unique {i j : Fin 7} (hij : i ≠ j) (s₁ s₂ : Bool) {w : V}
    (hw0 : w ≠ F.v₀) (h1 : G.Adj (F.edge i s₁) w) (h2 : G.Adj (F.edge j s₂) w) :
    w = zVert F i s₁ j s₂ := by
  dsimp only [zVert]
  rw [dite_eq_left_of_eq_true (eq_true hij)]
  exact (existsUnique_otherCommonNeighbor F.hG.srg
    (F.edge_ne_of_ne (fun heq => hij (Prod.mk.inj heq).1))
    (F.edge_not_adj_of_ne hij s₁ s₂)
    (G.adj_symm (F.edge_adj i s₁))
    (G.adj_symm (F.edge_adj j s₂))).choose_spec.2 w ⟨hw0, h1, h2⟩

lemma zVert_mem_gamma2 {i j : Fin 7} (hij : i ≠ j) (s₁ s₂ : Bool) :
    zVert F i s₁ j s₂ ∈ gamma2 G F.v₀ := by
  obtain ⟨hne0, h1, h2⟩ := zVert_spec F hij s₁ s₂
  simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
    SimpleGraph.mem_neighborFinset, true_and]
  push Not
  refine ⟨hne0, ?_⟩
  intro hadj
  -- If `z ∈ N(v₀)`, then `z = edge k s` for some `k`, contradicting non-adjacency with `i` or `j`
  have hz_mem : zVert F i s₁ j s₂ ∈ Finset.univ.image (Function.uncurry F.edge) := by
    rw [← F.neighborFinset_v0_eq]
    exact (SimpleGraph.mem_neighborFinset G F.v₀ _).mpr hadj
  obtain ⟨⟨k, sk⟩, _, hk⟩ := Finset.mem_image.mp hz_mem
  rw [← hk] at h1 h2
  by_cases hki : i = k
  · subst hki
    exact F.edge_not_adj_of_ne hij.symm s₂ sk h2
  · exact F.edge_not_adj_of_ne hki s₁ sk h1

lemma zVert_neighbors_in_N0 {i j : Fin 7} (hij : i ≠ j) (s₁ s₂ : Bool) :
    G.neighborFinset (zVert F i s₁ j s₂) ∩ G.neighborFinset F.v₀ =
      {F.edge i s₁, F.edge j s₂} := by
  obtain ⟨hne0, h1, h2⟩ := zVert_spec F hij s₁ s₂
  have hz_nadj : ¬ G.Adj (zVert F i s₁ j s₂) F.v₀ := by
    have hmem := zVert_mem_gamma2 F hij s₁ s₂
    simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset, true_and] at hmem
    push Not at hmem
    exact fun h => hmem.2 (G.adj_symm h)
  have hcard2 := F.hG.srg.nonadj_common hne0 hz_nadj
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm h1),
        (SimpleGraph.mem_neighborFinset G _ _).mpr (F.edge_adj i s₁)⟩
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm h2),
        (SimpleGraph.mem_neighborFinset G _ _).mpr (F.edge_adj j s₂)⟩
  · rw [hcard2, Finset.card_pair (F.edge_ne_of_ne (fun h => hij (Prod.mk.inj h).1))]

lemma zVert_t_apply {i j : Fin 7} (hij : i ≠ j) (s₁ s₂ : Bool) :
    t (zVert F i s₁ j s₂) = zVert F i (!s₁) j (!s₂) := by
  obtain ⟨hne0, h1, h2⟩ := zVert_spec F hij s₁ s₂
  apply zVert_unique F hij (!s₁) (!s₂)
  · intro h; exact hne0 (by rw [← F.ht2 (zVert F i s₁ j s₂), h, F.t_v0])
  · rw [← F.edge_swap i s₁]; exact t.map_rel_iff.mpr h1
  · rw [← F.edge_swap j s₂]; exact t.map_rel_iff.mpr h2

lemma zVert_eq_iff {i j a b : Fin 7} (hij : i ≠ j) (hab : a ≠ b) (s₁ s₂ sa sb : Bool) :
    zVert F i s₁ j s₂ = zVert F a sa b sb ↔
      ((i = a ∧ s₁ = sa) ∧ (j = b ∧ s₂ = sb)) ∨
      ((i = b ∧ s₁ = sb) ∧ (j = a ∧ s₂ = sa)) := by
  constructor
  · intro hEq
    have hpair : ({F.edge i s₁, F.edge j s₂} : Finset V) = {F.edge a sa, F.edge b sb} := by
      rw [← zVert_neighbors_in_N0 F hij s₁ s₂, ← zVert_neighbors_in_N0 F hab sa sb, hEq]
    have h1 : F.edge i s₁ ∈ ({F.edge a sa, F.edge b sb} : Finset V) := by rw [← hpair]; simp
    have h2 : F.edge j s₂ ∈ ({F.edge a sa, F.edge b sb} : Finset V) := by rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
    · exfalso; exact hij ((Prod.mk.inj (F.edge_inj (h1a.trans h2a.symm))).1)
    · left; exact ⟨Prod.mk.inj (F.edge_inj h1a), Prod.mk.inj (F.edge_inj h2b)⟩
    · right; exact ⟨Prod.mk.inj (F.edge_inj h1b), Prod.mk.inj (F.edge_inj h2a)⟩
    · exfalso; exact hij ((Prod.mk.inj (F.edge_inj (h1b.trans h2b.symm))).1)
  · rintro (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
    · rfl
    · obtain ⟨hne0, h1, h2⟩ := zVert_spec F hij s₁ s₂
      exact zVert_unique F hab s₂ s₁ hne0 h2 h1

/-- Same-sign `t`-orbit `S_{ij} = {z_{(i,0),(j,0)}, z_{(i,1),(j,1)}}`. -/
noncomputable def sameOrbit (F : InvolutionFrame G t) (i j : Fin 7) : Finset V :=
  {zVert F i false j false, zVert F i true j true}

/-- Opposite-sign `t`-orbit `O_{ij} = {z_{(i,0),(j,1)}, z_{(i,1),(j,0)}}`. -/
noncomputable def oppOrbit (F : InvolutionFrame G t) (i j : Fin 7) : Finset V :=
  {zVert F i false j true, zVert F i true j false}

/-- Candidate 9-vertex set `H_{ij} = {v₀} ∪ e_i ∪ e_j ∪ S_{ij} ∪ O_{ij}`. -/
noncomputable def candH (F : InvolutionFrame G t) (i j : Fin 7) : Finset V :=
  {F.v₀, F.edge i false, F.edge i true, F.edge j false, F.edge j true} ∪
    sameOrbit F i j ∪ oppOrbit F i j

lemma card_candH {i j : Fin 7} (hij : i ≠ j) :
    (candH F i j).card = 9 := by
  let z00 := zVert F i false j false
  let z11 := zVert F i true j true
  let z01 := zVert F i false j true
  let z10 := zVert F i true j false
  have hnotN0 : ∀ s₁ s₂ : Bool, zVert F i s₁ j s₂ ≠ F.v₀ ∧
      ∀ k s, zVert F i s₁ j s₂ ≠ F.edge k s := by
    intro s₁ s₂
    have hm := zVert_mem_gamma2 F hij s₁ s₂
    simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset, true_and] at hm
    push Not at hm
    exact ⟨hm.1, fun k s h => hm.2 (h ▸ F.edge_adj k s)⟩
  have hne_00_11 : z00 ≠ z11 := by
    intro h; have := (zVert_eq_iff F hij hij false false true true).mp h; simp [hij] at this
  have hne_00_01 : z00 ≠ z01 := by
    intro h; have := (zVert_eq_iff F hij hij false false false true).mp h; simp [hij] at this
  have hne_00_10 : z00 ≠ z10 := by
    intro h; have := (zVert_eq_iff F hij hij false false true false).mp h; simp [hij] at this
  have hne_11_01 : z11 ≠ z01 := by
    intro h; have := (zVert_eq_iff F hij hij true true false true).mp h; simp [hij] at this
  have hne_11_10 : z11 ≠ z10 := by
    intro h; have := (zVert_eq_iff F hij hij true true true false).mp h; simp [hij] at this
  have hne_01_10 : z01 ≠ z10 := by
    intro h; have := (zVert_eq_iff F hij hij false true true false).mp h; simp [hij] at this
  have hdisj1 : Disjoint ({F.v₀, F.edge i false, F.edge i true, F.edge j false, F.edge j true} : Finset V)
      (sameOrbit F i j) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [sameOrbit, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    rcases hw2 with rfl | rfl <;> rcases hw1 with h | h | h | h | h
    all_goals first
      | exact (hnotN0 _ _).1 h
      | exact (hnotN0 _ _).2 _ _ h
  have hdisj2 : Disjoint (({F.v₀, F.edge i false, F.edge i true, F.edge j false, F.edge j true} : Finset V) ∪
      sameOrbit F i j) (oppOrbit F i j) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [sameOrbit, oppOrbit, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    rcases hw2 with rfl | rfl
    · rcases hw1 with (h | h | h | h | h) | (h | h)
      all_goals first
        | exact (hnotN0 _ _).1 h
        | exact (hnotN0 _ _).2 _ _ h
        | exact hne_00_01 h.symm
        | exact hne_11_01 h.symm
    · rcases hw1 with (h | h | h | h | h) | (h | h)
      all_goals first
        | exact (hnotN0 _ _).1 h
        | exact (hnotN0 _ _).2 _ _ h
        | exact hne_00_10 h.symm
        | exact hne_11_10 h.symm
  have hcard5 : ({F.v₀, F.edge i false, F.edge i true, F.edge j false, F.edge j true} : Finset V).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [F.edge_ne_of_ne (by simp : (j, false) ≠ (j, true))]
    · simp [F.edge_ne_of_ne (by simp [hij] : (i, true) ≠ (j, false)),
            F.edge_ne_of_ne (by simp [hij] : (i, true) ≠ (j, true))]
    · simp [F.edge_ne_of_ne (by simp : (i, false) ≠ (i, true)),
            F.edge_ne_of_ne (by simp [hij] : (i, false) ≠ (j, false)),
            F.edge_ne_of_ne (by simp [hij] : (i, false) ≠ (j, true))]
    · simp [(F.edge_ne_v0 i false).symm, (F.edge_ne_v0 i true).symm,
            (F.edge_ne_v0 j false).symm, (F.edge_ne_v0 j true).symm]
  dsimp [candH]
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, hcard5]
  dsimp [sameOrbit, oppOrbit]
  rw [Finset.card_pair hne_00_11, Finset.card_pair hne_01_10]

/-- Helper: `rook3` itself satisfies `IsConwayFamily rook3 4`. -/
private lemma rook3_isConwayFamily : IsConwayFamily rook3 4 where
  deg := by decide
  adj_common := by decide
  nonadj_common := by decide

/-- Transfer `IsInducedL23` from an explicit graph isomorphism `rook3 ≃g G.induce H`. -/
private lemma isInducedL23_of_iso_rook3 {H : Finset V} (e : rook3 ≃g G.induce (H : Set V)) :
    IsInducedL23 G H := by
  have hcard : H.card = 9 := by
    have h1 := Fintype.card_congr e.toEquiv
    simp [Fintype.card_coe] at h1
    exact h1.symm
  have hnb_bij : ∀ p : Fin 3 × Fin 3,
      (G.neighborFinset (e p).1 ∩ H).card = (rook3.neighborFinset p).card := by
    intro p
    refine Finset.card_bij (fun w hw => (e.symm ⟨w, (Finset.mem_inter.mp hw).2⟩)) ?_ ?_ ?_
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hw_adj, hwH⟩
      rw [SimpleGraph.mem_neighborFinset] at hw_adj ⊢
      have hrel : (G.induce (H : Set V)).Adj (e p) ⟨w, hwH⟩ := hw_adj
      have := e.symm.map_rel_iff.mpr hrel
      simpa using this
    · intro w₁ h₁ w₂ h₂ hEq
      have := congrArg (fun q => (e q).1) hEq
      simpa using this
    · intro q hq
      have hrel : (G.induce (H : Set V)).Adj (e p) (e q) :=
        e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset rook3 p q).mp hq)
      refine ⟨(e q).1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hrel, (e q).2⟩, ?_⟩
      simp
  have hcom_bij : ∀ p q : Fin 3 × Fin 3,
      (G.neighborFinset (e p).1 ∩ G.neighborFinset (e q).1 ∩ H).card =
      (rook3.neighborFinset p ∩ rook3.neighborFinset q).card := by
    intro p q
    refine Finset.card_bij (fun w hw => (e.symm ⟨w, (Finset.mem_inter.mp hw).2⟩)) ?_ ?_ ?_
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hw_adj, hwH⟩
      rcases Finset.mem_inter.mp hw_adj with ⟨hpw, hqw⟩
      rw [SimpleGraph.mem_neighborFinset] at hpw hqw
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · rw [SimpleGraph.mem_neighborFinset]
        have := e.symm.map_rel_iff.mpr (show (G.induce (H : Set V)).Adj (e p) ⟨w, hwH⟩ from hpw)
        simpa using this
      · rw [SimpleGraph.mem_neighborFinset]
        have := e.symm.map_rel_iff.mpr (show (G.induce (H : Set V)).Adj (e q) ⟨w, hwH⟩ from hqw)
        simpa using this
    · intro w₁ h₁ w₂ h₂ hEq
      have := congrArg (fun r => (e r).1) hEq
      simpa using this
    · intro r hr
      rcases Finset.mem_inter.mp hr with ⟨hpr, hqr⟩
      have h1 : (G.induce (H : Set V)).Adj (e p) (e r) :=
        e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset rook3 p r).mp hpr)
      have h2 : (G.induce (H : Set V)).Adj (e q) (e r) :=
        e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset rook3 q r).mp hqr)
      refine ⟨(e r).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h1,
         (SimpleGraph.mem_neighborFinset G _ _).mpr h2⟩, (e r).2⟩, ?_⟩
      simp
  refine ⟨hcard, ?_, ?_, ?_⟩
  · intro x hx
    let p := e.symm ⟨x, hx⟩
    have hxEq : (e p).1 = x := by simp [p]
    rw [← hxEq, hnb_bij p, rook3_isConwayFamily.deg p]
  · intro x hx y hy hxy
    let p := e.symm ⟨x, hx⟩
    let q := e.symm ⟨y, hy⟩
    have hxEq : (e p).1 = x := by simp [p]
    have hyEq : (e q).1 = y := by simp [q]
    have hpq : rook3.Adj p q := by
      have := e.symm.map_rel_iff.mpr (show (G.induce (H : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
      exact this
    rw [← hxEq, ← hyEq, hcom_bij p q, rook3_isConwayFamily.adj_common hpq]
  · intro x hx y hy hxy hnadj
    let p := e.symm ⟨x, hx⟩
    let q := e.symm ⟨y, hy⟩
    have hxEq : (e p).1 = x := by simp [p]
    have hyEq : (e q).1 = y := by simp [q]
    have hpq_ne : p ≠ q := fun h => hxy (by rw [← hxEq, ← hyEq, h])
    have hpq_nadj : ¬ rook3.Adj p q := fun h => hnadj (by
      have := e.map_rel_iff.mpr h
      simpa [p, q] using this)
    rw [← hxEq, ← hyEq, hcom_bij p q, rook3_isConwayFamily.nonadj_common hpq_ne hpq_nadj]

/-- Sufficient condition: if `i ≠ j` and `q_2(z_{(i,0),(j,0)}) = O_{ij}`, then `H_{ij}` is
a `t`-stabilized induced `L_2(3)` subgraph. -/
lemma isInducedL23_candH_of_q2 {i j : Fin 7} (hij : i ≠ j)
    (hq2_eq : q2 G t (zVert F i false j false) = oppOrbit F i j) :
    IsInducedL23 G (candH F i j) ∧ ∀ x ∈ candH F i j, t x ∈ candH F i j := by
  have hstab : ∀ x ∈ candH F i j, t x ∈ candH F i j := by
    intro x hx
    simp only [candH, sameOrbit, oppOrbit, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢
    rcases hx with ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)) | (rfl | rfl)
    · simp [F.t_v0]
    · simp [F.edge_swap]
    · simp [F.edge_swap]
    · simp [F.edge_swap]
    · simp [F.edge_swap]
    · simp [zVert_t_apply F hij]
    · simp [zVert_t_apply F hij]
    · simp [zVert_t_apply F hij]
    · simp [zVert_t_apply F hij]
  let fVal : Fin 3 × Fin 3 → V
    | (0, 0) => F.v₀
    | (0, 1) => F.edge j false
    | (0, 2) => F.edge j true
    | (1, 0) => F.edge i false
    | (1, 1) => zVert F i false j false
    | (1, 2) => zVert F i false j true
    | (2, 0) => F.edge i true
    | (2, 1) => zVert F i true j false
    | (2, 2) => zVert F i true j true
  have hf_mem : ∀ p : Fin 3 × Fin 3, fVal p ∈ candH F i j := by
    rintro ⟨r, c⟩
    fin_cases r <;> fin_cases c <;> simp [fVal, candH, sameOrbit, oppOrbit]
  let f : Fin 3 × Fin 3 → {x : V // x ∈ (candH F i j : Set V)} := fun p => ⟨fVal p, hf_mem p⟩
  have hz_notN0 : ∀ s₁ s₂ : Bool, zVert F i s₁ j s₂ ≠ F.v₀ ∧
      ∀ k s, zVert F i s₁ j s₂ ≠ F.edge k s := by
    intro s₁ s₂
    have hm := zVert_mem_gamma2 F hij s₁ s₂
    simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset, true_and] at hm
    push Not at hm
    exact ⟨hm.1, fun k s h => hm.2 (h ▸ F.edge_adj k s)⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
    have hv : fVal (r₁, c₁) = fVal (r₂, c₂) := congrArg Subtype.val h
    fin_cases r₁ <;> fin_cases c₁ <;> fin_cases r₂ <;> fin_cases c₂
    all_goals first
      | rfl
      | (dsimp [fVal] at hv; exfalso;
         first
          | exact F.edge_ne_v0 _ _ hv.symm
          | exact F.edge_ne_v0 _ _ hv
          | exact (hz_notN0 _ _).1 hv.symm
          | exact (hz_notN0 _ _).1 hv
          | exact (hz_notN0 _ _).2 _ _ hv.symm
          | exact (hz_notN0 _ _).2 _ _ hv
          | exact F.edge_ne_of_ne (by simp [hij, hij.symm]) hv
          | (have h' := (zVert_eq_iff F hij hij _ _ _ _).mp hv; simp [hij] at h'))
  have hf_bij : Function.Bijective f := by
    have hcard_eq : Fintype.card (Fin 3 × Fin 3) =
        Fintype.card {x : V // x ∈ (candH F i j : Set V)} := by
      simp [Fintype.card_coe, card_candH F hij]
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩
  have h01_in : zVert F i false j true ∈ q2 G t (zVert F i false j false) := by
    rw [hq2_eq]; simp [oppOrbit]
  have h10_in : zVert F i true j false ∈ q2 G t (zVert F i false j false) := by
    rw [hq2_eq]; simp [oppOrbit]
  simp only [q2, zVert_t_apply F hij, Bool.not_false, Finset.mem_inter,
    SimpleGraph.mem_neighborFinset] at h01_in h10_in
  have hz_nadj_v0 : ∀ s₁ s₂ : Bool, ¬ G.Adj F.v₀ (zVert F i s₁ j s₂) := by
    intro s₁ s₂
    have hm := zVert_mem_gamma2 F hij s₁ s₂
    simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset, true_and] at hm
    push Not at hm
    exact hm.2
  have hz_nadj_edge : ∀ (s₁ s₂ : Bool) (k : Fin 7) (sk : Bool),
      (k = i ∧ sk = !s₁) ∨ (k = j ∧ sk = !s₂) → ¬ G.Adj (F.edge k sk) (zVert F i s₁ j s₂) := by
    intro s₁ s₂ k sk hks hadj
    have hmem : F.edge k sk ∈ G.neighborFinset (zVert F i s₁ j s₂) ∩ G.neighborFinset F.v₀ :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hadj),
        (SimpleGraph.mem_neighborFinset G _ _).mpr (F.edge_adj k sk)⟩
    rw [zVert_neighbors_in_N0 F hij s₁ s₂] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · have h' := Prod.mk.inj (F.edge_inj h1)
      rcases hks with ⟨rfl, hsk⟩ | ⟨rfl, _⟩
      · rw [hsk] at h'; cases s₁ <;> simp at h'
      · exact hij h'.1.symm
    · have h' := Prod.mk.inj (F.edge_inj h2)
      rcases hks with ⟨rfl, _⟩ | ⟨rfl, hsk⟩
      · exact hij h'.1
      · rw [hsk] at h'; cases s₂ <;> simp at h'
  have hz_nadj_t : ∀ s₁ s₂ : Bool, ¬ G.Adj (zVert F i s₁ j s₂) (zVert F i (!s₁) j (!s₂)) := by
    intro s₁ s₂ hadj
    rw [← zVert_t_apply F hij s₁ s₂] at hadj
    exact hz_nadj_v0 s₁ s₂ ((F.adj_t_iff _).mp hadj)
  have hf_adj_iff : ∀ p q : Fin 3 × Fin 3, G.Adj (fVal p) (fVal q) ↔ rook3.Adj p q := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
    fin_cases r₁ <;> fin_cases c₁ <;> fin_cases r₂ <;> fin_cases c₂
    all_goals
      dsimp only [fVal]
      constructor
      · intro h
        first
          | decide
          | exact (G.loopless.irrefl _ h).elim
          | exact (F.edge_not_adj_of_ne hij _ _ h).elim
          | exact (F.edge_not_adj_of_ne hij.symm _ _ h).elim
          | exact (hz_nadj_v0 _ _ h).elim
          | exact (hz_nadj_v0 _ _ (G.adj_symm h)).elim
          | exact (hz_nadj_t _ _ h).elim
          | exact (hz_nadj_edge _ _ _ _ (by simp) h).elim
          | exact (hz_nadj_edge _ _ _ _ (by simp) (G.adj_symm h)).elim
      · intro h
        first
          | exact absurd h (by decide)
          | exact F.edge_adj _ _
          | exact G.adj_symm (F.edge_adj _ _)
          | exact F.edge_adj_edge_same _ _
          | exact (zVert_spec F hij _ _).2.1
          | exact G.adj_symm (zVert_spec F hij _ _).2.1
          | exact (zVert_spec F hij _ _).2.2
          | exact G.adj_symm (zVert_spec F hij _ _).2.2
          | exact h01_in.1 | exact G.adj_symm h01_in.1
          | exact h01_in.2 | exact G.adj_symm h01_in.2
          | exact h10_in.1 | exact G.adj_symm h10_in.1
          | exact h10_in.2 | exact G.adj_symm h10_in.2
  let e : rook3 ≃g G.induce (candH F i j : Set V) :=
    { Equiv.ofBijective f hf_bij with
      map_rel_iff' := fun {p q} => hf_adj_iff p q }
  exact ⟨isInducedL23_of_iso_rook3 e, hstab⟩

/-- **Exact Bijection Theorem**: an induced `L_2(3)` subgraph `H` of Conway-99 is
`t`-stabilized if and only if `H = H_{ij}` for a unique pair `i < j : Fin 7` satisfying
`q_2(z_{(i,0),(j,0)}) = O_{ij}` (forcing `v₀ ∈ H`). -/
theorem involution_stabilized_L23_iff (H : Finset V) :
    (IsInducedL23 G H ∧ ∀ x ∈ H, t x ∈ H) ↔
      ∃! p : {p : Fin 7 × Fin 7 // p.1 < p.2},
        H = candH F p.1.1 p.1.2 ∧
        q2 G t (zVert F p.1.1 false p.1.2 false) = oppOrbit F p.1.1 p.1.2 := by
  constructor
  · rintro ⟨hH, hstab⟩
    have hv0_H : F.v₀ ∈ H := by
      by_contra hv0_not
      have heven : 2 ∣ H.card := by
        refine two_dvd_card_of_fpf_invol H.card H t rfl hstab (fun x _ => F.ht2 x) ?_
        intro x hx htx
        exact hv0_not (((F.fix_iff x).mp htx) ▸ hx)
      rw [hH.card_eq] at heven
      omega
    have hNxH_card : (G.neighborFinset F.v₀ ∩ H).card = 4 := hH.deg F.v₀ hv0_H
    let Iset : Finset (Fin 7) := Finset.univ.filter (fun i => F.edge i false ∈ H)
    have hIset_iff : ∀ i : Fin 7, ∀ s : Bool, F.edge i s ∈ H ↔ i ∈ Iset := by
      intro i s
      simp only [Iset, Finset.mem_filter, Finset.mem_univ, true_and]
      cases s
      · rfl
      · constructor
        · intro h; simpa [F.edge_swap i true] using hstab _ h
        · intro h; simpa [F.edge_swap i false] using hstab _ h
    have hN0_eq : G.neighborFinset F.v₀ ∩ H =
        (Iset ×ˢ (Finset.univ : Finset Bool)).image (Function.uncurry F.edge) := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
        and_true, Function.uncurry]
      constructor
      · rintro ⟨hwN, hwH⟩
        rw [F.neighborFinset_v0_eq] at hwN
        obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.mp hwN
        exact ⟨(i, s), (hIset_iff i s).mp hwH, rfl⟩
      · rintro ⟨⟨i, s⟩, hiI, rfl⟩
        exact ⟨(SimpleGraph.mem_neighborFinset G F.v₀ _).mpr (F.edge_adj i s),
          (hIset_iff i s).mpr hiI⟩
    have hIset_card : Iset.card = 2 := by
      have h4 := hNxH_card
      rw [hN0_eq, Finset.card_image_of_injective _ F.edge_inj, Finset.card_product,
        Finset.card_univ, Fintype.card_bool] at h4
      omega
    obtain ⟨i₀, j₀, hij₀, hIset_eq⟩ := Finset.card_eq_two.mp hIset_card
    obtain ⟨i, j, hij_lt, hI_pair⟩ : ∃ i j : Fin 7, i < j ∧ Iset = {i, j} := by
      rcases lt_or_gt_of_ne hij₀ with hlt | hgt
      · exact ⟨i₀, j₀, hlt, hIset_eq⟩
      · exact ⟨j₀, i₀, hgt, by rw [hIset_eq, Finset.pair_comm]⟩
    have hij_ne : i ≠ j := ne_of_lt hij_lt
    have hz_in_H : ∀ s₁ s₂ : Bool, zVert F i s₁ j s₂ ∈ H := by
      intro s₁ s₂
      have hiH : F.edge i s₁ ∈ H := (hIset_iff i s₁).mpr (by rw [hI_pair]; simp)
      have hjH : F.edge j s₂ ∈ H := (hIset_iff j s₂).mpr (by rw [hI_pair]; simp)
      have hne : F.edge i s₁ ≠ F.edge j s₂ := F.edge_ne_of_ne (fun h => hij_ne (Prod.mk.inj h).1)
      have hsub := commonNeighbors_subset_of_inducedL23 F.hG.srg hH hiH hjH hne
      obtain ⟨_, h1, h2⟩ := zVert_spec F hij_ne s₁ s₂
      exact hsub (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h1,
        (SimpleGraph.mem_neighborFinset G _ _).mpr h2⟩)
    have hcand_sub : candH F i j ⊆ H := by
      intro w hw
      simp only [candH, sameOrbit, oppOrbit, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hw
      rcases hw with ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)) | (rfl | rfl)
      · exact hv0_H
      · exact (hIset_iff i false).mpr (by rw [hI_pair]; simp)
      · exact (hIset_iff i true).mpr (by rw [hI_pair]; simp)
      · exact (hIset_iff j false).mpr (by rw [hI_pair]; simp)
      · exact (hIset_iff j true).mpr (by rw [hI_pair]; simp)
      · exact hz_in_H false false
      · exact hz_in_H true true
      · exact hz_in_H false true
      · exact hz_in_H true false
    have hH_eq : H = candH F i j :=
      (Finset.eq_of_subset_of_card_le hcand_sub (by rw [card_candH F hij_ne, hH.card_eq])).symm
    have hq2_eq : q2 G t (zVert F i false j false) = oppOrbit F i j := by
      let z00 := zVert F i false j false
      let z11 := zVert F i true j true
      have htz00 : t z00 = z11 := zVert_t_apply F hij_ne false false
      have hz00_G2 : z00 ∈ gamma2 G F.v₀ := zVert_mem_gamma2 F hij_ne false false
      have hz00_ne : z00 ≠ z11 := by
        intro h; have := (zVert_eq_iff F hij_ne hij_ne false false true true).mp h
        simp [hij_ne] at this
      have hq2_sub_H : q2 G t z00 ⊆ H := by
        dsimp only [q2]; rw [htz00]
        exact commonNeighbors_subset_of_inducedL23 F.hG.srg hH
          (hz_in_H false false) (hz_in_H true true) hz00_ne
      have hq2_sub_G2 : q2 G t z00 ⊆ gamma2 G F.v₀ := by
        obtain ⟨_, _, _, _, v₀', hfix', _, _, hq2p, _⟩ :=
          conway99_involution_unique F.hG t F.ht2 F.ht_ne
        have hv0_eq : v₀' = F.v₀ := (F.fix_iff v₀').mp ((hfix' v₀').mpr rfl)
        rw [hv0_eq] at hq2p
        exact (hq2p z00 hz00_G2).2.1
      have hq2_card : (q2 G t z00).card = 2 := by
        obtain ⟨_, _, _, _, v₀', hfix', _, _, hq2p, _⟩ :=
          conway99_involution_unique F.hG t F.ht2 F.ht_ne
        have hv0_eq : v₀' = F.v₀ := (F.fix_iff v₀').mp ((hfix' v₀').mpr rfl)
        rw [hv0_eq] at hq2p
        exact (hq2p z00 hz00_G2).1
      have hq2_sub_O : q2 G t z00 ⊆ oppOrbit F i j := by
        intro w hw
        have hwH : w ∈ candH F i j := hH_eq ▸ hq2_sub_H hw
        have hwG2 : w ∈ gamma2 G F.v₀ := hq2_sub_G2 hw
        simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset, true_and] at hwG2
        push Not at hwG2
        simp only [q2, htz00, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
        simp only [candH, sameOrbit, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hwH
        rcases hwH with ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)) | hO
        · exact (hwG2.1 rfl).elim
        · exact (hwG2.2 (F.edge_adj i false)).elim
        · exact (hwG2.2 (F.edge_adj i true)).elim
        · exact (hwG2.2 (F.edge_adj j false)).elim
        · exact (hwG2.2 (F.edge_adj j true)).elim
        · exact (G.loopless.irrefl _ hw.1).elim
        · exact (G.loopless.irrefl _ hw.2).elim
        · exact hO
      have hO_card : (oppOrbit F i j).card = 2 := by
        dsimp [oppOrbit]
        apply Finset.card_pair
        intro h; have := (zVert_eq_iff F hij_ne hij_ne false true true false).mp h
        simp [hij_ne] at this
      exact Finset.eq_of_subset_of_card_le hq2_sub_O (by rw [hq2_card, hO_card])
    refine ⟨⟨(i, j), hij_lt⟩, ⟨hH_eq, hq2_eq⟩, ?_⟩
    rintro ⟨⟨a, b⟩, hab_lt⟩ ⟨hH_ab, _⟩
    apply Subtype.ext
    have hEq_cand : candH F a b = candH F i j := hH_ab.symm.trans hH_eq
    have ha_in : F.edge a false ∈ candH F i j := by rw [← hEq_cand]; simp [candH]
    have hb_in : F.edge b false ∈ candH F i j := by rw [← hEq_cand]; simp [candH]
    have hmem_ij : ∀ k : Fin 7, F.edge k false ∈ candH F i j → k = i ∨ k = j := by
      intro k hk
      simp only [candH, sameOrbit, oppOrbit, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hk
      rcases hk with ((h | h | h | h | h) | (h | h)) | (h | h)
      · exact (F.edge_ne_v0 k false h).elim
      · exact Or.inl (Prod.mk.inj (F.edge_inj h)).1
      · exact Or.inl (Prod.mk.inj (F.edge_inj h)).1
      · exact Or.inr (Prod.mk.inj (F.edge_inj h)).1
      · exact Or.inr (Prod.mk.inj (F.edge_inj h)).1
      · exfalso
        have hm := zVert_mem_gamma2 F hij_ne false false
        simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset, true_and] at hm
        push Not at hm; exact hm.2 (h ▸ F.edge_adj k false)
      · exfalso
        have hm := zVert_mem_gamma2 F hij_ne true true
        simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset, true_and] at hm
        push Not at hm; exact hm.2 (h ▸ F.edge_adj k false)
      · exfalso
        have hm := zVert_mem_gamma2 F hij_ne false true
        simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset, true_and] at hm
        push Not at hm; exact hm.2 (h ▸ F.edge_adj k false)
      · exfalso
        have hm := zVert_mem_gamma2 F hij_ne true false
        simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset, true_and] at hm
        push Not at hm; exact hm.2 (h ▸ F.edge_adj k false)
    rcases hmem_ij a ha_in with rfl | rfl <;> rcases hmem_ij b hb_in with rfl | rfl
    · exact (lt_irrefl _ hab_lt).elim
    · rfl
    · exact (lt_asymm hij_lt hab_lt).elim
    · exact (lt_irrefl _ hab_lt).elim
  · rintro ⟨⟨⟨i, j⟩, hij_lt⟩, ⟨rfl, hq2_eq⟩, _⟩
    exact isInducedL23_candH_of_q2 F (ne_of_lt hij_lt) hq2_eq

/-- Every `t`-stabilized induced `L_2(3)` subgraph contains the unique fixed vertex `v₀`. -/
theorem v0_mem_of_involution_stabilized_L23 {H : Finset V}
    (hH : IsInducedL23 G H) (hstab : ∀ x ∈ H, t x ∈ H) :
    F.v₀ ∈ H := by
  obtain ⟨p, ⟨rfl, _⟩, _⟩ := (involution_stabilized_L23_iff F H).mp ⟨hH, hstab⟩
  simp [candH]

/-- **Tight-Subgraph Clause Soundness**:
When `H_{ij}` is an induced `L_2(3)` (i.e., `q_2(S_{ij}) = O_{ij}`), any vertex
`u = zVert (a, s_a) (b, s_b) ∉ S_{ij} ∪ O_{ij}` has:
* `0` neighbors in `S_{ij} ∪ O_{ij}` if `{a, b} ∩ {i, j} ≠ ∅`, and
* `1` neighbor in `S_{ij} ∪ O_{ij}` if `{a, b} ∩ {i, j} = ∅`. -/
theorem tight_subgraph_clause_soundness {i j a b : Fin 7}
    (hij : i < j) (hab : a ≠ b) (sa sb : Bool)
    (hq2 : q2 G t (zVert F i false j false) = oppOrbit F i j)
    (hnot : zVert F a sa b sb ∉ sameOrbit F i j ∪ oppOrbit F i j) :
    let u := zVert F a sa b sb
    ((a = i ∨ a = j ∨ b = i ∨ b = j) →
      (G.neighborFinset u ∩ (sameOrbit F i j ∪ oppOrbit F i j)).card = 0) ∧
    ((a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j) →
      (G.neighborFinset u ∩ (sameOrbit F i j ∪ oppOrbit F i j)).card = 1) := by
  have hij_ne : i ≠ j := ne_of_lt hij
  have hH : IsInducedL23 G (candH F i j) := (isInducedL23_candH_of_q2 F hij_ne hq2).1
  set u := zVert F a sa b sb
  have hu_G2 : u ∈ gamma2 G F.v₀ := zVert_mem_gamma2 F hab sa sb
  have hu_G2_props : u ≠ F.v₀ ∧ ¬ G.Adj F.v₀ u := by
    have hm := hu_G2
    simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset, true_and] at hm
    push Not at hm
    exact hm
  let B : Finset V := {F.v₀, F.edge i false, F.edge i true, F.edge j false, F.edge j true}
  let SO : Finset V := sameOrbit F i j ∪ oppOrbit F i j
  have hcand_eq : candH F i j = B ∪ SO := by
    ext w; simp [candH, B, SO, Finset.mem_union]
  have hdisj_BSO : Disjoint B SO := by
    rw [Finset.disjoint_left]
    intro w hwB hwSO
    have hnot_in_B : ∀ s₁ s₂ : Bool, zVert F i s₁ j s₂ ∉ B := by
      intro s₁ s₂ hmem
      have hm := zVert_mem_gamma2 F hij_ne s₁ s₂
      simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        SimpleGraph.mem_neighborFinset, true_and] at hm
      push Not at hm
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h
      · exact hm.1 h
      · exact hm.2 (h ▸ F.edge_adj i false)
      · exact hm.2 (h ▸ F.edge_adj i true)
      · exact hm.2 (h ▸ F.edge_adj j false)
      · exact hm.2 (h ▸ F.edge_adj j true)
    simp only [SO, sameOrbit, oppOrbit, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hwSO
    rcases hwSO with (rfl | rfl) | (rfl | rfl)
    · exact hnot_in_B false false hwB
    · exact hnot_in_B true true hwB
    · exact hnot_in_B false true hwB
    · exact hnot_in_B true false hwB
  have hu_notH : u ∉ candH F i j := by
    rw [hcand_eq, Finset.mem_union]
    rintro (huB | huSO)
    · simp only [B, Finset.mem_insert, Finset.mem_singleton] at huB
      rcases huB with h | h | h | h | h
      · exact hu_G2_props.1 h
      · exact hu_G2_props.2 (h ▸ F.edge_adj i false)
      · exact hu_G2_props.2 (h ▸ F.edge_adj i true)
      · exact hu_G2_props.2 (h ▸ F.edge_adj j false)
      · exact hu_G2_props.2 (h ▸ F.edge_adj j true)
    · exact hnot huSO
  have htight : (G.neighborFinset u ∩ candH F i j).card = 1 :=
    tight_subgraph_eq_one F.hG hH hu_notH
  have hsplit : (G.neighborFinset u ∩ B).card + (G.neighborFinset u ∩ SO).card = 1 := by
    have hdisj' : Disjoint (G.neighborFinset u ∩ B) (G.neighborFinset u ∩ SO) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_BSO
    rw [← Finset.card_union_of_disjoint hdisj', ← Finset.inter_union_distrib_left,
      ← hcand_eq, htight]
  obtain ⟨_, hua, hub⟩ := zVert_spec F hab sa sb
  constructor
  · intro hinter
    have hpos : 0 < (G.neighborFinset u ∩ B).card := by
      rw [Finset.card_pos]
      rcases hinter with rfl | rfl | rfl | rfl
      · refine ⟨F.edge a sa, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hua), ?_⟩⟩
        cases sa <;> simp [B]
      · refine ⟨F.edge a sa, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hua), ?_⟩⟩
        cases sa <;> simp [B]
      · refine ⟨F.edge b sb, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hub), ?_⟩⟩
        cases sb <;> simp [B]
      · refine ⟨F.edge b sb, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hub), ?_⟩⟩
        cases sb <;> simp [B]
    change (G.neighborFinset u ∩ SO).card = 0
    omega
  · rintro ⟨hai, haj, hbi, hbj⟩
    have hempty : G.neighborFinset u ∩ B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨huw, hwB⟩
      have huw_adj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp huw
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hwB
      rcases hwB with rfl | rfl | rfl | rfl | rfl
      · exact hu_G2_props.2 (G.adj_symm huw_adj)
      all_goals
        have hmem : _ ∈ G.neighborFinset u ∩ G.neighborFinset F.v₀ :=
          Finset.mem_inter.mpr ⟨huw, (SimpleGraph.mem_neighborFinset G _ _).mpr (F.edge_adj _ _)⟩
        rw [zVert_neighbors_in_N0 F hab sa sb] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · have := (Prod.mk.inj (F.edge_inj h1)).1
          first | exact hai this.symm | exact haj this.symm
        · have := (Prod.mk.inj (F.edge_inj h2)).1
          first | exact hbi this.symm | exact hbj this.symm
    rw [hempty, Finset.card_empty] at hsplit
    change (G.neighborFinset u ∩ SO).card = 1
    omega

end FrameProperties

section K7Turan

/-- **Combinatorial `K_7` Turán Lemma**:
Any simple graph `K` on `Fin 7` with a universal vertex `u` whose 6 remaining vertices
avoid `P_3` (i.e., `K` avoids `K_{1,6} ∪ P_3` centered at `u`) has at most `9` edges. -/
theorem k7_turan_universal_avoid_P3 (K : SimpleGraph (Fin 7)) [DecidableRel K.Adj]
    (u : Fin 7) (_huniv : ∀ v : Fin 7, v ≠ u → K.Adj u v)
    (hnoP3 : ∀ a b c : Fin 7, a ≠ u → b ≠ u → c ≠ u → a ≠ c → ¬ (K.Adj a b ∧ K.Adj b c)) :
    K.edgeFinset.card ≤ 9 := by
  let S : Finset (Fin 7) := Finset.univ.erase u
  have hS_card : S.card = 6 := by
    have h := Finset.card_erase_add_one (Finset.mem_univ u)
    rw [Finset.card_univ, Fintype.card_fin] at h
    change S.card + 1 = 7 at h
    omega
  -- Every `b ∈ S` has at most `1` neighbor in `S`
  have hdeg_S : ∀ b ∈ S, (K.neighborFinset b ∩ S).card ≤ 1 := by
    intro b hb
    have hbu : b ≠ u := (Finset.mem_erase.mp hb).1
    by_contra hgt
    have h1lt : 1 < (K.neighborFinset b ∩ S).card := by omega
    obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.mp h1lt
    simp only [S, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
      Finset.mem_univ, and_true] at ha hc
    exact hnoP3 a b c ha.2 hbu hc.2 hac ⟨K.adj_symm ha.1, hc.1⟩
  -- Therefore every `b ∈ S` has total degree at most `2`
  have hdeg_le2 : ∀ b ∈ S, K.degree b ≤ 2 := by
    intro b hb
    have hsub : K.neighborFinset b ⊆ insert u (K.neighborFinset b ∩ S) := by
      intro w hw
      by_cases hwu : w = u
      · exact Finset.mem_insert.mpr (Or.inl hwu)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr
          ⟨hw, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩))
    have h1 : K.degree b ≤ (insert u (K.neighborFinset b ∩ S)).card :=
      Finset.card_le_card hsub
    have h2 : (insert u (K.neighborFinset b ∩ S)).card ≤ (K.neighborFinset b ∩ S).card + 1 :=
      Finset.card_insert_le _ _
    have h3 := hdeg_S b hb
    omega
  have hdeg_u : K.degree u ≤ 6 := by
    have hsub : K.neighborFinset u ⊆ S := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
      intro hwu; rw [hwu] at hw
      exact K.loopless.irrefl u ((SimpleGraph.mem_neighborFinset K u u).mp hw)
    exact (Finset.card_le_card hsub).trans_eq hS_card
  have hsum_deg : ∑ x : Fin 7, K.degree x ≤ 18 := by
    have hsplit : ∑ x : Fin 7, K.degree x = K.degree u + ∑ x ∈ S, K.degree x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hS_sum : ∑ x ∈ S, K.degree x ≤ 12 := by
      calc ∑ x ∈ S, K.degree x ≤ ∑ _x ∈ S, 2 := Finset.sum_le_sum hdeg_le2
        _ = 12 := by rw [Finset.sum_const, smul_eq_mul, hS_card]
    omega
  have hhand := K.sum_degrees_eq_twice_card_edges
  omega

end K7Turan

end Graphs.Conway99

