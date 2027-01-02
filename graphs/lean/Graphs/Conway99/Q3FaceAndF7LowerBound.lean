import Graphs.Conway99.Q3Rayleigh
import Graphs.Conway99.Lambda44TriangleLattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 `Q₃` Prism-Face Blocking Bound & Elementary `𝔽₇`-Rank Lower Bound (`14 / 15`) (`#1551` Mission B)

Formalizes both elementary zero-symmetry theorems from `#1551` Mission B in pure combinatorial /
finite-field (`ZMod 7`) arithmetic (**zero floating point, zero `ℝ`, zero symmetry, zero
`#L₂(3) = 0`, zero `native_decide`, zero `sorry`, zero extra axioms, zero edits to existing
proofs**):

1. **`Q₃` Prism-Face Blocking Bound (`#1551` Mission B1):**
   On ANY induced `H ≅ Q₃` (`e : q3 ≃g G.induce H`) inside ANY Conway-99 graph `G`:
   - **`conway99_q3_e12_deg_a8_le_four_and_face_blocking`:**
     - Unconditionally, every `y ∈ q3E12Set H e` has `(G.neighborFinset y ∩ q3A8Set H e).card ≤ 4`
       (the `4` vertices of `A₈` whose antipodal pair hits `attachSetQ3 e y` are blocked by `λ = 1`);
     - Whenever `x, y ∈ q3E12Set H e` form a **prism-face edge** (`G.Adj x y` with
       `IsQ3FaceOpposite (attachSetQ3 e x) (attachSetQ3 e y)`, i.e., `x` and `y` attach to opposite
       edges of a `C₄` face of `Q₃`), `μ = 2` is saturated on both endpoints of `x`'s edge against
       `y` (and symmetrically), blocking **ALL `4`** remaining `A₈` candidates:
       **`(G.neighborFinset x ∩ q3A8Set H e).card = 0 ∧ (G.neighborFinset y ∩ q3A8Set H e).card = 0`**!
   - **`conway99_q3_prism_face_blocking_bound`:**
     - Letting `q3FaceActiveE12 H e` be the vertices of `q3E12Set H e` incident to at least one
       prism-face edge (`v_{face} = (q3FaceActiveE12 H e).card`), proves
       **`dirEdgeCount G (q3A8Set H e) (q3E12Set H e) ≤ 4 * (12 - (q3FaceActiveE12 H e).card)`**
       (strictly beating `Q3Rayleigh`'s `b ≤ 17` whenever `v_{face} ≥ 8`);
     - If all `12` prism-face edges are present (`q3FaceEdgeCount H e = 12`), then
       `v_{face} = 12` and **`dirEdgeCount G (q3A8Set H e) (q3E12Set H e) = 0`**!

2. **Elementary `𝔽₇`-Rank Lower Bound (`#1551` Mission B2, extending `Lambda44TriangleLattice.lean`):**
   For **ANY** vertex `v₀ : V` in **ANY** Conway-99 graph `G`:
   - **`conway99_f7_nbhd_gram_rank_eq_14`:**
     Because `G_v mod 7` has entries `0` (diagonal), `-1` (adjacent), and `+1` (non-adjacent)
     and `N(v₀) ≅ 7 K₂`, the `14 × 14` open-neighborhood restriction `G_v|_{N(v₀)} mod 7` is
     **invertible** (`ker = ⊥`, exact rank `14`), and the `15 × 15` closed-neighborhood restriction
     `G_v|_{N[v₀]} mod 7` has a `1`-dimensional kernel spanned by `(4, 1¹⁴)`, giving exact
     **`rank_{𝔽₇}(G_v|_{N(v₀)}) = 14`** and **`rank_{𝔽₇}(G_v|_{N[v₀]}) = 14`**!
   - **`conway99_f7_rank_lower_bound_14_15`:**
     Combining with `conway99_lambda44_mod_p_identities_and_ranks` (`Lambda44TriangleLattice.lean`)
     proves unconditionally:
     **`14 ≤ rank_{𝔽₇}(G_v)`**, **`14 ≤ rank_{𝔽₇}(G_T)`**, and **`15 ≤ rank_{𝔽₇}(A - 3 I)`**!
-/

open scoped BigOperators Matrix
open Matrix SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: `Q₃` Prism-Face Blocking Bound (`#1551` Mission B1) -/

section Q3PrismFace

/-- Two `2`-subsets `S₁, S₂ ⊆ Fin 8` are opposite edges of a `4`-face of `Q₃`:
they are disjoint cube edges whose endpoints match across the face (`∃ u₁ ∈ S₁, v₁ ∈ S₁, u₂ ∈ S₂,
v₂ ∈ S₂`, `S₁ = {u₁, v₁}`, `S₂ = {u₂, v₂}`, `q3.Adj u₁ v₁`, `q3.Adj u₂ v₂`, `q3.Adj u₁ u₂`, `q3.Adj v₁ v₂`). -/
def IsQ3FaceOpposite (S₁ S₂ : Finset (Fin 8)) : Prop :=
  Disjoint S₁ S₂ ∧
  ∃ u₁ ∈ S₁, ∃ v₁ ∈ S₁, ∃ u₂ ∈ S₂, ∃ v₂ ∈ S₂,
    S₁ = {u₁, v₁} ∧ S₂ = {u₂, v₂} ∧
    q3.Adj u₁ v₁ ∧ q3.Adj u₂ v₂ ∧ q3.Adj u₁ u₂ ∧ q3.Adj v₁ v₂

instance instDecidableIsQ3FaceOpposite (S₁ S₂ : Finset (Fin 8)) :
    Decidable (IsQ3FaceOpposite S₁ S₂) := by
  unfold IsQ3FaceOpposite; infer_instance

private lemma q3FaceOpposite_symm {S₁ S₂ : Finset (Fin 8)} (h : IsQ3FaceOpposite S₁ S₂) :
    IsQ3FaceOpposite S₂ S₁ := by
  rcases h with ⟨hdisj, u₁, hu₁, v₁, hv₁, u₂, hu₂, v₂, hv₂, h1, h2, ha1, ha2, hc1, hc2⟩
  exact ⟨hdisj.symm, u₂, hu₂, v₂, hv₂, u₁, hu₁, v₁, hv₁, h2, h1, ha2, ha1, hc1.symm, hc2.symm⟩

/-- Every antipodal pair `q3Antipode4 j` either intersects `S₂` OR intersects `S₁` whenever
`IsQ3FaceOpposite S₁ S₂`! -/
private lemma q3_antipode_hits_face_edge :
    ∀ (k₁ k₂ : Fin 12) (j : Fin 4),
      IsQ3FaceOpposite (q3Edge12 k₁) (q3Edge12 k₂) →
      (∃ u ∈ q3Edge12 k₂, u ∈ q3Antipode4 j) ∨ (∃ u ∈ q3Edge12 k₁, u ∈ q3Antipode4 j) := by
  decide

/-- For every cube edge `q3Edge12 k`, exact `2` of the `4` antipodal pairs are disjoint from `q3Edge12 k`. -/
private lemma q3_disj_antipode_count :
    ∀ k : Fin 12,
      ((Finset.univ : Finset (Fin 4)).filter fun j => Disjoint (q3Edge12 k) (q3Antipode4 j)).card = 2 := by
  decide

/-- Every cube edge `q3Edge12 k` has exact `2` opposite face-mate edges in `Fin 12`. -/
private lemma q3_face_mate_count :
    ∀ k : Fin 12,
      ((Finset.univ : Finset (Fin 12)).filter fun k' =>
        IsQ3FaceOpposite (q3Edge12 k) (q3Edge12 k')).card = 2 := by
  decide

private lemma q3_edge12_adj :
    ∀ (k : Fin 12) (u : Fin 8), u ∈ q3Edge12 k →
      ∃ v ∈ q3Edge12 k, v ≠ u ∧ q3.Adj u v := by
  decide

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Vertices of `q3E12Set H e` incident to at least one prism-face edge inside `q3E12Set H e`. -/
def q3FaceActiveE12 (H : Finset V) (e : q3 ≃g G.induce (H : Set V)) : Finset V :=
  (q3E12Set H e).filter fun y =>
    ∃ x ∈ q3E12Set H e, G.Adj x y ∧ IsQ3FaceOpposite (attachSetQ3 e x) (attachSetQ3 e y)

/-- Number of undirected prism-face edges `c_{face}` inside `q3E12Set H e`
(counted as half the directed prism-face pairs `(x, y) ∈ E₁₂ × E₁₂`). -/
def q3FaceDirEdgeCount (H : Finset V) (e : q3 ≃g G.induce (H : Set V)) : ℕ :=
  ((q3E12Set H e ×ˢ q3E12Set H e).filter fun p =>
    G.Adj p.1 p.2 ∧ IsQ3FaceOpposite (attachSetQ3 e p.1) (attachSetQ3 e p.2)).card

/-- Number of undirected prism-face edges `c_{face} = q3FaceDirEdgeCount / 2 ≤ 12`. -/
def q3FaceEdgeCount (H : Finset V) (e : q3 ≃g G.induce (H : Set V)) : ℕ :=
  q3FaceDirEdgeCount H e / 2

private lemma q3_attachClass_mem_iff {H : Finset V} (e : q3 ≃g G.induce (H : Set V))
    {S : Finset (Fin 8)} {w : V} :
    w ∈ attachClassQ3 H e S ↔ w ∉ H ∧ attachSetQ3 e w = S := by
  simp [attachClassQ3]

omit [Fintype V] [DecidableEq V] in
private lemma q3_adj_of_mem_attachSet {H : Finset V} (e : q3 ≃g G.induce (H : Set V))
    {w : V} {u : Fin 8} (hu : u ∈ attachSetQ3 e w) : G.Adj w (e u).1 :=
  (Finset.mem_filter.mp hu).2

omit [Fintype V] [DecidableEq V] in
private lemma q3_nadj_of_notMem_attachSet {H : Finset V} (e : q3 ≃g G.induce (H : Set V))
    {w : V} {u : Fin 8} (hu : u ∉ attachSetQ3 e w) : ¬ G.Adj w (e u).1 := fun hadj =>
  hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)

/-- If `a ∈ q3A8Set H e` and `y ∈ q3E12Set H e` share a cube neighbor `u ∈ attachSetQ3 e y ∩ attachSetQ3 e a`,
then `¬ G.Adj a y` by `λ = 1` on `y ~ e u` (`e v ∈ H` vs `a ∉ H`). -/
private lemma q3_a8_nadj_e12_of_shared_vertex (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) {a y : V}
    (ha_notH : a ∉ H) {k : Fin 12} (hy : attachSetQ3 e y = q3Edge12 k)
    {u : Fin 8} (hu_y : u ∈ q3Edge12 k) (hu_a : u ∈ attachSetQ3 e a) :
    ¬ G.Adj a y := by
  intro hadj
  obtain ⟨v, hv_k, _, huv⟩ := q3_edge12_adj k u hu_y
  have hy_u : G.Adj y (e u).1 := q3_adj_of_mem_attachSet e (hy ▸ hu_y)
  have hy_v : G.Adj y (e v).1 := q3_adj_of_mem_attachSet e (hy ▸ hv_k)
  have ha_u : G.Adj a (e u).1 := q3_adj_of_mem_attachSet e hu_a
  have huv_G : G.Adj (e u).1 (e v).1 := e.map_rel_iff.mpr huv
  have heq := (triMate_eq_of_adj hG.srg hy_u (G.adj_symm hadj) (G.adj_symm ha_u)).trans
    (triMate_eq_of_adj hG.srg hy_u hy_v huv_G).symm
  exact ha_notH (heq ▸ (e v).2)

/-- **Theorem 1 (`conway99_q3_e12_deg_a8_le_four_and_face_blocking` — `Q₃` `A₈`-Degree Cap & Prism-Face Blocking):**
For **ANY** induced `H ≅ Q₃` (`e : q3 ≃g G.induce H`) inside **ANY** Conway-99 graph `G`:
1. Every `y ∈ q3E12Set H e` satisfies **`(G.neighborFinset y ∩ q3A8Set H e).card ≤ 4`**;
2. For any prism-face edge `x, y ∈ q3E12Set H e` (`G.Adj x y`,
   `IsQ3FaceOpposite (attachSetQ3 e x) (attachSetQ3 e y)`):
   **`(G.neighborFinset x ∩ q3A8Set H e).card = 0 ∧ (G.neighborFinset y ∩ q3A8Set H e).card = 0`**. -/
theorem conway99_q3_e12_deg_a8_le_four_and_face_blocking (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) :
    (∀ y ∈ q3E12Set H e, (G.neighborFinset y ∩ q3A8Set H e).card ≤ 4) ∧
    (∀ x ∈ q3E12Set H e, ∀ y ∈ q3E12Set H e,
      G.Adj x y → IsQ3FaceOpposite (attachSetQ3 e x) (attachSetQ3 e y) →
      (G.neighborFinset x ∩ q3A8Set H e).card = 0 ∧
      (G.neighborFinset y ∩ q3A8Set H e).card = 0) := by
  obtain ⟨_, _, _, _, _, hcard_a8_j, _, _⟩ := conway99_q3_unique_outer_profile hG e
  have hface_one : ∀ x ∈ q3E12Set H e, ∀ y ∈ q3E12Set H e,
      G.Adj x y → IsQ3FaceOpposite (attachSetQ3 e x) (attachSetQ3 e y) →
      (G.neighborFinset y ∩ q3A8Set H e).card = 0 := by
    intro x hx y hy hxy hface
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rcases Finset.mem_inter.mp ha with ⟨haN, haA8⟩
    have hay : G.Adj a y := G.adj_symm ((SimpleGraph.mem_neighborFinset G _ _).mp haN)
    obtain ⟨k₁, _, hx_k1⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨k₂, _, hy_k2⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨j, _, ha_j⟩ := Finset.mem_biUnion.mp haA8
    obtain ⟨hx_notH, hx_att⟩ := (q3_attachClass_mem_iff e).mp hx_k1
    obtain ⟨hy_notH, hy_att⟩ := (q3_attachClass_mem_iff e).mp hy_k2
    obtain ⟨ha_notH, ha_att⟩ := (q3_attachClass_mem_iff e).mp ha_j
    rw [hx_att, hy_att] at hface
    rcases q3_antipode_hits_face_edge k₁ k₂ j hface with ⟨u, hu2, huj⟩ | ⟨u, hu1, huj⟩
    · exact q3_a8_nadj_e12_of_shared_vertex hG e ha_notH hy_att hu2 (ha_att.symm ▸ huj) hay
    · -- `u ∈ q3Edge12 k₁ ∩ q3Antipode4 j`: `{e u', x, a}` are `3` distinct common neighbors of non-adjacent `(e u, y)`!
      rcases hface with ⟨hdisj, u₁, _, v₁, _, u₂, _, v₂, _, hk1_eq, hk2_eq, _, _, hc1, hc2⟩
      have hu_n2 : u ∉ q3Edge12 k₂ := Finset.disjoint_left.mp hdisj hu1
      have hne_uy : (e u).1 ≠ y := fun h => hy_notH (h ▸ (e u).2)
      have hnadj_uy : ¬ G.Adj (e u).1 y := fun h =>
        q3_nadj_of_notMem_attachSet e (hy_att.symm ▸ hu_n2) (G.adj_symm h)
      have hcn2 : (G.neighborFinset (e u).1 ∩ G.neighborFinset y).card = 2 :=
        hG.srg.nonadj_common hne_uy hnadj_uy
      -- Pick the face-neighbor `u' ∈ q3Edge12 k₂` adjacent to `u` in `Q₃`
      have hu_in : u ∈ ({u₁, v₁} : Finset (Fin 8)) := hk1_eq ▸ hu1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
      have hex_u' : ∃ u' ∈ q3Edge12 k₂, q3.Adj u u' := by
        rcases hu_in with rfl | rfl
        · exact ⟨u₂, hk2_eq.symm ▸ by simp, hc1⟩
        · exact ⟨v₂, hk2_eq.symm ▸ by simp, hc2⟩
      obtain ⟨u', hu'_k2, huu'⟩ := hex_u'
      have hsub3 : ({(e u').1, x, a} : Finset V) ⊆
          G.neighborFinset (e u).1 ∩ G.neighborFinset y := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (e.map_rel_iff.mpr huu'),
             (SimpleGraph.mem_neighborFinset G _ _).mpr (q3_adj_of_mem_attachSet e (hy_att ▸ hu'_k2))⟩
        · exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm (q3_adj_of_mem_attachSet e (hx_att ▸ hu1))),
             (SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hxy)⟩
        · exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm (q3_adj_of_mem_attachSet e (ha_att ▸ huj))),
             (SimpleGraph.mem_neighborFinset G _ _).mpr (G.adj_symm hay)⟩
      have hne1 : (e u').1 ≠ x := fun h => hx_notH (h ▸ (e u').2)
      have hne2 : (e u').1 ≠ a := fun h => ha_notH (h ▸ (e u').2)
      have hne3 : x ≠ a := fun h => by
        have hEq : q3Edge12 k₁ = q3Antipode4 j := by rw [← hx_att, ← ha_att, h]
        have := (by decide : ∀ (a : Fin 12) (b : Fin 4), q3Edge12 a ≠ q3Antipode4 b) k₁ j
        exact this hEq
      have hcard3 : ({(e u').1, x, a} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
      have hle := Finset.card_le_card hsub3
      omega
  refine ⟨?_, fun x hx y hy hxy hface =>
    ⟨hface_one y hy x hx (G.adj_symm hxy) (q3FaceOpposite_symm hface),
     hface_one x hx y hy hxy hface⟩⟩
  -- Unconditional `deg_{A₈}(y) ≤ 4` for every `y ∈ q3E12Set H e`
  intro y hy
  obtain ⟨k, _, hy_k⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨_, hy_att⟩ := (q3_attachClass_mem_iff e).mp hy_k
  let Jdisj : Finset (Fin 4) := Finset.univ.filter fun j => Disjoint (q3Edge12 k) (q3Antipode4 j)
  have hsub : G.neighborFinset y ∩ q3A8Set H e ⊆
      Jdisj.biUnion fun j => attachClassQ3 H e (q3Antipode4 j) := by
    intro a ha
    rcases Finset.mem_inter.mp ha with ⟨haN, haA8⟩
    have hay : G.Adj a y := G.adj_symm ((SimpleGraph.mem_neighborFinset G _ _).mp haN)
    obtain ⟨j, _, ha_j⟩ := Finset.mem_biUnion.mp haA8
    obtain ⟨ha_notH, ha_att⟩ := (q3_attachClass_mem_iff e).mp ha_j
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ha_j⟩
    refine Finset.disjoint_left.mpr fun u hu_k hu_j => ?_
    exact q3_a8_nadj_e12_of_shared_vertex hG e ha_notH hy_att hu_k (ha_att.symm ▸ hu_j) hay
  calc (G.neighborFinset y ∩ q3A8Set H e).card
      ≤ (Jdisj.biUnion fun j => attachClassQ3 H e (q3Antipode4 j)).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Jdisj, (attachClassQ3 H e (q3Antipode4 j)).card := Finset.card_biUnion_le
    _ = ∑ _j ∈ Jdisj, 2 := Finset.sum_congr rfl fun j _ => hcard_a8_j j
    _ = 4 := by rw [Finset.sum_const, smul_eq_mul, q3_disj_antipode_count k]

/-- **Theorem 2 (`conway99_q3_prism_face_blocking_bound` — Global `Q₃` Prism-Face `E(A₈, E₁₂)` Cut):**
For **ANY** induced `H ≅ Q₃` (`e : q3 ≃g G.induce H`) inside **ANY** Conway-99 graph `G`:
1. `q3FaceEdgeCount H e ≤ 12` and `(q3FaceActiveE12 H e).card ≤ 12`;
2. **`dirEdgeCount G (q3A8Set H e) (q3E12Set H e) ≤ 4 * (12 - (q3FaceActiveE12 H e).card)`**;
3. If `q3FaceEdgeCount H e = 12` (all `12` prism-face edges present), then
   `(q3FaceActiveE12 H e).card = 12` and **`dirEdgeCount G (q3A8Set H e) (q3E12Set H e) = 0`**. -/
theorem conway99_q3_prism_face_blocking_bound (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) :
    q3FaceEdgeCount H e ≤ 12 ∧
    (q3FaceActiveE12 H e).card ≤ 12 ∧
    dirEdgeCount G (q3A8Set H e) (q3E12Set H e) ≤ 4 * (12 - (q3FaceActiveE12 H e).card) ∧
    (q3FaceEdgeCount H e = 12 →
      (q3FaceActiveE12 H e).card = 12 ∧ dirEdgeCount G (q3A8Set H e) (q3E12Set H e) = 0) := by
  obtain ⟨_, _, _, hcard_k, hE12_card, _, _, _⟩ := conway99_q3_unique_outer_profile hG e
  have hblock := conway99_q3_e12_deg_a8_le_four_and_face_blocking hG e
  have hact_sub : q3FaceActiveE12 H e ⊆ q3E12Set H e := Finset.filter_subset _ _
  have hact_le12 : (q3FaceActiveE12 H e).card ≤ 12 :=
    (Finset.card_le_card hact_sub).trans hE12_card.le
  -- Bound `q3FaceDirEdgeCount H e ≤ 2 * (q3FaceActiveE12 H e).card` (each `y ∈ E₁₂` has `≤ 2` face-mates!)
  have hdir_le_2act : q3FaceDirEdgeCount H e ≤ 2 * (q3FaceActiveE12 H e).card := by
    have hdeg_le2 : ∀ y ∈ q3FaceActiveE12 H e,
        ((q3E12Set H e).filter fun x =>
          G.Adj x y ∧ IsQ3FaceOpposite (attachSetQ3 e x) (attachSetQ3 e y)).card ≤ 2 := by
      intro y hy
      have hyE := hact_sub hy
      obtain ⟨k₂, _, hy_k2⟩ := Finset.mem_biUnion.mp hyE
      have hy_att := ((q3_attachClass_mem_iff e).mp hy_k2).2
      let M : Finset (Fin 12) := Finset.univ.filter fun k₁ =>
        IsQ3FaceOpposite (q3Edge12 k₁) (q3Edge12 k₂)
      have hsub : ((q3E12Set H e).filter fun x =>
            G.Adj x y ∧ IsQ3FaceOpposite (attachSetQ3 e x) (attachSetQ3 e y)) ⊆
          M.biUnion fun k₁ => attachClassQ3 H e (q3Edge12 k₁) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxE, _, hface⟩
        obtain ⟨k₁, _, hx_k1⟩ := Finset.mem_biUnion.mp hxE
        have hx_att := ((q3_attachClass_mem_iff e).mp hx_k1).2
        rw [hx_att, hy_att] at hface
        exact Finset.mem_biUnion.mpr ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hface⟩, hx_k1⟩
      calc ((q3E12Set H e).filter fun x =>
              G.Adj x y ∧ IsQ3FaceOpposite (attachSetQ3 e x) (attachSetQ3 e y)).card
          ≤ (M.biUnion fun k₁ => attachClassQ3 H e (q3Edge12 k₁)).card := Finset.card_le_card hsub
        _ ≤ ∑ k₁ ∈ M, (attachClassQ3 H e (q3Edge12 k₁)).card := Finset.card_biUnion_le
        _ = ∑ _k₁ ∈ M, 1 := Finset.sum_congr rfl fun k₁ _ => hcard_k k₁
        _ = 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one]
            have hMeq : M = (Finset.univ : Finset (Fin 12)).filter
                (fun k₁ => IsQ3FaceOpposite (q3Edge12 k₂) (q3Edge12 k₁)) := by
              ext k₁; simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨q3FaceOpposite_symm, q3FaceOpposite_symm⟩
            rw [hMeq, q3_face_mate_count k₂]
    -- Fiber over `p.2 ∈ q3FaceActiveE12 H e`
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (q3E12Set H e ×ˢ q3E12Set H e).filter fun p =>
        G.Adj p.1 p.2 ∧ IsQ3FaceOpposite (attachSetQ3 e p.1) (attachSetQ3 e p.2))
      (t := q3FaceActiveE12 H e) (f := Prod.snd) (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpP, hadj, hface⟩
        rcases Finset.mem_product.mp hpP with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨h2, p.1, h1, hadj, hface⟩)
    have hfib_le : ∀ y ∈ q3FaceActiveE12 H e,
        (((q3E12Set H e ×ˢ q3E12Set H e).filter fun p =>
            G.Adj p.1 p.2 ∧ IsQ3FaceOpposite (attachSetQ3 e p.1) (attachSetQ3 e p.2)).filter
            fun p => p.2 = y).card ≤ 2 := by
      intro y hy
      have hbij : (((q3E12Set H e ×ˢ q3E12Set H e).filter fun p =>
              G.Adj p.1 p.2 ∧ IsQ3FaceOpposite (attachSetQ3 e p.1) (attachSetQ3 e p.2)).filter
              fun p => p.2 = y).card =
          ((q3E12Set H e).filter fun x =>
              G.Adj x y ∧ IsQ3FaceOpposite (attachSetQ3 e x) (attachSetQ3 e y)).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp1, rfl⟩
          rcases Finset.mem_filter.mp hp1 with ⟨hpP, hadj, hface⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpP).1, hadj, hface⟩
        · intro p₁ hp₁ p₂ hp₂ h1
          exact Prod.ext h1 ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxE, hadj, hface⟩
          exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hxE, hact_sub hy⟩, hadj, hface⟩, rfl⟩, rfl⟩
      rw [hbij]; exact hdeg_le2 y hy
    calc q3FaceDirEdgeCount H e
        = ∑ y ∈ q3FaceActiveE12 H e,
            (((q3E12Set H e ×ˢ q3E12Set H e).filter fun p =>
              G.Adj p.1 p.2 ∧ IsQ3FaceOpposite (attachSetQ3 e p.1) (attachSetQ3 e p.2)).filter
              fun p => p.2 = y).card := hfib
      _ ≤ ∑ _y ∈ q3FaceActiveE12 H e, 2 := Finset.sum_le_sum hfib_le
      _ = 2 * (q3FaceActiveE12 H e).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hc_le12 : q3FaceEdgeCount H e ≤ 12 := by
    unfold q3FaceEdgeCount; omega
  -- Main bound: `dirEdgeCount G A₈ E₁₂ = dirEdgeCount G E₁₂ A₈ ≤ 4 * (12 - v_{face})`
  have hcomm : dirEdgeCount G (q3A8Set H e) (q3E12Set H e) =
      dirEdgeCount G (q3E12Set H e) (q3A8Set H e) := by
    have hr : ∀ X Y : Finset V,
        dirEdgeCount G X Y = ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then 1 else 0 := fun X Y => by
      unfold dirEdgeCount
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.card_filter]; congr 1; ext y
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]; exact and_comm
    rw [hr, hr, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by simp only [G.adj_comm x y]
  have hbound : dirEdgeCount G (q3A8Set H e) (q3E12Set H e) ≤
      4 * (12 - (q3FaceActiveE12 H e).card) := by
    rw [hcomm]; unfold dirEdgeCount
    rw [← Finset.sdiff_union_of_subset hact_sub, Finset.sum_union Finset.sdiff_disjoint]
    have hact0 : ∑ y ∈ q3FaceActiveE12 H e, (G.neighborFinset y ∩ q3A8Set H e).card = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      rcases Finset.mem_filter.mp hy with ⟨hyE, x, hxE, hxy, hface⟩
      exact (hblock.2 x hxE y hyE hxy hface).2
    have hrem : ∑ y ∈ q3E12Set H e \ q3FaceActiveE12 H e, (G.neighborFinset y ∩ q3A8Set H e).card ≤
        4 * (q3E12Set H e \ q3FaceActiveE12 H e).card := by
      calc ∑ y ∈ q3E12Set H e \ q3FaceActiveE12 H e, (G.neighborFinset y ∩ q3A8Set H e).card
          ≤ ∑ _y ∈ q3E12Set H e \ q3FaceActiveE12 H e, 4 :=
            Finset.sum_le_sum fun y hy => hblock.1 y (Finset.mem_sdiff.mp hy).1
        _ = 4 * (q3E12Set H e \ q3FaceActiveE12 H e).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.card_sdiff_of_subset hact_sub, hE12_card] at hrem
    rw [hact0, add_zero]
    exact hrem
  refine ⟨hc_le12, hact_le12, hbound, fun hc12 => ?_⟩
  have hv12 : (q3FaceActiveE12 H e).card = 12 := by
    unfold q3FaceEdgeCount at hc12; omega
  exact ⟨hv12, by rw [hv12] at hbound; omega⟩

end Q3PrismFace

/-! ### Section 2: Elementary `𝔽₇`-Rank Lower Bound (`rank_{𝔽₇}(G_v|_{N[v₀]}) = 14`, `rank_{𝔽₇}(G_v) ≥ 14`, `rank_{𝔽₇}(A - 3I) ≥ 15`) -/

section F7RankLowerBound

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Open-neighborhood restriction `G_v|_{N(v₀)} mod 7` (`14 × 14`). -/
def openNbhdGramMod7 (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    Matrix (G.neighborFinset v₀) (G.neighborFinset v₀) (ZMod 7) :=
  Matrix.of fun u w => ((vertexGram G u.1 w.1 : ℤ) : ZMod 7)

/-- Closed-neighborhood set `N[v₀] = insert v₀ (G.neighborFinset v₀)` (`15` vertices). -/
def closedNbhdFinset (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) : Finset V :=
  insert v₀ (G.neighborFinset v₀)

/-- Closed-neighborhood restriction `G_v|_{N[v₀]} mod 7` (`15 × 15`). -/
def closedNbhdGramMod7 (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    Matrix (closedNbhdFinset G v₀) (closedNbhdFinset G v₀) (ZMod 7) :=
  Matrix.of fun u w => ((vertexGram G u.1 w.1 : ℤ) : ZMod 7)

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

omit [Fintype V] in
private lemma vertexGram_mod7_apply (u w : V) :
    ((vertexGram G u w : ℤ) : ZMod 7) =
      if u = w then (0 : ZMod 7) else if G.Adj u w then (-1 : ZMod 7) else 1 := by
  simp only [vertexGram, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, SimpleGraph.adjMatrix_apply, allOnesMatrix_apply]
  by_cases huw : u = w
  · subst huw; simp; rfl
  · by_cases ha : G.Adj u w
    · simp [huw, ha]; rfl
    · simp [huw, ha]

private lemma finrank_zmod7_mul_le_left {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Matrix α β (ZMod 7)) (B : Matrix β γ (ZMod 7)) :
    Module.finrank (ZMod 7) (LinearMap.range (A * B).mulVecLin) ≤
      Module.finrank (ZMod 7) (LinearMap.range A.mulVecLin) := by
  rw [Matrix.mulVecLin_mul]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range B.mulVecLin A.mulVecLin)

private lemma finrank_zmod7_mul_le_right {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Matrix α β (ZMod 7)) (B : Matrix β γ (ZMod 7)) :
    Module.finrank (ZMod 7) (LinearMap.range (A * B).mulVecLin) ≤
      Module.finrank (ZMod 7) (LinearMap.range B.mulVecLin) := by
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact Submodule.finrank_map_le A.mulVecLin (LinearMap.range B.mulVecLin)

/-- **Theorem 3 (`conway99_f7_nbhd_gram_rank_eq_14` — Exact `𝔽₇`-Rank `14` on `N(v₀)` and `N[v₀]`):**
For **ANY** vertex `v₀ : V` in **ANY** Conway-99 graph `G`:
1. `openNbhdGramMod7 G v₀` (`14 × 14`) has trivial kernel (`ker = ⊥`) and exact rank `14`;
2. `closedNbhdGramMod7 G v₀` (`15 × 15`) has a nonzero kernel vector `(4, 1¹⁴)` and exact rank `14`. -/
theorem conway99_f7_nbhd_gram_rank_eq_14 (hG : IsConway99 G) (v₀ : V) :
    LinearMap.ker (openNbhdGramMod7 G v₀).mulVecLin = ⊥ ∧
    Module.finrank (ZMod 7) (LinearMap.range (openNbhdGramMod7 G v₀).mulVecLin) = 14 ∧
    Module.finrank (ZMod 7) (LinearMap.range (closedNbhdGramMod7 G v₀).mulVecLin) = 14 := by
  let M14 := openNbhdGramMod7 G v₀
  let M15 := closedNbhdGramMod7 G v₀
  -- Unique `λ = 1` mate inside `N(v₀)` for every `u ∈ N(v₀)`
  have hmate_ex : ∀ u : G.neighborFinset v₀,
      ∃ u' : G.neighborFinset v₀, u' ≠ u ∧ G.Adj u.1 u'.1 ∧
        ∀ w : G.neighborFinset v₀, G.Adj u.1 w.1 ↔ w = u' := by
    intro u
    have hu_adj : G.Adj v₀ u.1 := (SimpleGraph.mem_neighborFinset G _ _).mp u.2
    have hcm1 : (G.neighborFinset v₀ ∩ G.neighborFinset u.1).card = 1 := hG.srg.adj_common hu_adj
    obtain ⟨m, hm⟩ := Finset.card_pos.mp (hcm1 ▸ Nat.zero_lt_one)
    rcases Finset.mem_inter.mp hm with ⟨hm0, hmu⟩
    have hum : G.Adj u.1 m := (SimpleGraph.mem_neighborFinset G _ _).mp hmu
    let u' : G.neighborFinset v₀ := ⟨m, hm0⟩
    refine ⟨u', fun h => G.ne_of_adj hum (congrArg Subtype.val h).symm, hum, fun w => ?_⟩
    constructor
    · intro huw
      have hw0 : G.Adj v₀ w.1 := (SimpleGraph.mem_neighborFinset G _ _).mp w.2
      have hm0' : G.Adj v₀ u'.1 := (SimpleGraph.mem_neighborFinset G _ _).mp hm0
      exact Subtype.ext ((triMate_eq_of_adj hG.srg hu_adj hw0 huw).trans
        (triMate_eq_of_adj hG.srg hu_adj hm0' hum).symm)
    · rintro rfl; exact hum
  -- 1. Prove `ker M14.mulVecLin = ⊥`
  have hker14 : LinearMap.ker M14.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    change M14.mulVec x = 0 at hx
    let S : ZMod 7 := ∑ w : G.neighborFinset v₀, x w
    have hrow : ∀ u : G.neighborFinset v₀, ∀ u' : G.neighborFinset v₀,
        u' ≠ u → (∀ w : G.neighborFinset v₀, G.Adj u.1 w.1 ↔ w = u') →
        S - x u - (2 : ZMod 7) * x u' = 0 := by
      intro u u' hu'ne hu'adj
      have h0 := congrFun hx u
      simp only [M14, openNbhdGramMod7, Matrix.mulVec, dotProduct, Matrix.of_apply,
        vertexGram_mod7_apply, Pi.zero_apply] at h0
      have hpt : ∀ w : G.neighborFinset v₀,
          (if u.1 = w.1 then (0 : ZMod 7) else if G.Adj u.1 w.1 then -1 else 1) * x w =
          x w - (if w = u then x u else 0) - (if w = u' then (2 : ZMod 7) * x u' else 0) := fun w => by
        by_cases hwu : w = u
        · subst hwu; simp [hu'ne.symm]
        · have hne_val : u.1 ≠ w.1 := fun h => hwu (Subtype.ext h.symm)
          by_cases hwu' : w = u'
          · subst hwu'
            have hadj : G.Adj u.1 w.1 := (hu'adj w).mpr rfl
            simp [hne_val, hadj, hwu]; ring
          · have hnadj : ¬ G.Adj u.1 w.1 := fun h => hwu' ((hu'adj w).mp h)
            simp [hne_val, hnadj, hwu, hwu']
      simp_rw [hpt] at h0
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
      exact h0
    have h3x : ∀ u : G.neighborFinset v₀, (3 : ZMod 7) * x u = S := by
      intro u
      obtain ⟨u', hu'ne, hu'adj_u, hu'iff⟩ := hmate_ex u
      have hu_iff : ∀ w : G.neighborFinset v₀, G.Adj u'.1 w.1 ↔ w = u := by
        intro w
        constructor
        · intro hu'w
          have hu'0 : G.Adj v₀ u'.1 := (SimpleGraph.mem_neighborFinset G _ _).mp u'.2
          have hw0 : G.Adj v₀ w.1 := (SimpleGraph.mem_neighborFinset G _ _).mp w.2
          have hu0 : G.Adj v₀ u.1 := (SimpleGraph.mem_neighborFinset G _ _).mp u.2
          exact Subtype.ext ((triMate_eq_of_adj hG.srg hu'0 hw0 hu'w).trans
            (triMate_eq_of_adj hG.srg hu'0 hu0 (G.adj_symm hu'adj_u)).symm)
        · rintro rfl; exact G.adj_symm hu'adj_u
      have heq1 := hrow u u' hu'ne hu'iff
      have heq2 := hrow u' u hu'ne.symm hu_iff
      have hxu_eq : x u = x u' := by
        have hsub : (S - x u - (2 : ZMod 7) * x u') - (S - x u' - (2 : ZMod 7) * x u) = 0 := by
          rw [heq1, heq2, sub_self]
        linear_combination hsub
      rw [← hxu_eq] at heq1
      linear_combination -heq1
    -- Sum `3 * x u = S` over all `14` vertices of `N(v₀)`: `3 * S = 14 * S = 0` in `ZMod 7`!
    have h3S : (3 : ZMod 7) * S = 0 := by
      calc (3 : ZMod 7) * S = ∑ u : G.neighborFinset v₀, (3 : ZMod 7) * x u := by
            rw [Finset.mul_sum]
        _ = ∑ _u : G.neighborFinset v₀, S := Finset.sum_congr rfl fun u _ => h3x u
        _ = (14 : ZMod 7) * S := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hG.srg.deg v₀, nsmul_eq_mul]
            norm_cast
        _ = 0 := by rw [show (14 : ZMod 7) = 0 from rfl, zero_mul]
    have hS0 : S = 0 := by
      have h := congrArg ((5 : ZMod 7) * ·) h3S
      rw [← mul_assoc, show (5 : ZMod 7) * 3 = 1 from rfl, one_mul, mul_zero] at h
      exact h
    funext u
    have h3xu0 : (3 : ZMod 7) * x u = 0 := (h3x u).trans hS0
    have h := congrArg ((5 : ZMod 7) * ·) h3xu0
    rw [← mul_assoc, show (5 : ZMod 7) * 3 = 1 from rfl, one_mul, mul_zero] at h
    exact h
  have hcard14 : Fintype.card (G.neighborFinset v₀) = 14 := by
    rw [Fintype.card_coe, hG.srg.deg v₀]
  have hrank14 : Module.finrank (ZMod 7) (LinearMap.range M14.mulVecLin) = 14 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M14.mulVecLin
    rw [hker14, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, hcard14] at hrn
    exact hrn
  -- 2. Prove `rank M15 = 14`: `14 ≤ rank M15` via inclusion `M14 = Qᵀ * M15 * Q`, and `rank M15 ≤ 14` via kernel vector `(4, 1¹⁴)`!
  have hv0_notMem : v₀ ∉ G.neighborFinset v₀ := by
    simp [SimpleGraph.mem_neighborFinset]
  have hcard15 : Fintype.card (closedNbhdFinset G v₀) = 15 := by
    rw [Fintype.card_coe, closedNbhdFinset, Finset.card_insert_of_notMem hv0_notMem, hG.srg.deg v₀]
  let Q : Matrix (closedNbhdFinset G v₀) (G.neighborFinset v₀) (ZMod 7) :=
    Matrix.of fun u w => if u.1 = w.1 then 1 else 0
  have hM14_eq : M14 = Qᵀ * M15 * Q := by
    ext u w
    have hQrow : ∀ x : closedNbhdFinset G v₀, ∀ y : G.neighborFinset v₀,
        Q x y = if x.1 = y.1 then 1 else 0 := fun _ _ => rfl
    rw [Matrix.mul_apply]
    have h1 : ∀ z : closedNbhdFinset G v₀, (Qᵀ * M15) u z * Q z w =
        if z = ⟨w.1, Finset.mem_insert_of_mem w.2⟩ then (Qᵀ * M15) u z else 0 := fun z => by
      simp only [hQrow]
      by_cases hz : z = ⟨w.1, Finset.mem_insert_of_mem w.2⟩
      · subst hz; simp
      · have hne : z.1 ≠ w.1 := fun h => hz (Subtype.ext h)
        simp [hne, hz]
    simp_rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply]
    have h2 : ∀ z : closedNbhdFinset G v₀, Qᵀ u z * M15 z ⟨w.1, Finset.mem_insert_of_mem w.2⟩ =
        if z = ⟨u.1, Finset.mem_insert_of_mem u.2⟩ then M15 z ⟨w.1, Finset.mem_insert_of_mem w.2⟩ else 0 := fun z => by
      simp only [Matrix.transpose_apply, hQrow]
      by_cases hz : z = ⟨u.1, Finset.mem_insert_of_mem u.2⟩
      · subst hz; simp
      · have hne : z.1 ≠ u.1 := fun h => hz (Subtype.ext h)
        simp [hne, hz]
    simp_rw [h2]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have h14_le_15 : 14 ≤ Module.finrank (ZMod 7) (LinearMap.range M15.mulVecLin) := by
    calc 14 = Module.finrank (ZMod 7) (LinearMap.range M14.mulVecLin) := hrank14.symm
      _ = Module.finrank (ZMod 7) (LinearMap.range (Qᵀ * M15 * Q).mulVecLin) := by rw [hM14_eq]
      _ ≤ Module.finrank (ZMod 7) (LinearMap.range (Qᵀ * M15).mulVecLin) := finrank_zmod7_mul_le_left _ _
      _ ≤ Module.finrank (ZMod 7) (LinearMap.range M15.mulVecLin) := finrank_zmod7_mul_le_right _ _
  -- Explicit nonzero kernel vector `c = (4, 1¹⁴) ∈ ker M15.mulVecLin`
  let c : closedNbhdFinset G v₀ → ZMod 7 := fun u => if u.1 = v₀ then 4 else 1
  have hc_ne0 : c ≠ 0 := fun h => by
    have h0 := congrFun h ⟨v₀, Finset.mem_insert_self v₀ _⟩
    simp [c] at h0
    exact (by decide : (4 : ZMod 7) ≠ 0) h0
  have hc_ker : M15.mulVec c = 0 := by
    ext u
    simp only [M15, closedNbhdGramMod7, Matrix.mulVec, dotProduct, Matrix.of_apply,
      vertexGram_mod7_apply, Pi.zero_apply]
    let u₀ : closedNbhdFinset G v₀ := ⟨v₀, Finset.mem_insert_self v₀ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
    by_cases huv0 : u.1 = v₀
    · have hfirst : (if u.1 = u₀.1 then (0 : ZMod 7) else if G.Adj u.1 u₀.1 then -1 else 1) * c u₀ = 0 := by
        simp [u₀, huv0]
      have hrest : ∑ w ∈ (Finset.univ : Finset (closedNbhdFinset G v₀)).erase u₀,
          (if u.1 = w.1 then (0 : ZMod 7) else if G.Adj u.1 w.1 then -1 else 1) * c w = 0 := by
        have hpt : ∀ w ∈ (Finset.univ : Finset (closedNbhdFinset G v₀)).erase u₀,
            (if u.1 = w.1 then (0 : ZMod 7) else if G.Adj u.1 w.1 then -1 else 1) * c w = -1 := by
          intro w hw
          have hwne : w.1 ≠ v₀ := fun h => (Finset.mem_erase.mp hw).1 (Subtype.ext h)
          have hwN : w.1 ∈ G.neighborFinset v₀ := (Finset.mem_insert.mp w.2).resolve_left hwne
          have hadj : G.Adj v₀ w.1 := (SimpleGraph.mem_neighborFinset G _ _).mp hwN
          simp [huv0, hwne.symm, hwne, hadj, c]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u₀),
          Finset.card_univ, hcard15, nsmul_eq_mul]
        rfl
      rw [hfirst, hrest, add_zero]
    · have huN : u.1 ∈ G.neighborFinset v₀ := (Finset.mem_insert.mp u.2).resolve_left huv0
      have hadj0 : G.Adj u.1 v₀ := G.adj_symm ((SimpleGraph.mem_neighborFinset G _ _).mp huN)
      have hfirst : (if u.1 = u₀.1 then (0 : ZMod 7) else if G.Adj u.1 u₀.1 then -1 else 1) * c u₀ = -4 := by
        simp [u₀, huv0, hadj0, c]
      obtain ⟨m', hm'ne, hm'adj, hm'iff⟩ := hmate_ex ⟨u.1, huN⟩
      let u1 : closedNbhdFinset G v₀ := ⟨u.1, u.2⟩
      let u2 : closedNbhdFinset G v₀ := ⟨m'.1, Finset.mem_insert_of_mem m'.2⟩
      have hu2_ne_u0 : u2 ≠ u₀ := fun h => by
        have hmv : m'.1 = v₀ := congrArg Subtype.val h
        have hm2 : m'.1 ∈ G.neighborFinset v₀ := m'.2
        rw [hmv] at hm2
        exact hv0_notMem hm2
      have hu1_ne_u0 : u1 ≠ u₀ := fun h => huv0 (congrArg Subtype.val h)
      have hu1_ne_u2 : u1 ≠ u2 := fun h => hm'ne (Subtype.ext (congrArg Subtype.val h).symm)
      have hrest : ∑ w ∈ (Finset.univ : Finset (closedNbhdFinset G v₀)).erase u₀,
          (if u.1 = w.1 then (0 : ZMod 7) else if G.Adj u.1 w.1 then -1 else 1) * c w = 4 := by
        have hpt : ∀ w ∈ (Finset.univ : Finset (closedNbhdFinset G v₀)).erase u₀,
            (if u.1 = w.1 then (0 : ZMod 7) else if G.Adj u.1 w.1 then -1 else 1) * c w =
            (1 : ZMod 7) - (if w = u1 then 1 else 0) - (if w = u2 then 2 else 0) := by
          intro w hw
          have hwne : w.1 ≠ v₀ := fun h => (Finset.mem_erase.mp hw).1 (Subtype.ext h)
          have hwN : w.1 ∈ G.neighborFinset v₀ := (Finset.mem_insert.mp w.2).resolve_left hwne
          have hcw : c w = 1 := by simp [c, hwne]
          rw [hcw, mul_one]
          by_cases hwu : w = u1
          · subst hwu; simp [u1, hu1_ne_u2]
          · have hne_v : u.1 ≠ w.1 := fun h => hwu (Subtype.ext h.symm)
            by_cases hwm : w = u2
            · subst hwm; simp [hne_v, u2, hm'adj, hwu]; rfl
            · have hnadj : ¬ G.Adj u.1 w.1 := fun h => by
                have heq : (⟨w.1, hwN⟩ : G.neighborFinset v₀) = m' := (hm'iff ⟨w.1, hwN⟩).mp h
                have hval : w.1 = u2.1 := congrArg (fun z : G.neighborFinset v₀ => z.1) heq
                exact hwm (Subtype.ext hval)
              simp [hne_v, hnadj, hwu, hwm]
        have hu1_mem : u1 ∈ (Finset.univ : Finset (closedNbhdFinset G v₀)).erase u₀ :=
          Finset.mem_erase.mpr ⟨hu1_ne_u0, Finset.mem_univ _⟩
        have hu2_mem : u2 ∈ (Finset.univ : Finset (closedNbhdFinset G v₀)).erase u₀ :=
          Finset.mem_erase.mpr ⟨hu2_ne_u0, Finset.mem_univ _⟩
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ,
          hcard15, nsmul_eq_mul, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [hu1_mem, hu2_mem, ↓reduceIte]
        rfl
      rw [hfirst, hrest]; rfl
  have hker15_ge1 : 1 ≤ Module.finrank (ZMod 7) (LinearMap.ker M15.mulVecLin) := by
    have hne : LinearMap.ker M15.mulVecLin ≠ ⊥ := fun hbot => by
      have hm : c ∈ (⊥ : Submodule (ZMod 7) (closedNbhdFinset G v₀ → ZMod 7)) := hbot ▸ hc_ker
      rw [Submodule.mem_bot] at hm
      exact hc_ne0 hm
    exact Nat.pos_of_ne_zero fun h0 => hne (Submodule.finrank_eq_zero.mp h0)
  have h15_le_14 : Module.finrank (ZMod 7) (LinearMap.range M15.mulVecLin) ≤ 14 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M15.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, hcard15] at hrn
    omega
  exact ⟨hker14, hrank14, le_antisymm h15_le_14 h14_le_15⟩

/-- **Theorem 4 (`conway99_f7_rank_lower_bound_14_15` — Unconditional `𝔽₇`-Rank Lower Bound `14 / 15`):**
For **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)` (NO symmetry, NO `#L₂(3) = 0`), letting
`G_v7 := (vertexGram G).map (Int.cast : ℤ → ZMod 7)`,
`G_T7 := (triGram G).map (Int.cast : ℤ → ZMod 7)`, and
`B7 := G.adjMatrix (ZMod 7) - (3 : ZMod 7) • 1`:
- **`14 ≤ Module.finrank (ZMod 7) (LinearMap.range G_v7.mulVecLin)`**,
- **`14 ≤ Module.finrank (ZMod 7) (LinearMap.range G_T7.mulVecLin)`**, and
- **`15 ≤ Module.finrank (ZMod 7) (LinearMap.range B7.mulVecLin)`**! -/
theorem conway99_f7_rank_lower_bound_14_15 (hG : IsConway99 G) :
    let G_v7 := (vertexGram G).map (Int.cast : ℤ → ZMod 7)
    let G_T7 := (triGram G).map (Int.cast : ℤ → ZMod 7)
    let B7 := G.adjMatrix (ZMod 7) - (3 : ZMod 7) • (1 : Matrix V V (ZMod 7))
    14 ≤ Module.finrank (ZMod 7) (LinearMap.range G_v7.mulVecLin) ∧
    14 ≤ Module.finrank (ZMod 7) (LinearMap.range G_T7.mulVecLin) ∧
    15 ≤ Module.finrank (ZMod 7) (LinearMap.range B7.mulVecLin) := by
  intro G_v7 G_T7 B7
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by rw [hG.card_eq]; omega)
  obtain ⟨v₀⟩ := hneV
  have h14 := (conway99_f7_nbhd_gram_rank_eq_14 hG v₀).2.1
  let P : Matrix V (G.neighborFinset v₀) (ZMod 7) :=
    Matrix.of fun x u => if x = u.1 then 1 else 0
  have hsub : openNbhdGramMod7 G v₀ = Pᵀ * G_v7 * P := by
    ext u w
    rw [Matrix.mul_apply]
    have h1 : ∀ x : V, (Pᵀ * G_v7) u x * P x w =
        if x = w.1 then (Pᵀ * G_v7) u x else 0 := fun x => by
      simp only [P, Matrix.of_apply]; split_ifs <;> simp
    simp_rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply]
    have h2 : ∀ x : V, Pᵀ u x * G_v7 x w.1 = if x = u.1 then G_v7 x w.1 else 0 := fun x => by
      simp only [Matrix.transpose_apply, P, Matrix.of_apply]; split_ifs <;> simp
    simp_rw [h2]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hGv7_ge14 : 14 ≤ Module.finrank (ZMod 7) (LinearMap.range G_v7.mulVecLin) := by
    calc 14 = Module.finrank (ZMod 7) (LinearMap.range (openNbhdGramMod7 G v₀).mulVecLin) := h14.symm
      _ = Module.finrank (ZMod 7) (LinearMap.range (Pᵀ * G_v7 * P).mulVecLin) := by rw [hsub]
      _ ≤ Module.finrank (ZMod 7) (LinearMap.range (Pᵀ * G_v7).mulVecLin) := finrank_zmod7_mul_le_left _ _
      _ ≤ Module.finrank (ZMod 7) (LinearMap.range G_v7.mulVecLin) := finrank_zmod7_mul_le_right _ _
  obtain ⟨_, _, _, _, hGT7_eq_Gv7, hB7_eq, _⟩ := (conway99_lambda44_mod_p_identities_and_ranks hG).2.2.2
  change Module.finrank (ZMod 7) (LinearMap.range G_T7.mulVecLin) =
      Module.finrank (ZMod 7) (LinearMap.range G_v7.mulVecLin) at hGT7_eq_Gv7
  change Module.finrank (ZMod 7) (LinearMap.range B7.mulVecLin) =
      1 + Module.finrank (ZMod 7) (LinearMap.range G_T7.mulVecLin) at hB7_eq
  exact ⟨hGv7_ge14, hGT7_eq_Gv7 ▸ hGv7_ge14, by omega⟩

end F7RankLowerBound

end Graphs.Conway99
