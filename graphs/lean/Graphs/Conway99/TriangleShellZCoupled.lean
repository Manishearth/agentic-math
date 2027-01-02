import Graphs.Conway99.G8915Mask1K2Mate
import Graphs.Conway99.TriangleShellPrismCut
import Graphs.Conway99.TriangleShellSpectral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elementary `C₄` `4`-Hit `mask 2` Excess Cut & `Z`-Cross-Edge Coupling (`#g8[915] ≤ 337`)

Building on `Graphs.Conway99.G8915Mask1K2Mate`, `Graphs.Conway99.TriangleShellPrismCut`, and
`Graphs.Conway99.TriangleShellSpectral`, this module formalizes two sharp zero-computer,
pure-integer theorems on **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)` (**zero symmetry,
zero floating point, zero `ℝ`, zero `native_decide`, zero `sorry`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`**):

1. **Elementary `C₄` `4`-Hit Proof & Unconditional `mask 2` Excess Cut
   (`conway99_mask2_iso_iff_orbMin_eq_two`, `conway99_g8915_outer_c4_hit_and_mask2_cut`):**
   (Works unconditionally — **NO `#L₂(3) = 0` assumption!**)
   - Every isolated `H ∈ isoG8915Finset G` carries `4` canonical outer `C₄`s `C₁, C₂, C₃, C₄`
     lying in `c4Class G 0` (`c4PrismCount G Q = 0`).
   - From any `(Q, c)` where `c ∈ Q` is the core corner, `H` is uniquely reconstructed
     (`hit(Q) ≤ 4`), immediately yielding `G₀ ≤ c₀`.
   - For every `H ∈ mask2IsoG8915Finset G` (equivalently `pMaskOrbMin (pGraphMask G H e) = 2`,
     the `C₄`-edge `P`-graph orbit `{2, 4, 32, 64}`), the two outer `C₄`s touching the unique
     `P`-edge forbid the shared-rim corner (`hit(Q) ≤ 3`), yielding:
     - **`6 * G₀ + G_{mask2} ≤ 6 * c₀`**,
     - **`18 * P + G_{mask2} ≤ 12,474 + 54 * L`** unconditionally, and
     - Under `#L₂(3) = 0`: **`18 * P + G_{mask2} ≤ 12,474`** and **`P = 693 ⟹ G_{mask2} = 0`**.
2. **`Z`-Cross-Edge Coupling & `#g8[915] | #L₂(3) = 0 ≤ 337`
   (`conway99_tshell_z_cross_edge_coupling`, `conway99_tshell_z_coupled_per_triangle_dual`,
   `conway99_g8915_le_337_of_no_l23`):**
   Under `#L₂(3) = 0`, double-counting cross-edge incidences between `Z = {T : g_T = c₀(T) = 0}`
   and `C^{(1)}` prism faces yields `∑_{T ∈ Z} 2 (36 - 3 p_T) ≤ ∑_T 2 (k_a + k_b + k_c)`, which
   with the exact per-triangle integer dual tightens `#g8[915]` to **`≤ 337`** (`523 G ≤ 176,715`).
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Public Definitions & Shared `C₄`–Prism / `Aut(g8[915])` Lemmas -/

section PublicDefs

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Predicate: an induced `g8[915]` subgraph `H` lies in the `mask 2` (`C₄`-edge) `P`-graph
orbit (admits an isomorphism `e` with `pGraphMask G H e = 2`). -/
def IsMask2G8915 (H : Finset V) : Prop :=
  ∃ e : g8915 ≃g G.induce (H : Set V), pGraphMask G H e = 2

/-- Finset of all isolated induced `g8[915]` subgraphs in the `mask 2` (`C₄`-edge) orbit. -/
noncomputable def mask2IsoG8915Finset : Finset (Finset V) := by
  classical
  exact (isoG8915Finset G).filter (IsMask2G8915 G)

/-- Predicate: `Q` is one of the `4` canonical outer `C₄`s of `H ≅ g8[915]` with core corner `c`. -/
def IsG8915OuterC4At (H Q : Finset V) (c : V) : Prop :=
  ∃ (e : g8915 ≃g G.induce (H : Set V)) (p : V),
    p ∈ attachClass H e {0, 2} ∧
    c = (e 3).1 ∧
    Q = {(e 3).1, (e 0).1, (e 2).1, p}

/-- Predicate: `Q` is one of the `4` canonical outer `C₄`s of `H ≅ g8[915]`. -/
def IsG8915OuterC4 (H Q : Finset V) : Prop :=
  ∃ c ∈ Q, IsG8915OuterC4At G H Q c

/-- Finset `Z = {T ∈ trianglesFinset G : g_T = 0 ∧ c₀(T) = 0}` of zero-`g`, zero-`c₀` triangles. -/
noncomputable def zeroShellTriFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) : Finset (Finset V) := by
  classical
  exact (trianglesFinset G).filter fun T =>
    triIsoG8915Count hG T = 0 ∧ triC4ClassCount G 0 T = 0

/-- Canonical `T`-prism arm vertices attached to vertex `a ∈ T`: vertices `u ∈ N(a) \ T` that lie
in some induced triangular prism containing `T`. -/
noncomputable def triFixedArmVerts (T : Finset V) (a : V) : Finset V := by
  classical
  exact (G.neighborFinset a \ T).filter fun u => ∃ K ∈ prismFinset G, T ⊆ K ∧ u ∈ K

/-- Canonical internal fixed-pair capacity `k_a + k_b + k_c` of triangle `T`: sum over `a ∈ T` of
the number of `u ∈ triFixedArmVerts G T a` whose `a`-triangle mate `shellTriMate G a u` also
lies in `triFixedArmVerts G T a`. -/
noncomputable def triFixedInternalCap (T : Finset V) : ℕ := by
  classical
  exact ∑ a ∈ T, ((triFixedArmVerts G T a).filter fun u =>
    shellTriMate G a u ∈ triFixedArmVerts G T a).card

end PublicDefs

section SharedHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma double_count_zc {α β : Type*} (A : Finset α) (B : Finset β) (R : α → β → Prop)
    [∀ a, DecidablePred (R a)] [∀ b, DecidablePred (R · b)] :
    ∑ a ∈ A, (B.filter fun b => R a b).card = ∑ b ∈ B, (A.filter fun a => R a b).card := by
  have h1 : ∀ a ∈ A, (B.filter fun b => R a b).card = ∑ b ∈ B, if R a b then 1 else 0 :=
    fun a _ => Finset.card_filter (fun b => R a b) B
  have h2 : ∀ b ∈ B, (A.filter fun a => R a b).card = ∑ a ∈ A, if R a b then 1 else 0 :=
    fun b _ => Finset.card_filter (fun a => R a b) A
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl fun b hb => (h2 b hb).symm]

private noncomputable def mkIsoOfFn' {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (f : α → V)
    (hinj : Function.Injective f) (hadj : ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j)) :
    H ≃g G.induce ((Finset.univ.image f : Finset V) : Set V) where
  toEquiv := Equiv.ofBijective
    (fun i => ⟨f i, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact ⟨i, rfl⟩⟩
  map_rel_iff' := fun {i j} => (hadj i j).symm

private noncomputable def castInduceIso' {α : Type*} {H : SimpleGraph α} {S T : Finset V}
    (e : H ≃g G.induce (S : Set V)) (hEq : S = T) : H ≃g G.induce (T : Set V) :=
  hEq ▸ e

private lemma fin6_lt_elim {P : Fin 6 → Fin 6 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h04 : P 0 4) (h05 : P 0 5)
    (h12 : P 1 2) (h13 : P 1 3) (h14 : P 1 4) (h15 : P 1 5)
    (h23 : P 2 3) (h24 : P 2 4) (h25 : P 2 5)
    (h34 : P 3 4) (h35 : P 3 5) (h45 : P 4 5)
    {i j : Fin 6} (hij : i < j) : P i j := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact h01 | exact h02 | exact h03 | exact h04 | exact h05
    | exact h12 | exact h13 | exact h14 | exact h15
    | exact h23 | exact h24 | exact h25
    | exact h34 | exact h35 | exact h45

private noncomputable def mkIsoOfLt' {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
    (H : SimpleGraph α) (f : α → V)
    (hpair : ∀ i j : α, i < j → f i ≠ f j ∧ (H.Adj i j ↔ G.Adj (f i) (f j))) :
    H ≃g G.induce ((Finset.univ.image f : Finset V) : Set V) := by
  refine mkIsoOfFn' H f (fun i j hij => ?_) (fun i j => ?_)
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hpair i j hlt).1
    · rfl
    · exact absurd hij.symm (hpair j i hgt).1
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hpair i j hlt).2
    · exact ⟨fun h => absurd h (H.loopless.irrefl i), fun h => absurd h (G.loopless.irrefl _)⟩
    · rw [H.adj_comm, G.adj_comm]; exact (hpair j i hgt).2

private lemma prismGraph_c4_list :
    ((Finset.univ : Finset (Finset (Fin 6))).filter fun S =>
      S.card = 4 ∧ ∀ u ∈ S, (prismGraph.neighborFinset u ∩ S).card = 2) =
    {{0, 1, 3, 4}, {1, 2, 4, 5}, {0, 2, 3, 5}} := by
  decide

private lemma prismGraph_c4_complement :
    ∀ S ∈ ({{0, 1, 3, 4}, {1, 2, 4, 5}, {0, 2, 3, 5}} : Finset (Finset (Fin 6))),
      ∃ a b c d x y : Fin 6,
        S = {a, b, c, d} ∧
        (Finset.univ : Finset (Fin 6)) = {a, b, c, d, x, y} ∧
        prismGraph.Adj a b ∧ prismGraph.Adj b c ∧ prismGraph.Adj c d ∧ prismGraph.Adj d a ∧
        prismGraph.Adj a x ∧ prismGraph.Adj b x ∧
        prismGraph.Adj c y ∧ prismGraph.Adj d y ∧
        prismGraph.Adj x y := by
  decide

omit [Fintype V] [DecidableRel G.Adj] in
private lemma c4_card4 {x₁ x₂ x₃ x₄ : V}
    (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄) (h41 : G.Adj x₄ x₁)
    (h13 : x₁ ≠ x₃) (h24 : x₂ ≠ x₄) :
    ({x₁, x₂, x₃, x₄} : Finset V).card = 4 := by
  have h14 : x₁ ≠ x₄ := h41.ne.symm
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34.ne]
  · simp [h23.ne, h24]
  · simp [h12.ne, h13, h14]

private lemma c4_mem_c4Finset {x₁ x₂ x₃ x₄ : V}
    (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄) (h41 : G.Adj x₄ x₁)
    (h13_ne : x₁ ≠ x₃) (h24_ne : x₂ ≠ x₄) (h13_na : ¬ G.Adj x₁ x₃) (h24_na : ¬ G.Adj x₂ x₄) :
    ({x₁, x₂, x₃, x₄} : Finset V) ∈ c4Finset G := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, c4_card4 h12 h23 h34 h41 h13_ne h24_ne, fun u hu => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · have heq : G.neighborFinset u ∩ {u, x₂, x₃, x₄} = {x₂, x₄} := by
      ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h, rfl | rfl | rfl | rfl⟩
        · exact absurd h (G.loopless.irrefl _)
        · exact Or.inl rfl
        · exact absurd h h13_na
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨h12, Or.inr (Or.inl rfl)⟩
        · exact ⟨h41.symm, Or.inr (Or.inr (Or.inr rfl))⟩
    rw [heq, Finset.card_pair h24_ne]
  · have heq : G.neighborFinset u ∩ {x₁, u, x₃, x₄} = {x₁, x₃} := by
      ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact absurd h (G.loopless.irrefl _)
        · exact Or.inr rfl
        · exact absurd h h24_na
      · rintro (rfl | rfl)
        · exact ⟨h12.symm, Or.inl rfl⟩
        · exact ⟨h23, Or.inr (Or.inr (Or.inl rfl))⟩
    rw [heq, Finset.card_pair h13_ne]
  · have heq : G.neighborFinset u ∩ {x₁, x₂, u, x₄} = {x₂, x₄} := by
      ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h, rfl | rfl | rfl | rfl⟩
        · exact absurd h.symm h13_na
        · exact Or.inl rfl
        · exact absurd h (G.loopless.irrefl _)
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨h23.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨h34, Or.inr (Or.inr (Or.inr rfl))⟩
    rw [heq, Finset.card_pair h24_ne]
  · have heq : G.neighborFinset u ∩ {x₁, x₂, x₃, u} = {x₁, x₃} := by
      ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact absurd h.symm h24_na
        · exact Or.inr rfl
        · exact absurd h (G.loopless.irrefl _)
      · rintro (rfl | rfl)
        · exact ⟨h41, Or.inl rfl⟩
        · exact ⟨h34.symm, Or.inr (Or.inr (Or.inl rfl))⟩
    rw [heq, Finset.card_pair h13_ne]

/-- Build an induced prism `{x₁, x₂, x₃, x₄, u, v}` from a `C₄` `x₁-x₂-x₃-x₄-x₁` when
`u = shellTriMate G x₁ x₂` and `v = shellTriMate G x₃ x₄` are adjacent. -/
private lemma mk_prism_of_c4_mates (hG : IsConway99 G) {x₁ x₂ x₃ x₄ : V}
    (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄) (h41 : G.Adj x₄ x₁)
    (h13_ne : x₁ ≠ x₃) (h24_ne : x₂ ≠ x₄) (h13_na : ¬ G.Adj x₁ x₃) (h24_na : ¬ G.Adj x₂ x₄)
    (huv : G.Adj (shellTriMate G x₁ x₂) (shellTriMate G x₃ x₄)) :
    ({x₁, x₂, x₃, x₄, shellTriMate G x₁ x₂, shellTriMate G x₃ x₄} : Finset V) ∈ prismFinset G := by
  classical
  let u := shellTriMate G x₁ x₂
  let v := shellTriMate G x₃ x₄
  have h1u : G.Adj x₁ u := (shellTriMate_spec hG h12).1
  have h2u : G.Adj x₂ u := (shellTriMate_spec hG h12).2.1
  have h3v : G.Adj x₃ v := (shellTriMate_spec hG h34).1
  have h4v : G.Adj x₄ v := (shellTriMate_spec hG h34).2.1
  have huv' : G.Adj u v := huv
  have hu3_ne : u ≠ x₃ := fun h => h13_na (h ▸ h1u)
  have hu4_ne : u ≠ x₄ := fun h => h24_na (h ▸ h2u)
  have hv1_ne : v ≠ x₁ := fun h => h13_na (h ▸ h3v).symm
  have hv2_ne : v ≠ x₂ := fun h => h24_na (h ▸ h4v).symm
  have h1v_na : ¬ G.Adj x₁ v := fun h => by
    have heq : u = x₄ := (shellTriMate_eq_of_adj hG h h1u huv'.symm).trans
      (shellTriMate_eq_of_adj hG h h41.symm h4v.symm).symm
    exact hu4_ne heq
  have h2v_na : ¬ G.Adj x₂ v := fun h => by
    have heq : u = x₃ := (shellTriMate_eq_of_adj hG h h2u huv'.symm).trans
      (shellTriMate_eq_of_adj hG h h23 h3v.symm).symm
    exact hu3_ne heq
  have hu4_na : ¬ G.Adj u x₄ := fun h => by
    have heq : v = x₁ := (shellTriMate_eq_of_adj hG h huv' h4v).trans
      (shellTriMate_eq_of_adj hG h h1u.symm h41).symm
    exact hv1_ne heq
  have hu3_na : ¬ G.Adj u x₃ := fun h => by
    have heq : v = x₂ := (shellTriMate_eq_of_adj hG h huv' h3v).trans
      (shellTriMate_eq_of_adj hG h h2u.symm h23.symm).symm
    exact hv2_ne heq
  let f : Fin 6 → V
    | 0 => x₁ | 1 => x₂ | 2 => u | 3 => x₄ | 4 => x₃ | _ => v
  have hpair : ∀ i j : Fin 6, i < j → f i ≠ f j ∧ (prismGraph.Adj i j ↔ G.Adj (f i) (f j)) := by
    intro i j hij
    refine fin6_lt_elim
      (P := fun i j => f i ≠ f j ∧ (prismGraph.Adj i j ↔ G.Adj (f i) (f j)))
      ⟨h12.ne, by simp [f, prismGraph, prismAdj, h12]⟩
      ⟨h1u.ne, by simp [f, prismGraph, prismAdj, h1u]⟩
      ⟨h41.ne.symm, by simp [f, prismGraph, prismAdj, h41.symm]⟩
      ⟨h13_ne, by simp [f, prismGraph, prismAdj, h13_na]⟩
      ⟨hv1_ne.symm, by simp [f, prismGraph, prismAdj, h1v_na]⟩
      ⟨h2u.ne, by simp [f, prismGraph, prismAdj, h2u]⟩
      ⟨h24_ne, by simp [f, prismGraph, prismAdj, h24_na]⟩
      ⟨h23.ne, by simp [f, prismGraph, prismAdj, h23]⟩
      ⟨hv2_ne.symm, by simp [f, prismGraph, prismAdj, h2v_na]⟩
      ⟨hu4_ne, by simp [f, prismGraph, prismAdj, hu4_na]⟩
      ⟨hu3_ne, by simp [f, prismGraph, prismAdj, hu3_na]⟩
      ⟨huv'.ne, by simp [f, prismGraph, prismAdj, huv']⟩
      ⟨h34.ne.symm, by simp [f, prismGraph, prismAdj, h34.symm]⟩
      ⟨h4v.ne, by simp [f, prismGraph, prismAdj, h4v]⟩
      ⟨h3v.ne, by simp [f, prismGraph, prismAdj, h3v]⟩ hij
  have himg : (Finset.univ.image f : Finset V) = {x₁, x₂, x₃, x₄, u, v} := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨5, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨castInduceIso' (mkIsoOfLt' prismGraph f hpair) himg⟩⟩

/-- Exact characterization of ALL induced prisms containing a `C₄` `Q = {x₁, x₂, x₃, x₄}` and
its exact prism count `c4PrismCount G Q ∈ {0, 1, 2}`. -/
private lemma c4_prism_cases_and_count (hG : IsConway99 G) {x₁ x₂ x₃ x₄ : V}
    (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄) (h41 : G.Adj x₄ x₁)
    (h13_ne : x₁ ≠ x₃) (h24_ne : x₂ ≠ x₄) (h13_na : ¬ G.Adj x₁ x₃) (h24_na : ¬ G.Adj x₂ x₄) :
    let Q : Finset V := {x₁, x₂, x₃, x₄}
    let K₁ : Finset V := {x₁, x₂, x₃, x₄, shellTriMate G x₁ x₂, shellTriMate G x₃ x₄}
    let K₂ : Finset V := {x₁, x₂, x₃, x₄, shellTriMate G x₂ x₃, shellTriMate G x₄ x₁}
    K₁ ≠ K₂ ∧
    (∀ K ∈ prismFinset G, Q ⊆ K →
      (G.Adj (shellTriMate G x₁ x₂) (shellTriMate G x₃ x₄) ∧ K = K₁) ∨
      (G.Adj (shellTriMate G x₂ x₃) (shellTriMate G x₄ x₁) ∧ K = K₂)) ∧
    c4PrismCount G Q =
      (if G.Adj (shellTriMate G x₁ x₂) (shellTriMate G x₃ x₄) then 1 else 0) +
      (if G.Adj (shellTriMate G x₂ x₃) (shellTriMate G x₄ x₁) then 1 else 0) := by
  classical
  intro Q K₁ K₂
  let u₁ := shellTriMate G x₁ x₂
  let v₁ := shellTriMate G x₃ x₄
  let u₂ := shellTriMate G x₂ x₃
  let v₂ := shellTriMate G x₄ x₁
  have h1u₁ : G.Adj x₁ u₁ := (shellTriMate_spec hG h12).1
  have h2u₁ : G.Adj x₂ u₁ := (shellTriMate_spec hG h12).2.1
  have h3u₂ : G.Adj x₃ u₂ := (shellTriMate_spec hG h23).2.1
  have h4v₂ : G.Adj x₄ v₂ := (shellTriMate_spec hG h41).1
  have hKne : K₁ ≠ K₂ := by
    intro hEq
    have hu₁_in : u₁ ∈ K₂ := hEq ▸ by simp [K₁, u₁]
    simp only [K₂, Finset.mem_insert, Finset.mem_singleton] at hu₁_in
    rcases hu₁_in with h | h | h | h | h | h
    · exact G.loopless.irrefl _ (h ▸ h1u₁)
    · exact G.loopless.irrefl _ (h ▸ h2u₁)
    · exact h13_na (h ▸ h1u₁)
    · exact h24_na (h ▸ h2u₁)
    · change u₁ = u₂ at h; rw [← h] at h3u₂
      have : x₁ = x₃ := (shellTriMate_eq_of_adj hG h2u₁ h12.symm h1u₁.symm).trans
        (shellTriMate_eq_of_adj hG h2u₁ h23 h3u₂.symm).symm
      exact h13_ne this
    · change u₁ = v₂ at h; rw [← h] at h4v₂
      have : x₂ = x₄ := (shellTriMate_eq_of_adj hG h1u₁ h12 h2u₁.symm).trans
        (shellTriMate_eq_of_adj hG h1u₁ h41.symm h4v₂.symm).symm
      exact h24_ne this
  have hcases : ∀ K ∈ prismFinset G, Q ⊆ K →
      (G.Adj u₁ v₁ ∧ K = K₁) ∨ (G.Adj u₂ v₂ ∧ K = K₂) := by
    intro K hK hQK
    obtain ⟨eK⟩ := (Finset.mem_filter.mp hK).2
    let S : Finset (Fin 6) := Finset.univ.filter fun i => (eK i).1 ∈ Q
    have hS_img : S.image (fun i => (eK i).1) = Q := by
      ext z; simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hz⟩ => hz ▸ hi, fun hz =>
        ⟨eK.symm ⟨z, hQK hz⟩, by simp [hz], by simp⟩⟩
    have hQ4 := (Finset.mem_filter.mp (c4_mem_c4Finset h12 h23 h34 h41 h13_ne h24_ne h13_na h24_na)).2
    have hS_card : S.card = 4 := by
      have := Finset.card_image_of_injective S (fun _ _ h => eK.injective (Subtype.ext h))
      rw [hS_img, hQ4.1] at this; exact this.symm
    have hS_reg : ∀ i ∈ S, (prismGraph.neighborFinset i ∩ S).card = 2 := by
      intro i hi
      have hdeg := hQ4.2 (eK i).1 (Finset.mem_filter.mp hi).2
      have hbij : (prismGraph.neighborFinset i ∩ S).card = (G.neighborFinset (eK i).1 ∩ Q).card := by
        refine Finset.card_bij (fun j _ => (eK j).1) ?_
          (fun _ _ _ _ h => eK.injective (Subtype.ext h)) ?_
        · intro j hj
          obtain ⟨hij, hjS⟩ := Finset.mem_inter.mp hj
          exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
            (eK.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset prismGraph _ _).mp hij)),
            (Finset.mem_filter.mp hjS).2⟩
        · intro z hz
          obtain ⟨hiz, hzQ⟩ := Finset.mem_inter.mp hz
          refine ⟨eK.symm ⟨z, hQK hzQ⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp⟩
          · refine (SimpleGraph.mem_neighborFinset prismGraph _ _).mpr (eK.map_rel_iff.mp ?_)
            simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hiz
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hzQ⟩
      rw [hbij, hdeg]
    have hS_mem : S ∈ ({{0, 1, 3, 4}, {1, 2, 4, 5}, {0, 2, 3, 5}} : Finset (Finset (Fin 6))) := by
      rw [← prismGraph_c4_list]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_card, hS_reg⟩
    obtain ⟨ia, ib, ic, id', ix, iy, hS_eq, huniv, hab, hbc, hcd, hda, hax, hbx, hcy, hdy, hxy⟩ :=
      prismGraph_c4_complement S hS_mem
    have hQ_eq : Q = {(eK ia).1, (eK ib).1, (eK ic).1, (eK id').1} := by
      rw [← hS_img, hS_eq]; simp [Finset.image_insert, Finset.image_singleton]
    have hK_Qxy : K = Q ∪ {(eK ix).1, (eK iy).1} := by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hQ_eq]
      constructor
      · intro hz
        have hmem : eK.symm ⟨z, hz⟩ ∈ (Finset.univ : Finset (Fin 6)) := Finset.mem_univ _
        rw [huniv] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h | h | h
        · left; left; exact (congrArg (fun t => (eK t).1) h).symm.trans (by simp) |>.symm
        · left; right; left; exact (congrArg (fun t => (eK t).1) h).symm.trans (by simp) |>.symm
        · left; right; right; left; exact (congrArg (fun t => (eK t).1) h).symm.trans (by simp) |>.symm
        · left; right; right; right; exact (congrArg (fun t => (eK t).1) h).symm.trans (by simp) |>.symm
        · right; left; exact (congrArg (fun t => (eK t).1) h).symm.trans (by simp) |>.symm
        · right; right; exact (congrArg (fun t => (eK t).1) h).symm.trans (by simp) |>.symm
      · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl)) <;> exact (eK _).2
    have hadj_ab : G.Adj (eK ia).1 (eK ib).1 := eK.map_rel_iff.mpr hab
    have hadj_cd : G.Adj (eK ic).1 (eK id').1 := eK.map_rel_iff.mpr hcd
    have hadj_ax : G.Adj (eK ia).1 (eK ix).1 := eK.map_rel_iff.mpr hax
    have hadj_bx : G.Adj (eK ib).1 (eK ix).1 := eK.map_rel_iff.mpr hbx
    have hadj_cy : G.Adj (eK ic).1 (eK iy).1 := eK.map_rel_iff.mpr hcy
    have hadj_dy : G.Adj (eK id').1 (eK iy).1 := eK.map_rel_iff.mpr hdy
    have hadj_xy : G.Adj (eK ix).1 (eK iy).1 := eK.map_rel_iff.mpr hxy
    have h_ab_mem : (eK ia).1 ∈ Q ∧ (eK ib).1 ∈ Q := by rw [hQ_eq]; simp
    have h_cd_mem : (eK ic).1 ∈ Q ∧ (eK id').1 ∈ Q := by rw [hQ_eq]; simp
    have h_disj_abcd : ({(eK ia).1, (eK ib).1} : Finset V) ∩ {(eK ic).1, (eK id').1} = ∅ := by
      have hia_ic : ia ≠ ic := fun h => by
        rw [h] at hS_eq; have := hS_card; rw [hS_eq] at this
        have hle : ({ic, ib, ic, id'} : Finset (Fin 6)).card ≤ 3 := by
          have : ({ic, ib, ic, id'} : Finset (Fin 6)) = {ib, ic, id'} := by ext t; simp
          rw [this]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
        omega
      have hia_id : ia ≠ id' := hda.ne.symm
      have hib_ic : ib ≠ ic := hbc.ne
      have hib_id : ib ≠ id' := fun h => by
        rw [h] at hS_eq; have := hS_card; rw [hS_eq] at this
        have hle : ({ia, id', ic, id'} : Finset (Fin 6)).card ≤ 3 := by
          have : ({ia, id', ic, id'} : Finset (Fin 6)) = {ia, ic, id'} := by ext t; simp
          rw [this]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
        omega
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro (rfl | rfl) (h | h)
      · exact hia_ic (eK.injective (Subtype.ext h))
      · exact hia_id (eK.injective (Subtype.ext h))
      · exact hib_ic (eK.injective (Subtype.ext h))
      · exact hib_id (eK.injective (Subtype.ext h))
    have hpair_edge : ∀ {p q : V}, p ∈ Q → q ∈ Q → G.Adj p q →
        ({p, q} : Finset V) = {x₁, x₂} ∨ ({p, q} : Finset V) = {x₂, x₃} ∨
        ({p, q} : Finset V) = {x₃, x₄} ∨ ({p, q} : Finset V) = {x₄, x₁} := by
      intro p q hp hq hpq
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
      · exact absurd hpq (G.loopless.irrefl _)
      · exact Or.inl rfl
      · exact absurd hpq h13_na
      · exact Or.inr (Or.inr (Or.inr (Finset.pair_comm _ _)))
      · exact Or.inl (Finset.pair_comm _ _)
      · exact absurd hpq (G.loopless.irrefl _)
      · exact Or.inr (Or.inl rfl)
      · exact absurd hpq h24_na
      · exact absurd hpq.symm h13_na
      · exact Or.inr (Or.inl (Finset.pair_comm _ _))
      · exact absurd hpq (G.loopless.irrefl _)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd hpq.symm h24_na
      · exact Or.inr (Or.inr (Or.inl (Finset.pair_comm _ _)))
      · exact absurd hpq (G.loopless.irrefl _)
    have hmate_pair : ∀ {p q r s w : V}, G.Adj p q → G.Adj p w → G.Adj q w →
        G.Adj r s → ({p, q} : Finset V) = {r, s} → w = shellTriMate G r s := by
      intro p q r s w hpq hpw hqw hrs hEq
      have hr : r ∈ ({p, q} : Finset V) := hEq.symm ▸ by simp
      have hs : s ∈ ({p, q} : Finset V) := hEq.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
      · exact absurd hrs (G.loopless.irrefl _)
      · exact shellTriMate_eq_of_adj hG hrs hpw hqw
      · exact shellTriMate_eq_of_adj hG hrs hqw hpw
      · exact absurd hrs (G.loopless.irrefl _)
    have hunion_6 : ∀ a b : V, Q ∪ {a, b} = {x₁, x₂, x₃, x₄, a, b} := fun a b => by
      ext z; simp only [Q, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    have h1 := hpair_edge h_ab_mem.1 h_ab_mem.2 hadj_ab
    have h2 := hpair_edge h_cd_mem.1 h_cd_mem.2 hadj_cd
    have hne_inter : ∀ {A B : Finset V} (z : V), A ∩ B = ∅ → z ∈ A → z ∈ B → False :=
      fun z h za zb => Finset.notMem_empty z (h ▸ Finset.mem_inter.mpr ⟨za, zb⟩)
    rcases h1 with hab1 | hab1 | hab1 | hab1 <;> rcases h2 with hcd1 | hcd1 | hcd1 | hcd1
    · exact absurd (hne_inter x₁ (hab1 ▸ hcd1 ▸ h_disj_abcd) (by simp) (by simp)) id
    · exact absurd (hne_inter x₂ (hab1 ▸ hcd1 ▸ h_disj_abcd) (by simp) (by simp)) id
    · left
      have hx : (eK ix).1 = u₁ := hmate_pair hadj_ab hadj_ax hadj_bx h12 hab1
      have hy : (eK iy).1 = v₁ := hmate_pair hadj_cd hadj_cy hadj_dy h34 hcd1
      exact ⟨hx ▸ hy ▸ hadj_xy, by rw [hK_Qxy, hx, hy, hunion_6]⟩
    · exact absurd (hne_inter x₁ (hab1 ▸ hcd1 ▸ h_disj_abcd) (by simp) (by simp)) id
    · exact absurd (hne_inter x₂ (hab1 ▸ hcd1 ▸ h_disj_abcd) (by simp) (by simp)) id
    · exact absurd (hne_inter x₂ (hab1 ▸ hcd1 ▸ h_disj_abcd) (by simp) (by simp)) id
    · exact absurd (hne_inter x₃ (hab1 ▸ hcd1 ▸ h_disj_abcd) (by simp) (by simp)) id
    · right
      have hx : (eK ix).1 = u₂ := hmate_pair hadj_ab hadj_ax hadj_bx h23 hab1
      have hy : (eK iy).1 = v₂ := hmate_pair hadj_cd hadj_cy hadj_dy h41 hcd1
      exact ⟨hx ▸ hy ▸ hadj_xy, by rw [hK_Qxy, hx, hy, hunion_6]⟩
    · left
      have hx : (eK ix).1 = v₁ := hmate_pair hadj_ab hadj_ax hadj_bx h34 hab1
      have hy : (eK iy).1 = u₁ := hmate_pair hadj_cd hadj_cy hadj_dy h12 hcd1
      exact ⟨(hx ▸ hy ▸ hadj_xy).symm, by rw [hK_Qxy, hx, hy, Finset.pair_comm, hunion_6]⟩
    · exact absurd (hne_inter x₃ (hab1 ▸ hcd1 ▸ h_disj_abcd) (by simp) (by simp)) id
    · exact absurd (hne_inter x₃ (hab1 ▸ hcd1 ▸ h_disj_abcd) (by simp) (by simp)) id
    · exact absurd (hne_inter x₄ (hab1 ▸ hcd1 ▸ h_disj_abcd) (by simp) (by simp)) id
    · exact absurd (hne_inter x₁ (hab1 ▸ hcd1 ▸ h_disj_abcd) (by simp) (by simp)) id
    · right
      have hx : (eK ix).1 = v₂ := hmate_pair hadj_ab hadj_ax hadj_bx h41 hab1
      have hy : (eK iy).1 = u₂ := hmate_pair hadj_cd hadj_cy hadj_dy h23 hcd1
      exact ⟨(hx ▸ hy ▸ hadj_xy).symm, by rw [hK_Qxy, hx, hy, Finset.pair_comm, hunion_6]⟩
    · exact absurd (hne_inter x₄ (hab1 ▸ hcd1 ▸ h_disj_abcd) (by simp) (by simp)) id
    · exact absurd (hne_inter x₄ (hab1 ▸ hcd1 ▸ h_disj_abcd) (by simp) (by simp)) id
  have hQ_sub : ∀ a b : V, Q ⊆ {x₁, x₂, x₃, x₄, a, b} := fun a b z hz => by
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hK₁_mem : G.Adj u₁ v₁ → K₁ ∈ prismFinset G :=
    mk_prism_of_c4_mates hG h12 h23 h34 h41 h13_ne h24_ne h13_na h24_na
  have hK₂_mem : G.Adj u₂ v₂ → K₂ ∈ prismFinset G := fun h => by
    have h' := mk_prism_of_c4_mates hG h23 h34 h41 h12 h24_ne h13_ne.symm h24_na (fun x => h13_na x.symm) h
    have heq : ({x₂, x₃, x₄, x₁, u₂, v₂} : Finset V) = K₂ := by
      ext z; simp only [K₂, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    exact heq ▸ h'
  have hcnt : c4PrismCount G Q =
      (if G.Adj u₁ v₁ then 1 else 0) + (if G.Adj u₂ v₂ then 1 else 0) := by
    unfold c4PrismCount
    by_cases h1 : G.Adj u₁ v₁ <;> by_cases h2 : G.Adj u₂ v₂
    · have hflt : (prismFinset G).filter (fun K => Q ⊆ K) = {K₁, K₂} := by
        ext K; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hK, hsub⟩ => (hcases K hK hsub).imp And.right And.right,
          fun h => by rcases h with rfl | rfl; exact ⟨hK₁_mem h1, hQ_sub _ _⟩; exact ⟨hK₂_mem h2, hQ_sub _ _⟩⟩
      rw [hflt, Finset.card_pair hKne, ite_eq_left h1, ite_eq_left h2]
    · have hflt : (prismFinset G).filter (fun K => Q ⊆ K) = {K₁} := by
        ext K; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hK, hsub⟩ => (hcases K hK hsub).elim And.right (fun hc => absurd hc.1 h2),
          fun h => h ▸ ⟨hK₁_mem h1, hQ_sub _ _⟩⟩
      rw [hflt, Finset.card_singleton, ite_eq_left h1, ite_eq_right h2]
    · have hflt : (prismFinset G).filter (fun K => Q ⊆ K) = {K₂} := by
        ext K; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hK, hsub⟩ => (hcases K hK hsub).elim (fun hc => absurd hc.1 h1) And.right,
          fun h => h ▸ ⟨hK₂_mem h2, hQ_sub _ _⟩⟩
      rw [hflt, Finset.card_singleton, ite_eq_right h1, ite_eq_left h2]
    · have hflt : (prismFinset G).filter (fun K => Q ⊆ K) = ∅ := by
        ext K; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hK hsub
        exact (hcases K hK hsub).elim (fun hc => h1 hc.1) (fun hc => h2 hc.1)
      rw [hflt, Finset.card_empty, ite_eq_right h1, ite_eq_right h2]
  exact ⟨hKne, hcases, hcnt⟩

/-! ### Automorphisms of `g8[915]` & Orbit Invariance of `IsMask2G8915` -/

private lemma g8915_deg_core_iff (i : Fin 8) :
    (g8915.neighborFinset i).card = 4 ↔ i ∈ g8915Core := by
  revert i; decide

private lemma g8915_aut_of_core_pair (a b : Fin 8)
    (ha : a ∈ g8915Core) (hb : b ∈ g8915Core) (hab : g8915.Adj a b) :
    ∃ g : Fin 8, g8915Aut g 3 = a ∧ g8915Aut g 4 = b := by
  revert a b ha hb hab; decide

private lemma g8915_unique_other_core_nb (x : Fin 8) (hx : x ∈ g8915Core) :
    g8915.Adj 3 x → x ≠ 4 → x = 6 := by
  revert x hx; decide

private lemma g8915_unique_last_core (x : Fin 8) (hx : x ∈ g8915Core) :
    x ≠ 3 → x ≠ 4 → x ≠ 6 → x = 7 := by
  revert x hx; decide

private lemma g8915_rim_cn_unique :
    (∀ x : Fin 8, g8915.Adj 3 x → g8915.Adj 4 x → x = 2) ∧
    (∀ x : Fin 8, g8915.Adj 3 x → g8915.Adj 6 x → x = 0) ∧
    (∀ x : Fin 8, g8915.Adj 4 x → g8915.Adj 7 x → x = 1) ∧
    (∀ x : Fin 8, g8915.Adj 6 x → g8915.Adj 7 x → x = 5) := by
  decide

private lemma exists_g8915Aut_eq (φ : g8915 ≃g g8915) :
    ∃ g : Fin 8, ∀ x : Fin 8, φ x = g8915Aut g x := by
  have hdeg : ∀ i : Fin 8, (g8915.neighborFinset (φ i)).card = (g8915.neighborFinset i).card := by
    intro i
    refine Finset.card_bij (fun j _ => φ.symm j) ?_ (fun _ _ _ _ h => φ.symm.injective h) ?_
    · intro j hj
      exact (SimpleGraph.mem_neighborFinset g8915 _ _).mpr
        (φ.map_rel_iff.mp (by simpa using (SimpleGraph.mem_neighborFinset g8915 _ _).mp hj))
    · intro j hj
      exact ⟨φ j, (SimpleGraph.mem_neighborFinset g8915 _ _).mpr
        (φ.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g8915 _ _).mp hj)),
        φ.symm_apply_apply j⟩
  have hcore : ∀ i ∈ g8915Core, φ i ∈ g8915Core := fun i hi =>
    (g8915_deg_core_iff _).mp ((hdeg i).trans ((g8915_deg_core_iff i).mpr hi))
  have h34 : g8915.Adj 3 4 := by decide
  obtain ⟨g, hg3, hg4⟩ := g8915_aut_of_core_pair (φ 3) (φ 4)
    (hcore 3 (by decide)) (hcore 4 (by decide)) (φ.map_rel_iff.mpr h34)
  refine ⟨g, fun x => ?_⟩
  let ψ : g8915 ≃g g8915 := φ.trans (g8915Aut g).symm
  have hψcore : ∀ i ∈ g8915Core, ψ i ∈ g8915Core := fun i hi => by
    have : ∀ (k : Fin 8) (y : Fin 8), y ∈ g8915Core → (g8915Aut k).symm y ∈ g8915Core := by decide
    exact this g (φ i) (hcore i hi)
  have hψ3 : ψ 3 = 3 := by
    change (g8915Aut g).symm (φ 3) = 3
    rw [← hg3]; exact (g8915Aut g).symm_apply_apply 3
  have hψ4 : ψ 4 = 4 := by
    change (g8915Aut g).symm (φ 4) = 4
    rw [← hg4]; exact (g8915Aut g).symm_apply_apply 4
  have hψ6 : ψ 6 = 6 := by
    have h36 : g8915.Adj 3 6 := by decide
    have hne : ψ 6 ≠ 4 := fun h => absurd (ψ.injective (h.trans hψ4.symm)) (by decide)
    exact g8915_unique_other_core_nb (ψ 6) (hψcore 6 (by decide)) (hψ3 ▸ ψ.map_rel_iff.mpr h36) hne
  have hψ7 : ψ 7 = 7 := by
    have h73 : ψ 7 ≠ 3 := fun h => absurd (ψ.injective (h.trans hψ3.symm)) (by decide)
    have h74 : ψ 7 ≠ 4 := fun h => absurd (ψ.injective (h.trans hψ4.symm)) (by decide)
    have h76 : ψ 7 ≠ 6 := fun h => absurd (ψ.injective (h.trans hψ6.symm)) (by decide)
    exact g8915_unique_last_core (ψ 7) (hψcore 7 (by decide)) h73 h74 h76
  have hψ2 : ψ 2 = 2 := g8915_rim_cn_unique.1 (ψ 2)
    (hψ3 ▸ ψ.map_rel_iff.mpr (by decide)) (hψ4 ▸ ψ.map_rel_iff.mpr (by decide))
  have hψ0 : ψ 0 = 0 := g8915_rim_cn_unique.2.1 (ψ 0)
    (hψ3 ▸ ψ.map_rel_iff.mpr (by decide)) (hψ6 ▸ ψ.map_rel_iff.mpr (by decide))
  have hψ1 : ψ 1 = 1 := g8915_rim_cn_unique.2.2.1 (ψ 1)
    (hψ4 ▸ ψ.map_rel_iff.mpr (by decide)) (hψ7 ▸ ψ.map_rel_iff.mpr (by decide))
  have hψ5 : ψ 5 = 5 := g8915_rim_cn_unique.2.2.2 (ψ 5)
    (hψ6 ▸ ψ.map_rel_iff.mpr (by decide)) (hψ7 ▸ ψ.map_rel_iff.mpr (by decide))
  have hψid : ψ x = x := by
    fin_cases x
    · exact hψ0
    · exact hψ1
    · exact hψ2
    · exact hψ3
    · exact hψ4
    · exact hψ5
    · exact hψ6
    · exact hψ7
  have := congrArg (g8915Aut g) hψid
  simpa [ψ] using this

private lemma attachClass_trans_aut {H : Finset V} (e : g8915 ≃g G.induce (H : Set V))
    (g : Fin 8) (S : Finset (Fin 8)) :
    attachClass H ((g8915Aut g).trans e) S = attachClass H e (S.image (g8915Aut g)) := by
  have hatt : ∀ w : V, attachSet ((g8915Aut g).trans e) w = (attachSet e w).image (g8915Aut g).symm := by
    intro w; ext i
    simp only [attachSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      RelIso.trans_apply]
    exact ⟨fun h => ⟨g8915Aut g i, h, (g8915Aut g).symm_apply_apply i⟩,
      fun ⟨j, hj, hji⟩ => by rw [← hji, (g8915Aut g).apply_symm_apply]; exact hj⟩
  have h1 : ∀ T : Finset (Fin 8), (T.image (g8915Aut g).symm).image (g8915Aut g) = T := fun T => by
    ext x; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ => by simpa [← hy] using hz,
      fun hx => ⟨(g8915Aut g).symm x, ⟨x, hx, rfl⟩, (g8915Aut g).apply_symm_apply x⟩⟩
  have h2 : ∀ T : Finset (Fin 8), (T.image (g8915Aut g)).image (g8915Aut g).symm = T := fun T => by
    ext x; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ => by simpa [← hy] using hz,
      fun hx => ⟨g8915Aut g x, ⟨x, hx, rfl⟩, (g8915Aut g).symm_apply_apply x⟩⟩
  ext w; simp only [attachClass, Finset.mem_filter, hatt]
  exact ⟨fun ⟨hw, heq⟩ => ⟨hw, by rw [← heq, h1]⟩, fun ⟨hw, heq⟩ => ⟨hw, by rw [heq, h2]⟩⟩

private lemma pGraphMask_trans_aut {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) (g : Fin 8) :
    pGraphMask G H ((g8915Aut g).trans e) = pullPMask g (pGraphMask G H e) := by
  have hdir_comm : ∀ A B : Finset V, dirEdgeCount G A B = dirEdgeCount G B A := by
    intro A B
    have h := double_count_zc A B (fun x y => G.Adj x y)
    have hA : ∀ x ∈ A, (B.filter fun y => G.Adj x y).card = (G.neighborFinset x ∩ B).card := by
      intro x _; congr 1; ext y; simp [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
    have hB : ∀ y ∈ B, (A.filter fun x => G.Adj x y).card = (G.neighborFinset y ∩ A).card := by
      intro y _; congr 1; ext x; simp [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
    unfold dirEdgeCount
    rw [← Finset.sum_congr rfl hA, h, Finset.sum_congr rfl hB]
  have hbit_p : ∀ j : Fin 7, pBit (pGraphMask G H e) j = pEdgeBit G H e j := by
    intro j
    have hle : ∀ k : Fin 7, pEdgeBit G H e k ≤ 1 := fun k => by unfold pEdgeBit; split_ifs <;> omega
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
    have h4 := hle 4; have h5 := hle 5; have h6 := hle 6
    unfold pBit pGraphMask
    fin_cases j
    · change (pEdgeBit G H e 0 + 2 * pEdgeBit G H e 1 + 4 * pEdgeBit G H e 2 +
        8 * pEdgeBit G H e 3 + 16 * pEdgeBit G H e 4 + 32 * pEdgeBit G H e 5 +
        64 * pEdgeBit G H e 6) / 1 % 2 = pEdgeBit G H e 0; omega
    · change (pEdgeBit G H e 0 + 2 * pEdgeBit G H e 1 + 4 * pEdgeBit G H e 2 +
        8 * pEdgeBit G H e 3 + 16 * pEdgeBit G H e 4 + 32 * pEdgeBit G H e 5 +
        64 * pEdgeBit G H e 6) / 2 % 2 = pEdgeBit G H e 1; omega
    · change (pEdgeBit G H e 0 + 2 * pEdgeBit G H e 1 + 4 * pEdgeBit G H e 2 +
        8 * pEdgeBit G H e 3 + 16 * pEdgeBit G H e 4 + 32 * pEdgeBit G H e 5 +
        64 * pEdgeBit G H e 6) / 4 % 2 = pEdgeBit G H e 2; omega
    · change (pEdgeBit G H e 0 + 2 * pEdgeBit G H e 1 + 4 * pEdgeBit G H e 2 +
        8 * pEdgeBit G H e 3 + 16 * pEdgeBit G H e 4 + 32 * pEdgeBit G H e 5 +
        64 * pEdgeBit G H e 6) / 8 % 2 = pEdgeBit G H e 3; omega
    · change (pEdgeBit G H e 0 + 2 * pEdgeBit G H e 1 + 4 * pEdgeBit G H e 2 +
        8 * pEdgeBit G H e 3 + 16 * pEdgeBit G H e 4 + 32 * pEdgeBit G H e 5 +
        64 * pEdgeBit G H e 6) / 16 % 2 = pEdgeBit G H e 4; omega
    · change (pEdgeBit G H e 0 + 2 * pEdgeBit G H e 1 + 4 * pEdgeBit G H e 2 +
        8 * pEdgeBit G H e 3 + 16 * pEdgeBit G H e 4 + 32 * pEdgeBit G H e 5 +
        64 * pEdgeBit G H e 6) / 32 % 2 = pEdgeBit G H e 5; omega
    · change (pEdgeBit G H e 0 + 2 * pEdgeBit G H e 1 + 4 * pEdgeBit G H e 2 +
        8 * pEdgeBit G H e 3 + 16 * pEdgeBit G H e 4 + 32 * pEdgeBit G H e 5 +
        64 * pEdgeBit G H e 6) / 64 % 2 = pEdgeBit G H e 6; omega
  have haut_pair : ∀ (g' : Fin 8) (j : Fin 7),
      ((pEdgePair j).1.image (g8915Aut g') = (pEdgePair (autBitPull g' j)).1 ∧
       (pEdgePair j).2.image (g8915Aut g') = (pEdgePair (autBitPull g' j)).2) ∨
      ((pEdgePair j).1.image (g8915Aut g') = (pEdgePair (autBitPull g' j)).2 ∧
       (pEdgePair j).2.image (g8915Aut g') = (pEdgePair (autBitPull g' j)).1) := by decide
  have hbit_eq : ∀ j : Fin 7,
      pEdgeBit G H ((g8915Aut g).trans e) j = pBit (pGraphMask G H e) (autBitPull g j) := fun j => by
    rw [hbit_p]; unfold pEdgeBit
    rw [attachClass_trans_aut, attachClass_trans_aut]
    rcases haut_pair g j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, hdir_comm]
  apply Fin.ext
  change pEdgeBit G H ((g8915Aut g).trans e) 0 +
      2 * pEdgeBit G H ((g8915Aut g).trans e) 1 +
      4 * pEdgeBit G H ((g8915Aut g).trans e) 2 +
      8 * pEdgeBit G H ((g8915Aut g).trans e) 3 +
      16 * pEdgeBit G H ((g8915Aut g).trans e) 4 +
      32 * pEdgeBit G H ((g8915Aut g).trans e) 5 +
      64 * pEdgeBit G H ((g8915Aut g).trans e) 6 =
    pBit (pGraphMask G H e) (autBitPull g 0) +
      2 * pBit (pGraphMask G H e) (autBitPull g 1) +
      4 * pBit (pGraphMask G H e) (autBitPull g 2) +
      8 * pBit (pGraphMask G H e) (autBitPull g 3) +
      16 * pBit (pGraphMask G H e) (autBitPull g 4) +
      32 * pBit (pGraphMask G H e) (autBitPull g 5) +
      64 * pBit (pGraphMask G H e) (autBitPull g 6)
  rw [hbit_eq 0, hbit_eq 1, hbit_eq 2, hbit_eq 3, hbit_eq 4, hbit_eq 5, hbit_eq 6]

/-- **Theorem 1 (`conway99_mask2_iso_iff_orbMin_eq_two`):**
For any isolated `H ∈ isoG8915Finset G` and ANY isomorphism `e : g8915 ≃g G.induce H`,
`IsMask2G8915 G H ↔ pMaskOrbMin (pGraphMask G H e) = 2 ↔ pGraphMask G H e ∈ {2, 4, 32, 64}`. -/
theorem conway99_mask2_iso_iff_orbMin_eq_two (hG : IsConway99 G) {H : Finset V}
    (hH : H ∈ isoG8915Finset G) (e : g8915 ≃g G.induce (H : Set V)) :
    (IsMask2G8915 G H ↔ pMaskOrbMin (pGraphMask G H e) = 2) ∧
    (IsMask2G8915 G H ↔ pGraphMask G H e ∈ ({2, 4, 32, 64} : Finset (Fin 128))) := by
  classical
  have hNoLocal : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H) := by
    intro w _ hL
    have hH' : ∀ M : Finset V, IsInducedL23 G M → ¬ H ⊆ M := by
      unfold isoG8915Finset at hH; exact (Finset.mem_filter.mp hH).2
    exact hH' (insert w H) hL (Finset.subset_insert w H)
  have hm7 : pGraphMask G H e ∈ uniquePEdgeMasks7 :=
    (conway99_g8915_unique_p_edge_of_no_local_l23 hG e hNoLocal).2.2.1
  have horb7 : ∀ m ∈ uniquePEdgeMasks7,
      ((∃ g : Fin 8, pullPMask g m = 2) ↔ pMaskOrbMin m = 2) ∧
      ((∃ g : Fin 8, pullPMask g m = 2) ↔ m ∈ ({2, 4, 32, 64} : Finset (Fin 128))) := by
    intro m hm
    simp only [uniquePEdgeMasks7, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hiff_pull : IsMask2G8915 G H ↔ ∃ g : Fin 8, pullPMask g (pGraphMask G H e) = 2 := by
    constructor
    · rintro ⟨e', he'⟩
      obtain ⟨g, hg⟩ := exists_g8915Aut_eq (e'.trans e.symm)
      refine ⟨g, ?_⟩
      have heq : e' = (g8915Aut g).trans e := by
        ext i; have h := congrArg (fun x => (e x).1) (hg i); simpa using h
      rw [← pGraphMask_trans_aut, ← heq, he']
    · rintro ⟨g, hg⟩
      exact ⟨(g8915Aut g).trans e, by rw [pGraphMask_trans_aut, hg]⟩
  exact ⟨hiff_pull.trans (horb7 _ hm7).1, hiff_pull.trans (horb7 _ hm7).2⟩

end SharedHelpers

/-! ### Section 2: Elementary `C₄` `4`-Hit Proof & Unconditional `mask 2` Excess Cut -/

section Mask2ExcessCut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma outerC4At_mem_c4Class0 (hG : IsConway99 G) {H Q : Finset V} {c : V}
    (hQ : IsG8915OuterC4At G H Q c) :
    Q ∈ c4Class G 0 := by
  classical
  obtain ⟨e, p, hp, _, rfl⟩ := hQ
  obtain ⟨hp_out, hp_att⟩ := Finset.mem_filter.mp hp
  have hp_notH : p ∉ H := (Finset.mem_sdiff.mp hp_out).2
  have hp0 : G.Adj p (e 0).1 := (Finset.mem_filter.mp (by rw [hp_att]; simp : (0 : Fin 8) ∈ attachSet e p)).2
  have hp2 : G.Adj p (e 2).1 := (Finset.mem_filter.mp (by rw [hp_att]; simp : (2 : Fin 8) ∈ attachSet e p)).2
  have hp3 : ¬ G.Adj p (e 3).1 := fun h => by
    have : (3 : Fin 8) ∈ attachSet e p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [hp_att] at this; exact absurd this (by decide)
  have h30 : G.Adj (e 3).1 (e 0).1 := e.map_rel_iff.mpr (by decide)
  have h32 : G.Adj (e 3).1 (e 2).1 := e.map_rel_iff.mpr (by decide)
  have h02_na : ¬ G.Adj (e 0).1 (e 2).1 := fun h => absurd (e.map_rel_iff.mp h) (by decide)
  have h02_ne : (e 0).1 ≠ (e 2).1 := fun h => absurd (e.injective (Subtype.ext h)) (by decide)
  have h3p_ne : (e 3).1 ≠ p := fun h => hp_notH (h ▸ (e 3).2)
  have hQ_c4 : ({(e 3).1, (e 0).1, p, (e 2).1} : Finset V) ∈ c4Finset G :=
    c4_mem_c4Finset h30 hp0.symm hp2 h32.symm h3p_ne h02_ne (fun h => hp3 h.symm) h02_na
  have hQ_eq : ({(e 3).1, (e 0).1, (e 2).1, p} : Finset V) = {(e 3).1, (e 0).1, p, (e 2).1} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
  have h36 : G.Adj (e 3).1 (e 6).1 := e.map_rel_iff.mpr (by decide)
  have h06 : G.Adj (e 0).1 (e 6).1 := e.map_rel_iff.mpr (by decide)
  have hm30 : shellTriMate G (e 3).1 (e 0).1 = (e 6).1 :=
    (shellTriMate_eq_of_adj hG h30 h36 h06).symm
  have h34 : G.Adj (e 3).1 (e 4).1 := e.map_rel_iff.mpr (by decide)
  have h24 : G.Adj (e 2).1 (e 4).1 := e.map_rel_iff.mpr (by decide)
  have hm23 : shellTriMate G (e 2).1 (e 3).1 = (e 4).1 :=
    (shellTriMate_eq_of_adj hG h32.symm h24 h34).symm
  have hpair_rim : ∀ {w : V}, w ∉ H → ∀ i j : Fin 8, i ≠ j →
      G.Adj w (e i).1 → G.Adj w (e j).1 → i ∈ g8915Rim ∧ j ∈ g8915Rim := by
    intro w hw i j hij hwi hwj
    have hval := (Finset.mem_filter.mp (g8915_attachSet_mem_valid20 hG e hw)).2
    have hdec : ∀ a b : Fin 8, a ≠ b →
        ((g8915.neighborFinset a ∩ g8915.neighborFinset b).card + 1 ≤
          if g8915.Adj a b then 1 else 2) → a ∈ g8915Rim ∧ b ∈ g8915Rim := by decide
    exact hdec i j hij (hval i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩)
      j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩) hij)
  have hdir1 : ¬ G.Adj (shellTriMate G (e 3).1 (e 0).1) (shellTriMate G p (e 2).1) := by
    rw [hm30]; intro hadj
    let w := shellTriMate G p (e 2).1
    have hpw : G.Adj p w := (shellTriMate_spec hG hp2).1
    have h2w : G.Adj (e 2).1 w := (shellTriMate_spec hG hp2).2.1
    have hw_notH : w ∉ H := by
      intro hwH
      let i := e.symm ⟨w, hwH⟩
      have hi_att : i ∈ attachSet e p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [i] using hpw⟩
      rw [hp_att] at hi_att
      have h2i : g8915.Adj 2 i := e.map_rel_iff.mp (by simpa [i] using h2w)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi_att
      rcases hi_att with h | h <;> (rw [h] at h2i; exact absurd h2i (by decide))
    have h6rim := (hpair_rim hw_notH 2 6 (by decide) h2w.symm hadj.symm).2
    exact absurd h6rim (by decide)
  have hdir2 : ¬ G.Adj (shellTriMate G (e 0).1 p) (shellTriMate G (e 2).1 (e 3).1) := by
    rw [hm23]; intro hadj
    let w := shellTriMate G (e 0).1 p
    have h0w : G.Adj (e 0).1 w := (shellTriMate_spec hG hp0.symm).1
    have hpw : G.Adj p w := (shellTriMate_spec hG hp0.symm).2.1
    have hw_notH : w ∉ H := by
      intro hwH
      let i := e.symm ⟨w, hwH⟩
      have hi_att : i ∈ attachSet e p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [i] using hpw⟩
      rw [hp_att] at hi_att
      have h0i : g8915.Adj 0 i := e.map_rel_iff.mp (by simpa [i] using h0w)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi_att
      rcases hi_att with h | h <;> (rw [h] at h0i; exact absurd h0i (by decide))
    have h4rim := (hpair_rim hw_notH 0 4 (by decide) h0w.symm hadj).2
    exact absurd h4rim (by decide)
  have hcnt := (c4_prism_cases_and_count hG h30 hp0.symm hp2 h32.symm h3p_ne h02_ne
    (fun h => hp3 h.symm) h02_na).2.2
  rw [ite_eq_right hdir1, ite_eq_right hdir2] at hcnt
  exact Finset.mem_filter.mpr ⟨hQ_eq.symm ▸ hQ_c4, by rw [hQ_eq]; exact hcnt⟩

private lemma outerC4At_unique_H (hG : IsConway99 G) {H₁ H₂ Q : Finset V} {c : V}
    (h1 : IsG8915OuterC4At G H₁ Q c) (h2 : IsG8915OuterC4At G H₂ Q c) :
    H₁ = H₂ := by
  classical
  have hrecon : ∀ {H : Finset V}, IsG8915OuterC4At G H Q c →
      let R := G.neighborFinset c ∩ Q
      let U := R.image (shellTriMate G c)
      let W := (Finset.univ : Finset V).filter fun w => w ≠ c ∧ ∀ u ∈ U, G.Adj u w
      let V' := U.biUnion fun u => W.image fun w => shellTriMate G u w
      H = {c} ∪ R ∪ U ∪ W ∪ V' := by
    intro H hH R U W V'
    obtain ⟨e, p, hp, hc, hQeq⟩ := hH
    obtain ⟨_, hp_att⟩ := Finset.mem_filter.mp hp
    have hp3 : ¬ G.Adj p (e 3).1 := fun h => by
      have : (3 : Fin 8) ∈ attachSet e p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hp_att] at this; exact absurd this (by decide)
    have h30 : G.Adj (e 3).1 (e 0).1 := e.map_rel_iff.mpr (by decide)
    have h32 : G.Adj (e 3).1 (e 2).1 := e.map_rel_iff.mpr (by decide)
    have hR : R = {(e 0).1, (e 2).1} := by
      ext z; simp only [R, hc, hQeq, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
        · exact absurd hz (G.loopless.irrefl _)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hz.symm hp3
      · rintro (rfl | rfl)
        · exact ⟨h30, Or.inr (Or.inl rfl)⟩
        · exact ⟨h32, Or.inr (Or.inr (Or.inl rfl))⟩
    have hm30 : shellTriMate G (e 3).1 (e 0).1 = (e 6).1 :=
      (shellTriMate_eq_of_adj hG h30 (e.map_rel_iff.mpr (by decide)) (e.map_rel_iff.mpr (by decide))).symm
    have hm32 : shellTriMate G (e 3).1 (e 2).1 = (e 4).1 :=
      (shellTriMate_eq_of_adj hG h32 (e.map_rel_iff.mpr (by decide)) (e.map_rel_iff.mpr (by decide))).symm
    have hU : U = {(e 6).1, (e 4).1} := by
      dsimp only [U]; rw [hR, hc, Finset.image_insert, Finset.image_singleton, hm30, hm32]
    have h64_ne : (e 6).1 ≠ (e 4).1 := fun h => absurd (e.injective (Subtype.ext h)) (by decide)
    have h64_na : ¬ G.Adj (e 6).1 (e 4).1 := fun h => absurd (e.map_rel_iff.mp h) (by decide)
    have h3_in : (e 3).1 ∈ G.neighborFinset (e 6).1 ∩ G.neighborFinset (e 4).1 :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (e.map_rel_iff.mpr (by decide)),
        (SimpleGraph.mem_neighborFinset G _ _).mpr (e.map_rel_iff.mpr (by decide))⟩
    have h7_in : (e 7).1 ∈ (G.neighborFinset (e 6).1 ∩ G.neighborFinset (e 4).1).erase (e 3).1 :=
      Finset.mem_erase.mpr ⟨fun h => absurd (e.injective (Subtype.ext h)) (by decide),
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (e.map_rel_iff.mpr (by decide)),
          (SimpleGraph.mem_neighborFinset G _ _).mpr (e.map_rel_iff.mpr (by decide))⟩⟩
    have hcard1 : ((G.neighborFinset (e 6).1 ∩ G.neighborFinset (e 4).1).erase (e 3).1).card = 1 := by
      rw [Finset.card_erase_of_mem h3_in, hG.srg.nonadj_common h64_ne h64_na]
    have hW : W = {(e 7).1} := by
      have hWeq : W = (G.neighborFinset (e 6).1 ∩ G.neighborFinset (e 4).1).erase (e 3).1 := by
        ext w; simp only [W, hU, hc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hne, hall⟩ => ⟨hne, hall _ (Or.inl rfl), hall _ (Or.inr rfl)⟩,
          fun ⟨hne, h6w, h4w⟩ => ⟨hne, fun u hu => by rcases hu with rfl | rfl; exact h6w; exact h4w⟩⟩
      rw [hWeq]
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
      rw [hy, Finset.mem_singleton] at h7_in
      rw [hy, h7_in]
    have hm67 : shellTriMate G (e 6).1 (e 7).1 = (e 5).1 :=
      (shellTriMate_eq_of_adj hG (e.map_rel_iff.mpr (by decide))
        (e.map_rel_iff.mpr (by decide)) (e.map_rel_iff.mpr (by decide))).symm
    have hm47 : shellTriMate G (e 4).1 (e 7).1 = (e 1).1 :=
      (shellTriMate_eq_of_adj hG (e.map_rel_iff.mpr (by decide))
        (e.map_rel_iff.mpr (by decide)) (e.map_rel_iff.mpr (by decide))).symm
    have hV' : V' = {(e 5).1, (e 1).1} := by
      have h1 : V' = ({(e 6).1, (e 4).1} : Finset V).biUnion
          fun u => ({(e 7).1} : Finset V).image fun w => shellTriMate G u w := by
        dsimp only [V']; rw [hU, hW]
      rw [h1, Finset.biUnion_insert, Finset.singleton_biUnion, Finset.image_singleton,
        Finset.image_singleton, hm67, hm47]
      ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rw [hc, hR, hU, hW, hV']
    ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      have hz' : z = (e (e.symm ⟨z, hz⟩)).1 := by simp
      rw [hz']
      generalize e.symm ⟨z, hz⟩ = idx
      fin_cases idx
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr rfl)
    · rintro ((((rfl | (rfl | rfl)) | (rfl | rfl)) | rfl) | (rfl | rfl)) <;> exact (e _).2
  rw [hrecon h1, hrecon h2]

open Classical in
private lemma outerC4_hit_le_of_subset (hG : IsConway99 G) {Q S : Finset V}
    (hsub : ∀ H ∈ isoG8915Finset G, IsG8915OuterC4 G H Q → ∃ c ∈ S, IsG8915OuterC4At G H Q c) :
    ((isoG8915Finset G).filter fun H => IsG8915OuterC4 G H Q).card ≤ S.card := by
  by_cases hE : ((isoG8915Finset G).filter fun H => IsG8915OuterC4 G H Q) = ∅
  · rw [hE, Finset.card_empty]; exact Nat.zero_le _
  · obtain ⟨H0, hH0⟩ := Finset.ne_empty_iff_nonempty.mp hE
    obtain ⟨hH0_iso, hH0_hit⟩ := Finset.mem_filter.mp hH0
    obtain ⟨c0, _, _⟩ := hsub H0 hH0_iso hH0_hit
    refine Finset.card_le_card_of_injOn
      (fun H => if h : ∃ c ∈ S, IsG8915OuterC4At G H Q c then h.choose else c0) ?_ ?_
    · intro H hH
      obtain ⟨hHi, hHh⟩ := Finset.mem_filter.mp hH
      have hex := hsub H hHi hHh
      simp only [hex, ↓reduceDIte]
      exact hex.choose_spec.1
    · intro H₁ hH₁ H₂ hH₂ heq
      obtain ⟨h1i, h1h⟩ := Finset.mem_filter.mp hH₁
      obtain ⟨h2i, h2h⟩ := Finset.mem_filter.mp hH₂
      have hex1 := hsub H₁ h1i h1h
      have hex2 := hsub H₂ h2i h2h
      simp only [hex1, hex2, ↓reduceDIte] at heq
      exact outerC4At_unique_H hG hex1.choose_spec.2 (heq ▸ hex2.choose_spec.2)

open Classical in
private lemma outerC4_hit_le_four (hG : IsConway99 G) {Q : Finset V} (hQ : Q ∈ c4Finset G) :
    ((isoG8915Finset G).filter fun H => IsG8915OuterC4 G H Q).card ≤ 4 := by
  have hQ4 : Q.card = 4 := by
    unfold c4Finset at hQ; exact (Finset.mem_filter.mp hQ).2.1
  rw [← hQ4]
  exact outerC4_hit_le_of_subset hG fun _ _ hhit => hhit

private lemma mask2_forbids_shared_rim_corner (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocal : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    (hmask2 : pGraphMask G H e = 2)
    {p02 : V} (hp02 : p02 ∈ attachClass H e {0, 2}) :
    ∀ H' : Finset V, ¬ IsG8915OuterC4At G H' {(e 3).1, (e 0).1, (e 2).1, p02} (e 2).1 := by
  classical
  have hP1 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocal).2
  have hcard02 : (attachClass H e {0, 2}).card = 1 := hP1.2.2.2.2.2.2.2.2.2.2.1
  have hcard12 : (attachClass H e {1, 2}).card = 1 := hP1.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨p12, hp12_eq⟩ := Finset.card_eq_one.mp hcard12
  have hp12 : p12 ∈ attachClass H e {1, 2} := by rw [hp12_eq]; simp
  have hp02_eq : attachClass H e {0, 2} = {p02} := by
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard02
    rw [hy, Finset.mem_singleton] at hp02; rw [hy, hp02]
  have hbit1 : pEdgeBit G H e 1 = 1 := by
    have hv := congrArg Fin.val hmask2
    unfold pGraphMask at hv; dsimp only at hv
    have hle : ∀ j : Fin 7, pEdgeBit G H e j ≤ 1 := fun j => by unfold pEdgeBit; split_ifs <;> omega
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
    have h4 := hle 4; have h5 := hle 5; have h6 := hle 6
    omega
  have hadj_p : G.Adj p02 p12 := by
    have hne0 : dirEdgeCount G (attachClass H e {0, 2}) (attachClass H e {1, 2}) ≠ 0 := by
      unfold pEdgeBit pEdgePair at hbit1
      by_contra h0; simp [h0] at hbit1
    rw [hp02_eq, hp12_eq] at hne0
    unfold dirEdgeCount at hne0
    rw [Finset.sum_singleton] at hne0
    have hpos : (G.neighborFinset p02 ∩ {p12}).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z, hz⟩ := hpos
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
    rw [Finset.mem_singleton] at h2
    exact (SimpleGraph.mem_neighborFinset G _ _).mp (h2 ▸ h1)
  have hp02_notH : p02 ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp02).1).2
  have hp02_att := (Finset.mem_filter.mp hp02).2
  have hp12_att := (Finset.mem_filter.mp hp12).2
  have hp02_2 : G.Adj p02 (e 2).1 :=
    (Finset.mem_filter.mp (by rw [hp02_att]; simp : (2 : Fin 8) ∈ attachSet e p02)).2
  have hp12_2 : G.Adj p12 (e 2).1 :=
    (Finset.mem_filter.mp (by rw [hp12_att]; simp : (2 : Fin 8) ∈ attachSet e p12)).2
  have hp12_1 : G.Adj p12 (e 1).1 :=
    (Finset.mem_filter.mp (by rw [hp12_att]; simp : (1 : Fin 8) ∈ attachSet e p12)).2
  intro H' ⟨e', p', hp', hc', hQ'⟩
  have hQ_set : ({(e 3).1, (e 0).1, (e 2).1, p02} : Finset V) = {(e' 3).1, (e' 0).1, (e' 2).1, p'} := hQ'
  have h23 : G.Adj (e 2).1 (e 3).1 := e.map_rel_iff.mpr (by decide)
  have h20_na : ¬ G.Adj (e 2).1 (e 0).1 := fun h => absurd (e.map_rel_iff.mp h) (by decide)
  have hN_lhs : G.neighborFinset (e 2).1 ∩ {(e 3).1, (e 0).1, (e 2).1, p02} = {(e 3).1, p02} := by
    ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd hz h20_na
      · exact absurd hz (G.loopless.irrefl _)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨h23, Or.inl rfl⟩
      · exact ⟨hp02_2.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  have hp'_att := (Finset.mem_filter.mp hp').2
  have hp'_3 : ¬ G.Adj p' (e' 3).1 := fun h => by
    have : (3 : Fin 8) ∈ attachSet e' p' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [hp'_att] at this; exact absurd this (by decide)
  have hN_rhs : G.neighborFinset (e' 3).1 ∩ {(e' 3).1, (e' 0).1, (e' 2).1, p'} = {(e' 0).1, (e' 2).1} := by
    ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
      · exact absurd hz (G.loopless.irrefl _)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hz.symm hp'_3
    · rintro (rfl | rfl)
      · exact ⟨e'.map_rel_iff.mpr (by decide), Or.inr (Or.inl rfl)⟩
      · exact ⟨e'.map_rel_iff.mpr (by decide), Or.inr (Or.inr (Or.inl rfl))⟩
  have hR_eq : ({(e 3).1, p02} : Finset V) = {(e' 0).1, (e' 2).1} := by
    rw [← hN_lhs, hQ_set, hc', hN_rhs]
  have hp'_eq : p' = (e 0).1 := by
    have h0_in : (e 0).1 ∈ ({(e' 3).1, (e' 0).1, (e' 2).1, p'} : Finset V) := by
      rw [← hQ_set]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0_in
    rcases h0_in with h | h | h | h
    · have h02 : (e 0).1 = (e 2).1 := h.trans hc'.symm
      exact absurd (e.injective (Subtype.ext h02)) (by decide)
    · have hm : (e 0).1 ∈ ({(e 3).1, p02} : Finset V) := by rw [hR_eq, h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'
      · exact absurd (e.injective (Subtype.ext h')) (by decide)
      · exact absurd (h' ▸ (e 0).2) hp02_notH
    · have hm : (e 0).1 ∈ ({(e 3).1, p02} : Finset V) := by rw [hR_eq, h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h' | h'
      · exact absurd (e.injective (Subtype.ext h')) (by decide)
      · exact absurd (h' ▸ (e 0).2) hp02_notH
    · exact h.symm
  have hm23 : shellTriMate G (e 2).1 (e 3).1 = (e 4).1 :=
    (shellTriMate_eq_of_adj hG h23 (e.map_rel_iff.mpr (by decide)) (e.map_rel_iff.mpr (by decide))).symm
  have hm2p : shellTriMate G (e 2).1 p02 = p12 :=
    (shellTriMate_eq_of_adj hG hp02_2.symm hp12_2.symm hadj_p).symm
  have hm'30 : shellTriMate G (e' 3).1 (e' 0).1 = (e' 6).1 :=
    (shellTriMate_eq_of_adj hG (e'.map_rel_iff.mpr (by decide))
      (e'.map_rel_iff.mpr (by decide)) (e'.map_rel_iff.mpr (by decide))).symm
  have hm'32 : shellTriMate G (e' 3).1 (e' 2).1 = (e' 4).1 :=
    (shellTriMate_eq_of_adj hG (e'.map_rel_iff.mpr (by decide))
      (e'.map_rel_iff.mpr (by decide)) (e'.map_rel_iff.mpr (by decide))).symm
  have hU_eq : ({(e 4).1, p12} : Finset V) = {(e' 6).1, (e' 4).1} := by
    have h := congrArg (Finset.image (shellTriMate G (e 2).1)) hR_eq
    simp only [Finset.image_insert, Finset.image_singleton, hm23, hm2p] at h
    rw [hc', hm'30, hm'32] at h
    exact h
  have h1_adj_both : G.Adj (e' 6).1 (e 1).1 ∧ G.Adj (e' 4).1 (e 1).1 := by
    have h41 : G.Adj (e 4).1 (e 1).1 := e.map_rel_iff.mpr (by decide)
    have hmem : ∀ z ∈ ({(e' 6).1, (e' 4).1} : Finset V), G.Adj z (e 1).1 := by
      intro z hz; rw [← hU_eq] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact h41
      · exact hp12_1
    exact ⟨hmem _ (by simp), hmem _ (by simp)⟩
  have h64'_ne : (e' 6).1 ≠ (e' 4).1 := fun h => absurd (e'.injective (Subtype.ext h)) (by decide)
  have h64'_na : ¬ G.Adj (e' 6).1 (e' 4).1 := fun h => absurd (e'.map_rel_iff.mp h) (by decide)
  have h3'_in : (e' 3).1 ∈ G.neighborFinset (e' 6).1 ∩ G.neighborFinset (e' 4).1 :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (e'.map_rel_iff.mpr (by decide)),
      (SimpleGraph.mem_neighborFinset G _ _).mpr (e'.map_rel_iff.mpr (by decide))⟩
  have h7'_in : (e' 7).1 ∈ (G.neighborFinset (e' 6).1 ∩ G.neighborFinset (e' 4).1).erase (e' 3).1 :=
    Finset.mem_erase.mpr ⟨fun h => absurd (e'.injective (Subtype.ext h)) (by decide),
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (e'.map_rel_iff.mpr (by decide)),
        (SimpleGraph.mem_neighborFinset G _ _).mpr (e'.map_rel_iff.mpr (by decide))⟩⟩
  have h1_in : (e 1).1 ∈ (G.neighborFinset (e' 6).1 ∩ G.neighborFinset (e' 4).1).erase (e' 3).1 :=
    Finset.mem_erase.mpr ⟨fun h => absurd (e.injective (Subtype.ext (h.trans hc'.symm))) (by decide),
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h1_adj_both.1,
        (SimpleGraph.mem_neighborFinset G _ _).mpr h1_adj_both.2⟩⟩
  have hcard1 : ((G.neighborFinset (e' 6).1 ∩ G.neighborFinset (e' 4).1).erase (e' 3).1).card = 1 := by
    rw [Finset.card_erase_of_mem h3'_in, hG.srg.nonadj_common h64'_ne h64'_na]
  have he1_eq : (e 1).1 = (e' 7).1 := by
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
    rw [hy, Finset.mem_singleton] at h7'_in h1_in
    exact h1_in.trans h7'_in.symm
  have h7_att : (7 : Fin 8) ∈ attachSet e' p' :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hp'_eq, ← he1_eq]; exact e.map_rel_iff.mpr (by decide)⟩
  rw [hp'_att] at h7_att
  exact absurd h7_att (by decide)

open Classical in
/-- **Theorem 2 (`conway99_g8915_outer_c4_hit_and_mask2_cut`, Unconditional):**
In **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)` (zero symmetry, zero `#L₂(3) = 0`), with
`P = (prismFinset G).card`, `L = (l23Finset G).card`, `G₀ = (isoG8915Finset G).card`,
`c₀ = (c4Class G 0).card`, and `G_{mask2} = (mask2IsoG8915Finset G).card`:
1. Every `H ∈ isoG8915Finset G` produces at least `4` outer `C₄`s in `c4Class G 0`;
2. Every `Q ∈ c4Finset G` is hit by at most `4` isolated `g8[915]`s (`hit(Q) ≤ 4`);
3. `G₀ ≤ c₀` and **`6 * G₀ + G_{mask2} ≤ 6 * c₀`**;
4. **`18 * P + G_{mask2} ≤ 12,474 + 54 * L`** unconditionally;
5. Under `#L₂(3) = 0`: **`18 * P + G_{mask2} ≤ 12,474`** and **`P = 693 → G_{mask2} = 0`**. -/
theorem conway99_g8915_outer_c4_hit_and_mask2_cut (hG : IsConway99 G) :
    let P := (prismFinset G).card
    let L := (l23Finset G).card
    let G0 := (isoG8915Finset G).card
    let c0 := (c4Class G 0).card
    let Gm2 := (mask2IsoG8915Finset G).card
    (∀ H ∈ isoG8915Finset G, 4 ≤ ((c4Class G 0).filter fun Q => IsG8915OuterC4 G H Q).card) ∧
    (∀ Q ∈ c4Finset G, ((isoG8915Finset G).filter fun H => IsG8915OuterC4 G H Q).card ≤ 4) ∧
    G0 ≤ c0 ∧
    6 * G0 + Gm2 ≤ 6 * c0 ∧
    18 * P + Gm2 ≤ 12474 + 54 * L ∧
    ((∀ M : Finset V, ¬ IsInducedL23 G M) →
      18 * P + Gm2 ≤ 12474 ∧ (P = 693 → Gm2 = 0)) := by
  intro P L G0 c0 Gm2
  let A3 : Finset (Finset V) := (c4Class G 0).filter fun Q =>
    ((isoG8915Finset G).filter fun H => IsG8915OuterC4 G H Q).card ≤ 3
  have himg2 : ({0, 2} : Finset (Fin 8)).image (g8915Aut 2) = {1, 2} := by decide
  have himg1 : ({0, 2} : Finset (Fin 8)).image (g8915Aut 1) = {0, 5} := by decide
  have himg3 : ({0, 2} : Finset (Fin 8)).image (g8915Aut 3) = {1, 5} := by decide
  have h4_per_H : ∀ H ∈ isoG8915Finset G,
      4 ≤ ((c4Class G 0).filter fun Q => IsG8915OuterC4 G H Q).card := by
    intro H hH
    obtain ⟨e⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2
    have hNoLocal : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H) := fun w _ hL =>
      (Finset.mem_filter.mp hH).2 (insert w H) hL (Finset.subset_insert w H)
    have hP1 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocal).2
    obtain ⟨p02, hp02_eq⟩ := Finset.card_eq_one.mp hP1.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨p12, hp12_eq⟩ := Finset.card_eq_one.mp hP1.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨p05, hp05_eq⟩ := Finset.card_eq_one.mp hP1.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨p15, hp15_eq⟩ := Finset.card_eq_one.mp hP1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hp02 : p02 ∈ attachClass H e {0, 2} := by rw [hp02_eq]; simp
    have hp12 : p12 ∈ attachClass H e {1, 2} := by rw [hp12_eq]; simp
    have hp05 : p05 ∈ attachClass H e {0, 5} := by rw [hp05_eq]; simp
    have hp15 : p15 ∈ attachClass H e {1, 5} := by rw [hp15_eq]; simp
    let Q3 : Finset V := {(e 3).1, (e 0).1, (e 2).1, p02}
    let Q4 : Finset V := {(e 4).1, (e 1).1, (e 2).1, p12}
    let Q6 : Finset V := {(e 6).1, (e 0).1, (e 5).1, p05}
    let Q7 : Finset V := {(e 7).1, (e 1).1, (e 5).1, p15}
    have hAt3 : IsG8915OuterC4At G H Q3 (e 3).1 := ⟨e, p02, hp02, rfl, rfl⟩
    have hAt4 : IsG8915OuterC4At G H Q4 (e 4).1 :=
      ⟨(g8915Aut 2).trans e, p12, by rw [attachClass_trans_aut, himg2]; exact hp12, rfl, rfl⟩
    have hAt6 : IsG8915OuterC4At G H Q6 (e 6).1 :=
      ⟨(g8915Aut 1).trans e, p05, by rw [attachClass_trans_aut, himg1]; exact hp05, rfl, rfl⟩
    have hAt7 : IsG8915OuterC4At G H Q7 (e 7).1 :=
      ⟨(g8915Aut 3).trans e, p15, by rw [attachClass_trans_aut, himg3]; exact hp15, rfl, rfl⟩
    have hnotH : ∀ {p : V} {S : Finset (Fin 8)}, p ∈ attachClass H e S → p ∉ H :=
      fun hp => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2
    have hnotMem : ∀ (i j k l : Fin 8) {p : V} {S : Finset (Fin 8)},
        p ∈ attachClass H e S → i ≠ j → i ≠ k → i ≠ l →
        (e i).1 ∉ ({(e j).1, (e k).1, (e l).1, p} : Finset V) := by
      intro i j k l p S hp hij hik hil hiQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiQ
      rcases hiQ with h | h | h | h
      · exact hij (e.injective (Subtype.ext h))
      · exact hik (e.injective (Subtype.ext h))
      · exact hil (e.injective (Subtype.ext h))
      · exact hnotH hp (h ▸ (e i).2)
    have hQ3_ne_Q4 : Q3 ≠ Q4 := fun h =>
      hnotMem 3 4 1 2 hp12 (by decide) (by decide) (by decide) (by have hm : (e 3).1 ∈ Q4 := h ▸ (by simp [Q3]); exact hm)
    have hQ3_ne_Q6 : Q3 ≠ Q6 := fun h =>
      hnotMem 3 6 0 5 hp05 (by decide) (by decide) (by decide) (by have hm : (e 3).1 ∈ Q6 := h ▸ (by simp [Q3]); exact hm)
    have hQ3_ne_Q7 : Q3 ≠ Q7 := fun h =>
      hnotMem 3 7 1 5 hp15 (by decide) (by decide) (by decide) (by have hm : (e 3).1 ∈ Q7 := h ▸ (by simp [Q3]); exact hm)
    have hQ4_ne_Q6 : Q4 ≠ Q6 := fun h =>
      hnotMem 4 6 0 5 hp05 (by decide) (by decide) (by decide) (by have hm : (e 4).1 ∈ Q6 := h ▸ (by simp [Q4]); exact hm)
    have hQ4_ne_Q7 : Q4 ≠ Q7 := fun h =>
      hnotMem 4 7 1 5 hp15 (by decide) (by decide) (by decide) (by have hm : (e 4).1 ∈ Q7 := h ▸ (by simp [Q4]); exact hm)
    have hQ6_ne_Q7 : Q6 ≠ Q7 := fun h =>
      hnotMem 6 7 1 5 hp15 (by decide) (by decide) (by decide) (by have hm : (e 6).1 ∈ Q7 := h ▸ (by simp [Q6]); exact hm)
    have hsub4 : ({Q3, Q4, Q6, Q7} : Finset (Finset V)) ⊆
        (c4Class G 0).filter fun Q => IsG8915OuterC4 G H Q := by
      intro Q hQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨outerC4At_mem_c4Class0 hG hAt3, ⟨(e 3).1, by simp [Q3], hAt3⟩⟩
      · exact Finset.mem_filter.mpr ⟨outerC4At_mem_c4Class0 hG hAt4, ⟨(e 4).1, by simp [Q4], hAt4⟩⟩
      · exact Finset.mem_filter.mpr ⟨outerC4At_mem_c4Class0 hG hAt6, ⟨(e 6).1, by simp [Q6], hAt6⟩⟩
      · exact Finset.mem_filter.mpr ⟨outerC4At_mem_c4Class0 hG hAt7, ⟨(e 7).1, by simp [Q7], hAt7⟩⟩
    have hcard4 : ({Q3, Q4, Q6, Q7} : Finset (Finset V)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hQ6_ne_Q7]
      · simp [hQ4_ne_Q6, hQ4_ne_Q7]
      · simp [hQ3_ne_Q4, hQ3_ne_Q6, hQ3_ne_Q7]
    calc 4 = ({Q3, Q4, Q6, Q7} : Finset (Finset V)).card := hcard4.symm
      _ ≤ ((c4Class G 0).filter fun Q => IsG8915OuterC4 G H Q).card := Finset.card_le_card hsub4
  have h2_per_m2 : ∀ H ∈ mask2IsoG8915Finset G,
      2 ≤ (A3.filter fun Q => IsG8915OuterC4 G H Q).card := by
    intro H hHm2
    obtain ⟨hH, ⟨e, hmask2⟩⟩ := Finset.mem_filter.mp hHm2
    have hNoLocal : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H) := fun w _ hL =>
      (Finset.mem_filter.mp hH).2 (insert w H) hL (Finset.subset_insert w H)
    have hP1 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocal).2
    obtain ⟨p02, hp02_eq⟩ := Finset.card_eq_one.mp hP1.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨p12, hp12_eq⟩ := Finset.card_eq_one.mp hP1.2.2.2.2.2.2.2.2.2.2.2.1
    have hp02 : p02 ∈ attachClass H e {0, 2} := by rw [hp02_eq]; simp
    have hp12 : p12 ∈ attachClass H e {1, 2} := by rw [hp12_eq]; simp
    let Q3 : Finset V := {(e 3).1, (e 0).1, (e 2).1, p02}
    let Q4 : Finset V := {(e 4).1, (e 1).1, (e 2).1, p12}
    have hAt3 : IsG8915OuterC4At G H Q3 (e 3).1 := ⟨e, p02, hp02, rfl, rfl⟩
    let e2 : g8915 ≃g G.induce (H : Set V) := (g8915Aut 2).trans e
    have hp12' : p12 ∈ attachClass H e2 {0, 2} := by
      dsimp only [e2]; rw [attachClass_trans_aut, himg2]; exact hp12
    have hAt4 : IsG8915OuterC4At G H Q4 (e 4).1 := ⟨e2, p12, hp12', rfl, rfl⟩
    have hmask2' : pGraphMask G H e2 = 2 := by
      dsimp only [e2]; rw [pGraphMask_trans_aut, hmask2]; decide
    have hQ3_c0 : Q3 ∈ c4Class G 0 := outerC4At_mem_c4Class0 hG hAt3
    have hQ4_c0 : Q4 ∈ c4Class G 0 := outerC4At_mem_c4Class0 hG hAt4
    have hQ3_hit3 : ((isoG8915Finset G).filter fun H' => IsG8915OuterC4 G H' Q3).card ≤ 3 := by
      have hcard_er : (Q3.erase (e 2).1).card = 3 := by
        have h4 : Q3.card = 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ3_c0).1).2.1
        rw [Finset.card_erase_of_mem (by simp [Q3]), h4]
      rw [← hcard_er]
      refine outerC4_hit_le_of_subset hG fun H' _ ⟨c, hcQ, hAt⟩ => ?_
      refine ⟨c, Finset.mem_erase.mpr ⟨?_, hcQ⟩, hAt⟩
      intro hceq
      subst hceq
      exact mask2_forbids_shared_rim_corner hG e hNoLocal hmask2 hp02 H' hAt
    have hQ4_hit3 : ((isoG8915Finset G).filter fun H' => IsG8915OuterC4 G H' Q4).card ≤ 3 := by
      have he2_2 : (e2 2).1 = (e 2).1 := rfl
      have hcard_er : (Q4.erase (e2 2).1).card = 3 := by
        have h4 : Q4.card = 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ4_c0).1).2.1
        rw [Finset.card_erase_of_mem (by rw [he2_2]; simp [Q4]), h4]
      rw [← hcard_er]
      refine outerC4_hit_le_of_subset hG fun H' _ ⟨c, hcQ, hAt⟩ => ?_
      refine ⟨c, Finset.mem_erase.mpr ⟨?_, hcQ⟩, hAt⟩
      intro hceq
      have hQ4_eq : Q4 = {(e2 3).1, (e2 0).1, (e2 2).1, p12} := rfl
      rw [hQ4_eq] at hAt
      subst hceq
      exact mask2_forbids_shared_rim_corner hG e2 hNoLocal hmask2' hp12' H' hAt
    have hQ3_ne_Q4 : Q3 ≠ Q4 := by
      intro hEq
      have h3_in : (e 3).1 ∈ Q4 := hEq ▸ by simp [Q3]
      simp only [Q4, Finset.mem_insert, Finset.mem_singleton] at h3_in
      rcases h3_in with h | h | h | h
      · exact absurd (e.injective (Subtype.ext h)) (by decide)
      · exact absurd (e.injective (Subtype.ext h)) (by decide)
      · exact absurd (e.injective (Subtype.ext h)) (by decide)
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp12).1).2 (h ▸ (e 3).2)
    have hsub2 : ({Q3, Q4} : Finset (Finset V)) ⊆ A3.filter fun Q => IsG8915OuterC4 G H Q := by
      intro Q hQ; simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hQ3_c0, hQ3_hit3⟩, ⟨(e 3).1, by simp [Q3], hAt3⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hQ4_c0, hQ4_hit3⟩, ⟨(e 4).1, by simp [Q4], hAt4⟩⟩
    calc 2 = ({Q3, Q4} : Finset (Finset V)).card := (Finset.card_pair hQ3_ne_Q4).symm
      _ ≤ (A3.filter fun Q => IsG8915OuterC4 G H Q).card := Finset.card_le_card hsub2
  have hdc_m2 : 2 * Gm2 ≤ 3 * A3.card := by
    have hL : 2 * Gm2 ≤ ∑ H ∈ mask2IsoG8915Finset G, (A3.filter fun Q => IsG8915OuterC4 G H Q).card := by
      calc 2 * Gm2 = ∑ _H ∈ mask2IsoG8915Finset G, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun H hH => h2_per_m2 H hH
    have hswap := double_count_zc (mask2IsoG8915Finset G) A3 (IsG8915OuterC4 G)
    have hR : ∑ Q ∈ A3, ((mask2IsoG8915Finset G).filter fun H => IsG8915OuterC4 G H Q).card ≤ 3 * A3.card := by
      calc ∑ Q ∈ A3, ((mask2IsoG8915Finset G).filter fun H => IsG8915OuterC4 G H Q).card
          ≤ ∑ Q ∈ A3, ((isoG8915Finset G).filter fun H => IsG8915OuterC4 G H Q).card :=
            Finset.sum_le_sum fun Q _ => Finset.card_le_card
              (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        _ ≤ ∑ _Q ∈ A3, 3 := Finset.sum_le_sum fun Q hQ => (Finset.mem_filter.mp hQ).2
        _ = 3 * A3.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    linarith only [hL, hswap, hR]
  have hdc_all : 4 * G0 + A3.card ≤ 4 * c0 := by
    have hL : 4 * G0 ≤ ∑ H ∈ isoG8915Finset G, ((c4Class G 0).filter fun Q => IsG8915OuterC4 G H Q).card := by
      calc 4 * G0 = ∑ _H ∈ isoG8915Finset G, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun H hH => h4_per_H H hH
    have hswap := double_count_zc (isoG8915Finset G) (c4Class G 0) (IsG8915OuterC4 G)
    have hA3_sub : A3 ⊆ c4Class G 0 := Finset.filter_subset _ _
    have hsplit : ∑ Q ∈ c4Class G 0, ((isoG8915Finset G).filter fun H => IsG8915OuterC4 G H Q).card =
        (∑ Q ∈ A3, ((isoG8915Finset G).filter fun H => IsG8915OuterC4 G H Q).card) +
        (∑ Q ∈ c4Class G 0 \ A3, ((isoG8915Finset G).filter fun H => IsG8915OuterC4 G H Q).card) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA3_sub]
    have hA3_ub : ∑ Q ∈ A3, ((isoG8915Finset G).filter fun H => IsG8915OuterC4 G H Q).card ≤ 3 * A3.card := by
      calc _ ≤ ∑ _Q ∈ A3, 3 := Finset.sum_le_sum fun Q hQ => (Finset.mem_filter.mp hQ).2
        _ = 3 * A3.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hA4_ub : ∑ Q ∈ c4Class G 0 \ A3, ((isoG8915Finset G).filter fun H => IsG8915OuterC4 G H Q).card ≤
        4 * (c4Class G 0 \ A3).card := by
      calc _ ≤ ∑ _Q ∈ c4Class G 0 \ A3, 4 := Finset.sum_le_sum fun Q hQ =>
              outerC4_hit_le_four hG (Finset.mem_filter.mp (Finset.mem_sdiff.mp hQ).1).1
        _ = 4 * (c4Class G 0 \ A3).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard_split : A3.card + (c4Class G 0 \ A3).card = c0 := by
      have := Finset.card_sdiff_add_card_eq_card hA3_sub
      dsimp only [c0]; omega
    linarith only [hL, hswap, hsplit, hA3_ub, hA4_ub, hcard_split]
  have hG0_le : G0 ≤ c0 := by omega
  have h6 : 6 * G0 + Gm2 ≤ 6 * c0 := by linarith only [hdc_m2, hdc_all]
  obtain ⟨_, _, hsum_c, h3P, _, hc2_9L, _⟩ := conway99_c4_partition_and_prism_counts hG
  have h18 : 18 * P + Gm2 ≤ 12474 + 54 * L := by
    dsimp only [P, L, G0, c0, Gm2] at h6 ⊢
    linarith only [h6, hsum_c, h3P, hc2_9L]
  refine ⟨h4_per_H, fun Q hQ => outerC4_hit_le_four hG hQ, hG0_le, h6, h18, fun hnoL => ?_⟩
  have hL0 : L = 0 := by
    dsimp only [L, l23Finset]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro M hM; exact hnoL M (Finset.mem_filter.mp hM).2
  exact ⟨by omega, fun hP => by omega⟩

end Mask2ExcessCut

/-! ### Section 3: Triangle-Shell Prism/`C₄` Bijections & `Z`-Cross-Edge Coupling -/

section ZCrossEdgeCoupling

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma fin8_lt_elim {P : Fin 8 → Fin 8 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h04 : P 0 4) (h05 : P 0 5) (h06 : P 0 6) (h07 : P 0 7)
    (h12 : P 1 2) (h13 : P 1 3) (h14 : P 1 4) (h15 : P 1 5) (h16 : P 1 6) (h17 : P 1 7)
    (h23 : P 2 3) (h24 : P 2 4) (h25 : P 2 5) (h26 : P 2 6) (h27 : P 2 7)
    (h34 : P 3 4) (h35 : P 3 5) (h36 : P 3 6) (h37 : P 3 7)
    (h45 : P 4 5) (h46 : P 4 6) (h47 : P 4 7)
    (h56 : P 5 6) (h57 : P 5 7) (h67 : P 6 7)
    {i j : Fin 8} (hij : i < j) : P i j := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact h01 | exact h02 | exact h03 | exact h04 | exact h05 | exact h06 | exact h07
    | exact h12 | exact h13 | exact h14 | exact h15 | exact h16 | exact h17
    | exact h23 | exact h24 | exact h25 | exact h26 | exact h27
    | exact h34 | exact h35 | exact h36 | exact h37
    | exact h45 | exact h46 | exact h47
    | exact h56 | exact h57 | exact h67

private lemma tri_rot1 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, c, a} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl; exact Or.inr (Or.inl rfl),
    by rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl⟩

private lemma tri_rot2 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, a, b} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl,
    by rintro (rfl | rfl | rfl); exact Or.inr (Or.inr rfl); exact Or.inl rfl; exact Or.inr (Or.inl rfl)⟩

private lemma prismGraph_tri_list :
    ((Finset.univ : Finset (Finset (Fin 6))).filter fun S =>
      S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → prismGraph.Adj u v) =
    {{0, 1, 2}, {3, 4, 5}} := by
  decide

private lemma prismGraph_tri_matching :
    ∀ S ∈ ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))),
      ∀ i ∈ S, ∃ j : Fin 6, j ∉ S ∧ prismGraph.Adj i j ∧
        (∀ k : Fin 6, k ∉ S → prismGraph.Adj i k → k = j) ∧
        (∀ j₁ : Fin 6, ∀ j₂ : Fin 6, j₁ ∉ S → j₂ ∉ S → j₁ ≠ j₂ → prismGraph.Adj j₁ j₂) := by
  decide

private lemma prismGraph_c4_cross_count :
    ∀ S ∈ ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))),
      ∀ i ∈ S, ∀ j : Fin 6, j ∉ S → prismGraph.Adj i j →
        (({{0, 1, 3, 4}, {1, 2, 4, 5}, {0, 2, 3, 5}} : Finset (Finset (Fin 6))).filter fun Q =>
          i ∈ Q ∧ j ∈ Q).card = 2 := by
  decide

private lemma prismGraph_c4_touch_tri :
    ∀ T ∈ ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))),
      ∀ Q ∈ ({{0, 1, 3, 4}, {1, 2, 4, 5}, {0, 2, 3, 5}} : Finset (Finset (Fin 6))),
        (T ∩ Q).card = 2 := by
  decide

private lemma prismGraph_c4_edge_split :
    ∀ Q ∈ ({{0, 1, 3, 4}, {1, 2, 4, 5}, {0, 2, 3, 5}} : Finset (Finset (Fin 6))),
      ∀ i ∈ Q, ∀ j ∈ Q, prismGraph.Adj i j →
        (i ∈ ({0, 1, 2} : Finset (Fin 6)) ∧ j ∈ ({0, 1, 2} : Finset (Fin 6))) ∨
        (i ∈ ({3, 4, 5} : Finset (Fin 6)) ∧ j ∈ ({3, 4, 5} : Finset (Fin 6))) ∨
        (i ∈ ({0, 1, 2} : Finset (Fin 6)) ∧ j ∈ ({3, 4, 5} : Finset (Fin 6))) ∨
        (j ∈ ({0, 1, 2} : Finset (Fin 6)) ∧ i ∈ ({3, 4, 5} : Finset (Fin 6))) := by
  decide

/-- The canonical `C₄` `{a, b, u, shellCross G a b u}` sharing edge `{a, b}` with triangle `{a, b, c}`. -/
private noncomputable def shellQAB (G : SimpleGraph V) [DecidableRel G.Adj] (a b u : V) : Finset V :=
  {a, b, u, shellCross G a b u}

private lemma shellHolonomy_swap_inv (hG : IsConway99 G) {a b c u : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hu : u ∈ triShellArm G a b c) :
    shellHolonomy G a c b (shellHolonomy G a b c u) = u ∧
    (shellHolonomy G a c b u = u ↔ shellHolonomy G a b c u = u) := by
  have h1 := shellCross_spec hG hab hbc hca hu
  have h2 := shellCross_spec hG hbc hca hab h1.1
  have h3 := shellCross_spec hG hca hab hbc h2.1
  set v := shellCross G a b u
  set w := shellCross G b c v
  set u' := shellCross G c a w
  have hu'A : u' ∈ triShellArm G a c b := triShellArm_swap (G := G) ▸ h3.1
  have hwC : w ∈ triShellArm G c b a := triShellArm_swap (G := G) ▸ h2.1
  have hvB : v ∈ triShellArm G b a c := triShellArm_swap (G := G) ▸ h1.1
  have hinv1 : shellCross G a c u' = w := (shellCross_spec hG hca hab hbc h2.1).2.2.1
  have hinv2 : shellCross G c b w = v := (shellCross_spec hG hbc hca hab h1.1).2.2.1
  have hinv3 : shellCross G b a v = u := (shellCross_spec hG hab hbc hca hu).2.2.1
  have hcomp : shellHolonomy G a c b u' = u := by
    unfold shellHolonomy; rw [hinv1, hinv2, hinv3]
  have hcomp' : shellHolonomy G a b c (shellHolonomy G a c b u) = u := by
    have hu' : u ∈ triShellArm G a c b := triShellArm_swap (G := G) ▸ hu
    have g1 := shellCross_spec hG hca.symm hbc.symm hab.symm hu'
    have g2 := shellCross_spec hG hbc.symm hab.symm hca.symm g1.1
    have g3 := shellCross_spec hG hab.symm hca.symm hbc.symm g2.1
    unfold shellHolonomy
    rw [g3.2.2.1, g2.2.2.1, g1.2.2.1]
  refine ⟨hcomp, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := congrArg (shellHolonomy G a b c) h
    rw [hcomp'] at h1; exact h1.symm
  · have h1 := congrArg (shellHolonomy G a c b) h
    have hcomp'' : shellHolonomy G a c b (shellHolonomy G a b c u) = u := hcomp
    rw [hcomp''] at h1; exact h1.symm

private lemma shellCross_maps_fixed (hG : IsConway99 G) {a b c u : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hu : u ∈ triShellArm G a b c) :
    shellCross G a b (shellHolonomy G a b c u) = shellHolonomy G b c a (shellCross G a b u) ∧
    (u ∈ shellFixed G a b c ↔ shellCross G a b u ∈ shellFixed G b c a) ∧
    (u ∈ shellMoved G a b c ↔ shellCross G a b u ∈ shellMoved G b c a) := by
  classical
  have h1 := shellCross_spec hG hab hbc hca hu
  have h2 := shellCross_spec hG hbc hca hab h1.1
  have h3 := shellCross_spec hG hca hab hbc h2.1
  have hconj : shellCross G a b (shellHolonomy G a b c u) = shellHolonomy G b c a (shellCross G a b u) := rfl
  have hiff : shellHolonomy G a b c u = u ↔ shellHolonomy G b c a (shellCross G a b u) = shellCross G a b u := by
    constructor
    · intro h; rw [← hconj, h]
    · intro h
      have h4 := congrArg (shellCross G b a) (hconj.trans h)
      have h3' : shellHolonomy G a b c u ∈ triShellArm G a b c := h3.1
      rw [(shellCross_spec hG hab hbc hca h3').2.2.1, h1.2.2.1] at h4
      exact h4
  refine ⟨hconj, ?_, ?_⟩
  · simp only [shellFixed, Finset.mem_filter]; exact ⟨fun ⟨_, h⟩ => ⟨h1.1, hiff.mp h⟩, fun ⟨_, h⟩ => ⟨hu, hiff.mpr h⟩⟩
  · simp only [shellMoved, Finset.mem_filter]; exact ⟨fun ⟨_, h⟩ => ⟨h1.1, fun h' => h (hiff.mpr h')⟩,
      fun ⟨_, h⟩ => ⟨hu, fun h' => h (hiff.mp h')⟩⟩

private lemma shellQAB_spec (hG : IsConway99 G) {a b c u : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hu : u ∈ triShellArm G a b c) :
    let v := shellCross G a b u
    let Q := shellQAB G a b u
    Q ∈ c4Finset G ∧
    ({a, b, c} : Finset V) ∩ Q = {a, b} ∧
    (G.Adj (shellTriMate G a b) (shellTriMate G u v) ↔ shellHolonomy G a b c u = u) ∧
    (G.Adj (shellTriMate G a u) (shellTriMate G b v) ↔
      shellCross G a b (shellTriMate G a u) = shellTriMate G b v) ∧
    c4PrismCount G Q =
      (if shellHolonomy G a b c u = u then 1 else 0) +
      (if shellCross G a b (shellTriMate G a u) = shellTriMate G b v then 1 else 0) := by
  classical
  intro v Q
  have ⟨hvB, huv, _, _⟩ := shellCross_spec hG hab hbc hca hu
  have hau : G.Adj a u := (SimpleGraph.mem_neighborFinset G _ _).mp
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
  have hbv : G.Adj b v := (SimpleGraph.mem_neighborFinset G _ _).mp
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvB))
  have ⟨hu_nb, hu_nc, _, hu_neb, hu_nec⟩ := triShellArm_not_adj_other hG hab hbc hca hu
  have ⟨hv_nc, hv_na, _, hv_nec, hv_nea⟩ := triShellArm_not_adj_other hG hbc hca hab hvB
  have hQ_eq : Q = {a, b, v, u} := by
    ext z; simp only [Q, shellQAB, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
  have hQ_c4 : Q ∈ c4Finset G := hQ_eq.symm ▸
    c4_mem_c4Finset hab hbv huv.symm hau.symm hv_nea.symm hu_neb.symm (fun h => hv_na h.symm) (fun h => hu_nb h.symm)
  have hTQ : ({a, b, c} : Finset V) ∩ Q = {a, b} := by
    ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Q, shellQAB]
    constructor
    · rintro ⟨rfl | rfl | rfl, hq⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases hq with h | h | h | h
        · exact absurd h hca.ne
        · exact absurd h hbc.ne.symm
        · exact absurd h.symm hu_nec
        · exact absurd h.symm hv_nec
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
  have hmab : shellTriMate G a b = c := (shellTriMate_eq_of_adj hG hab hca.symm hbc).symm
  have hdir1 : G.Adj (shellTriMate G a b) (shellTriMate G u v) ↔ shellHolonomy G a b c u = u := by
    rw [hmab]
    have hmuv_symm : shellTriMate G v u = shellTriMate G u v := by
      have hs := shellTriMate_spec hG huv.symm
      exact (shellTriMate_eq_of_adj hG huv hs.2.1 hs.1)
    constructor
    · intro hcw
      set w := shellTriMate G u v
      have huw : G.Adj u w := (shellTriMate_spec hG huv).1
      have hvw : G.Adj v w := (shellTriMate_spec hG huv).2.1
      have hwa : w ≠ a := fun h => by rw [h] at hvw; exact hv_na hvw
      have hwb : w ≠ b := fun h => by rw [h] at huw; exact hu_nb huw
      have hwC : w ∈ triShellArm G c a b :=
        Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwa, (SimpleGraph.mem_neighborFinset G _ _).mpr hcw⟩⟩
      have hw_eq : w = shellCross G b c v := shellCross_eq_of_mem hG hbc hca hab hvB hwC hvw
      have hu_eq : u = shellCross G c a w := shellCross_eq_of_mem hG hca hab hbc hwC hu huw.symm
      unfold shellHolonomy; rw [← hw_eq]; exact hu_eq.symm
    · intro hpi
      unfold shellHolonomy at hpi
      set w := shellCross G b c v
      have ⟨hwC, hvw, _, _⟩ := shellCross_spec hG hbc hca hab hvB
      have ⟨_, hwu, _, _⟩ := shellCross_spec hG hca hab hbc hwC
      have huw : G.Adj u w := by rw [← hpi]; exact hwu.symm
      have hcw : G.Adj c w := (SimpleGraph.mem_neighborFinset G _ _).mp
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwC))
      have hw_mate : w = shellTriMate G u v := shellTriMate_eq_of_adj hG huv huw hvw
      exact hw_mate ▸ hcw
  have hdir2 : G.Adj (shellTriMate G a u) (shellTriMate G b v) ↔
      shellCross G a b (shellTriMate G a u) = shellTriMate G b v := by
    have hmA := (shellTriMate_arm hG hab hbc hca hu).1
    have hmB := (shellTriMate_arm hG hbc hca hab hvB).1
    constructor
    · intro hadj; exact (shellCross_eq_of_mem hG hab hbc hca hmA hmB hadj).symm
    · intro heq; rw [← heq]; exact (shellCross_spec hG hab hbc hca hmA).2.1
  have hcnt := (c4_prism_cases_and_count hG hab hbv huv.symm hau.symm hv_nea.symm hu_neb.symm
    (fun h => hv_na h.symm) (fun h => hu_nb h.symm)).2.2
  have hmuv_comm : shellTriMate G v u = shellTriMate G u v := by
    have hs := shellTriMate_spec hG huv.symm
    exact shellTriMate_eq_of_adj hG huv hs.2.1 hs.1
  have hmau_comm : shellTriMate G u a = shellTriMate G a u := by
    have hs := shellTriMate_spec hG hau.symm
    exact shellTriMate_eq_of_adj hG hau hs.2.1 hs.1
  rw [← hQ_eq, hmuv_comm, hmau_comm] at hcnt
  have hdir2' : G.Adj (shellTriMate G b v) (shellTriMate G a u) ↔
      shellCross G a b (shellTriMate G a u) = shellTriMate G b v := by
    rw [G.adj_comm]; exact hdir2
  have heq1 : (if G.Adj (shellTriMate G a b) (shellTriMate G u v) then 1 else 0) =
      (if shellHolonomy G a b c u = u then 1 else 0) := by
    by_cases h : shellHolonomy G a b c u = u
    · rw [ite_eq_left (hdir1.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hdir1.mp h')), ite_eq_right h]
  have heq2 : (if G.Adj (shellTriMate G b v) (shellTriMate G a u) then 1 else 0) =
      (if shellCross G a b (shellTriMate G a u) = shellTriMate G b v then 1 else 0) := by
    by_cases h : shellCross G a b (shellTriMate G a u) = shellTriMate G b v
    · rw [ite_eq_left (hdir2'.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hdir2'.mp h')), ite_eq_right h]
  rw [heq1, heq2] at hcnt
  exact ⟨hQ_c4, hTQ, hdir1, hdir2, hcnt⟩

/-- Build the `8`-vertex induced `g8[915]` `H = {c, w, y, a, u, v', b, v}` from a fixed-arm mate
`u ∈ shellFixed G a b c` with `shellCross G a b (shellTriMate G a u) = shellTriMate G b (shellCross G a b u)`. -/
private lemma g8915_of_shell_arm_mate (hG : IsConway99 G) {a b c u : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hu : u ∈ shellFixed G a b c)
    (hmatch : shellCross G a b (shellTriMate G a u) = shellTriMate G b (shellCross G a b u)) :
    let v := shellCross G a b u
    let w := shellCross G b c v
    let y := shellTriMate G a u
    let v' := shellCross G a b y
    IsInducedG8915 G {c, w, y, a, u, v', b, v} := by
  classical
  intro v w y v'
  have huA : u ∈ triShellArm G a b c := (Finset.mem_filter.mp hu).1
  have hpi : shellCross G c a w = u := (Finset.mem_filter.mp hu).2
  have ⟨hvB, huv, _, _⟩ := shellCross_spec hG hab hbc hca huA
  have ⟨hwC, hvw, _, _⟩ := shellCross_spec hG hbc hca hab hvB
  have ⟨_, hwu, _, _⟩ := shellCross_spec hG hca hab hbc hwC
  have huw : G.Adj u w := by rw [← hpi]; exact hwu.symm
  have ⟨hyA, hyu_ne, _, _⟩ := shellTriMate_arm hG hab hbc hca huA
  have ⟨hv'B, hyv', _, _⟩ := shellCross_spec hG hab hbc hca hyA
  have hau : G.Adj a u := (SimpleGraph.mem_neighborFinset G _ _).mp
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huA))
  have hay : G.Adj a y := (shellTriMate_spec hG hau).1
  have huy : G.Adj u y := (shellTriMate_spec hG hau).2.1
  have hbv : G.Adj b v := (SimpleGraph.mem_neighborFinset G _ _).mp
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvB))
  have hbv' : G.Adj b v' := (SimpleGraph.mem_neighborFinset G _ _).mp
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv'B))
  have hmatch' : v' = shellTriMate G b v := hmatch
  have hvv' : G.Adj v v' := by rw [hmatch']; exact (shellTriMate_spec hG hbv).2.1
  have hvv'_ne : v ≠ v' := hvv'.ne
  have hcw : G.Adj c w := (SimpleGraph.mem_neighborFinset G _ _).mp
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwC))
  -- Disjointness & non-edges from triangle-shell structure
  have ⟨hu_nb, hu_nc, hu_nea, hu_neb, hu_nec⟩ := triShellArm_not_adj_other hG hab hbc hca huA
  have ⟨hy_nb, hy_nc, hy_nea, hy_neb, hy_nec⟩ := triShellArm_not_adj_other hG hab hbc hca hyA
  have ⟨hv_nc, hv_na, hv_neb, hv_nec, hv_nea⟩ := triShellArm_not_adj_other hG hbc hca hab hvB
  have ⟨hv'_nc, hv'_na, hv'_neb, hv'_nec, hv'_nea⟩ := triShellArm_not_adj_other hG hbc hca hab hv'B
  have ⟨hw_na, hw_nb, hw_nec, hw_nea, hw_neb⟩ := triShellArm_not_adj_other hG hca hab hbc hwC
  have hdAB := triShellArm_disjoint hG hab hbc hca
  have hdBC := triShellArm_disjoint hG hbc hca hab
  have hdCA := triShellArm_disjoint hG hca hab hbc
  have hwy_ne : w ≠ y := fun h => Finset.disjoint_left.mp hdCA hwC (by change w ∈ triShellArm G a b c; rw [h]; exact hyA)
  have hwu_ne : w ≠ u := fun h => Finset.disjoint_left.mp hdCA hwC (by change w ∈ triShellArm G a b c; rw [h]; exact huA)
  have hwv'_ne : w ≠ v' := fun h => Finset.disjoint_right.mp hdBC hwC (by change w ∈ triShellArm G b c a; rw [h]; exact hv'B)
  have hwv_ne : w ≠ v := fun h => Finset.disjoint_right.mp hdBC hwC (by change w ∈ triShellArm G b c a; rw [h]; exact hvB)
  have hyv'_ne : y ≠ v' := fun h => Finset.disjoint_left.mp hdAB hyA (by change y ∈ triShellArm G b c a; rw [h]; exact hv'B)
  have hyv_ne : y ≠ v := fun h => Finset.disjoint_left.mp hdAB hyA (by change y ∈ triShellArm G b c a; rw [h]; exact hvB)
  have huv'_ne : u ≠ v' := fun h => Finset.disjoint_left.mp hdAB huA (by rw [h]; exact hv'B)
  have huv_ne : u ≠ v := fun h => Finset.disjoint_left.mp hdAB huA (by rw [h]; exact hvB)
  have hwy_na : ¬ G.Adj w y := fun h => hyu_ne (by
    have h1 := shellCross_eq_of_mem hG hca hab hbc hwC hyA h
    exact h1.trans hpi)
  have hwv'_na : ¬ G.Adj w v' := fun h => hvv'_ne.symm (by
    have h1 := shellCross_eq_of_mem hG hbc.symm hab.symm hca.symm (triShellArm_swap (G := G) ▸ hwC)
      (triShellArm_swap (G := G) ▸ hv'B) h
    have h2 : shellCross G c b w = v := (shellCross_spec hG hbc hca hab hvB).2.2.1
    exact h1.trans h2)
  have hyv_na : ¬ G.Adj y v := fun h => hvv'_ne (shellCross_eq_of_mem hG hab hbc hca hyA hvB h)
  have huv'_na : ¬ G.Adj u v' := fun h => hvv'_ne.symm (shellCross_eq_of_mem hG hab hbc hca huA hv'B h)
  let f : Fin 8 → V
    | 0 => c | 1 => w | 2 => y | 3 => a | 4 => u | 5 => v' | 6 => b | _ => v
  have hpair : ∀ i j : Fin 8, i < j → f i ≠ f j ∧ (g8915.Adj i j ↔ G.Adj (f i) (f j)) := by
    intro i j hij
    refine fin8_lt_elim
      (P := fun i j => f i ≠ f j ∧ (g8915.Adj i j ↔ G.Adj (f i) (f j)))
      ⟨hcw.ne, ⟨fun _ => hcw, fun _ => by decide⟩⟩
      ⟨hy_nec.symm, ⟨fun h => absurd h (by decide), fun h => absurd h.symm hy_nc⟩⟩
      ⟨hca.ne, ⟨fun _ => hca, fun _ => by decide⟩⟩
      ⟨hu_nec.symm, ⟨fun h => absurd h (by decide), fun h => absurd h.symm hu_nc⟩⟩
      ⟨hv'_nec.symm, ⟨fun h => absurd h (by decide), fun h => absurd h.symm hv'_nc⟩⟩
      ⟨hbc.ne.symm, ⟨fun _ => hbc.symm, fun _ => by decide⟩⟩
      ⟨hv_nec.symm, ⟨fun h => absurd h (by decide), fun h => absurd h.symm hv_nc⟩⟩
      ⟨hwy_ne, ⟨fun h => absurd h (by decide), fun h => absurd h hwy_na⟩⟩
      ⟨hw_nea, ⟨fun h => absurd h (by decide), fun h => absurd h hw_na⟩⟩
      ⟨hwu_ne, ⟨fun _ => huw.symm, fun _ => by decide⟩⟩
      ⟨hwv'_ne, ⟨fun h => absurd h (by decide), fun h => absurd h hwv'_na⟩⟩
      ⟨hw_neb, ⟨fun h => absurd h (by decide), fun h => absurd h hw_nb⟩⟩
      ⟨hwv_ne, ⟨fun _ => hvw.symm, fun _ => by decide⟩⟩
      ⟨hy_nea, ⟨fun _ => hay.symm, fun _ => by decide⟩⟩
      ⟨hyu_ne, ⟨fun _ => huy.symm, fun _ => by decide⟩⟩
      ⟨hyv'_ne, ⟨fun _ => hyv', fun _ => by decide⟩⟩
      ⟨hy_neb, ⟨fun h => absurd h (by decide), fun h => absurd h hy_nb⟩⟩
      ⟨hyv_ne, ⟨fun h => absurd h (by decide), fun h => absurd h hyv_na⟩⟩
      ⟨hau.ne, ⟨fun _ => hau, fun _ => by decide⟩⟩
      ⟨hv'_nea.symm, ⟨fun h => absurd h (by decide), fun h => absurd h.symm hv'_na⟩⟩
      ⟨hab.ne, ⟨fun _ => hab, fun _ => by decide⟩⟩
      ⟨hv_nea.symm, ⟨fun h => absurd h (by decide), fun h => absurd h.symm hv_na⟩⟩
      ⟨huv'_ne, ⟨fun h => absurd h (by decide), fun h => absurd h huv'_na⟩⟩
      ⟨hu_neb, ⟨fun h => absurd h (by decide), fun h => absurd h hu_nb⟩⟩
      ⟨huv_ne, ⟨fun _ => huv, fun _ => by decide⟩⟩
      ⟨hv'_neb, ⟨fun _ => hbv'.symm, fun _ => by decide⟩⟩
      ⟨hvv'_ne.symm, ⟨fun _ => hvv'.symm, fun _ => by decide⟩⟩
      ⟨hbv.ne, ⟨fun _ => hbv, fun _ => by decide⟩⟩ hij
  have himg : (Finset.univ.image f : Finset V) = {c, w, y, a, u, v', b, v} := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
  exact ⟨castInduceIso' (mkIsoOfLt' g8915 f hpair) himg⟩

/-- Under `#L₂(3) = 0`, any `u ∈ F_{ab}` satisfies `α_a(u) ∈ N` and forbids triple attachment
`shellTriMate G c w = shellCross G a c y`. -/
private lemma shellFixed_mate_laws_of_no_l23 (hG : IsConway99 G)
    (hNoL23 : ∀ M : Finset V, ¬ IsInducedL23 G M)
    {a b c u : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hu : u ∈ shellFixed G a b c)
    (hmatch : shellCross G a b (shellTriMate G a u) = shellTriMate G b (shellCross G a b u)) :
    let v := shellCross G a b u
    let w := shellCross G b c v
    let y := shellTriMate G a u
    y ∈ shellMoved G a b c ∧ shellTriMate G c w ≠ shellCross G a c y := by
  classical
  intro v w y
  set v' := shellCross G a b y
  set H : Finset V := {c, w, y, a, u, v', b, v}
  obtain ⟨eH⟩ := g8915_of_shell_arm_mate hG hab hbc hca hu hmatch
  have hle2 : ∀ z : V, z ∉ H → (G.neighborFinset z ∩ H).card ≤ 2 :=
    (conway99_g8915_unique_profile_of_no_local_l23 hG eH fun z _ hL => hNoL23 _ hL).1
  have huA : u ∈ triShellArm G a b c := (Finset.mem_filter.mp hu).1
  have ⟨hvB, _, _, _⟩ := shellCross_spec hG hab hbc hca huA
  have ⟨hwC, _, _, _⟩ := shellCross_spec hG hbc hca hab hvB
  have ⟨hyA, _, _, _⟩ := shellTriMate_arm hG hab hbc hca huA
  have ⟨hv'B, _, _, _⟩ := shellCross_spec hG hab hbc hca hyA
  have hbv : G.Adj b v := (SimpleGraph.mem_neighborFinset G _ _).mp
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvB))
  have hvv'_ne : v ≠ v' := (hmatch ▸ (shellTriMate_spec hG hbv).2.1).ne
  have hdBC := triShellArm_disjoint hG hbc hca hab
  have hdCA := triShellArm_disjoint hG hca hab hbc
  have hT_disj_C := tri_disjoint_triShellArm hG hca hab hbc
  have hnotH_of_C : ∀ z ∈ triShellArm G c a b, z ≠ w → z ∉ H := by
    intro z hzC hzw hzH
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hzH
    rcases hzH with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.disjoint_left.mp hT_disj_C (by simp) hzC
    · exact hzw rfl
    · exact Finset.disjoint_left.mp hdCA hzC hyA
    · exact Finset.disjoint_left.mp hT_disj_C (by simp) hzC
    · exact Finset.disjoint_left.mp hdCA hzC huA
    · exact Finset.disjoint_right.mp hdBC hzC hv'B
    · exact Finset.disjoint_left.mp hT_disj_C (by simp) hzC
    · exact Finset.disjoint_right.mp hdBC hzC hvB
  constructor
  · refine Finset.mem_filter.mpr ⟨hyA, fun hpi_y => ?_⟩
    have hpi_y' : shellCross G c a (shellCross G b c v') = y := hpi_y
    set z := shellCross G b c v'
    have ⟨hzC, hv'z, hinv_z, _⟩ := shellCross_spec hG hbc hca hab hv'B
    have ⟨_, hzy, _, _⟩ := shellCross_spec hG hca hab hbc hzC
    have hzy' : G.Adj z y := by rw [← hpi_y']; exact hzy
    have hcz : G.Adj c z := (SimpleGraph.mem_neighborFinset G _ _).mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzC))
    have hzw : z ≠ w := fun h => hvv'_ne.symm (by
      have hinv_z' : shellCross G c b z = v' := hinv_z
      rw [← hinv_z', h]; exact (shellCross_spec hG hbc hca hab hvB).2.2.1)
    have hsub : ({c, y, v'} : Finset V) ⊆ G.neighborFinset z ∩ H := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hcz.symm, by simp [H]⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hzy', by simp [H]⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hv'z.symm, by simp [H]⟩
    have hcy : c ≠ y := (triShellArm_not_adj_other hG hab hbc hca hyA).2.2.2.2.symm
    have hcv' : c ≠ v' := (triShellArm_not_adj_other hG hbc hca hab hv'B).2.2.2.1.symm
    have hyv' : y ≠ v' := fun h => Finset.disjoint_left.mp (triShellArm_disjoint hG hab hbc hca) hyA
      (by change y ∈ triShellArm G b c a; rw [h]; exact hv'B)
    have hcard3 : ({c, y, v'} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hyv']; simp [hcy, hcv']
    have hle := hle2 z (hnotH_of_C z hzC hzw)
    have hge := Finset.card_le_card hsub
    linarith only [hle, hge, hcard3]
  · intro heq
    set z := shellCross G a c y
    have hyA' : y ∈ triShellArm G a c b := triShellArm_swap (G := G) ▸ hyA
    have ⟨hzC', hyz, _, _⟩ := shellCross_spec hG hca.symm hbc.symm hab.symm hyA'
    have hzC : z ∈ triShellArm G c a b := triShellArm_swap (G := G) ▸ hzC'
    have hcw : G.Adj c w := (SimpleGraph.mem_neighborFinset G _ _).mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwC))
    have hcz : G.Adj c z := (SimpleGraph.mem_neighborFinset G _ _).mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzC))
    have hwz : G.Adj w z := heq ▸ (shellTriMate_spec hG hcw).2.1
    have hzw : z ≠ w := hwz.ne.symm
    have hsub : ({c, w, y} : Finset V) ⊆ G.neighborFinset z ∩ H := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hcz.symm, by simp [H]⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwz.symm, by simp [H]⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hyz.symm, by simp [H]⟩
    have hcy : c ≠ y := (triShellArm_not_adj_other hG hab hbc hca hyA).2.2.2.2.symm
    have hwy : w ≠ y := fun h => Finset.disjoint_left.mp hdCA hwC
      (by change w ∈ triShellArm G a b c; rw [h]; exact hyA)
    have hcard3 : ({c, w, y} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hwy]; simp [hcw.ne, hcy]
    have hle := hle2 z (hnotH_of_C z hzC hzw)
    have hge := Finset.card_le_card hsub
    linarith only [hle, hge, hcard3]

/-- Exact correspondence between prisms containing `{a, b, c}` and fixed points `u ∈ shellFixed G a b c`. -/
private lemma prism_containing_tri_iff (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) (K : Finset V) :
    (K ∈ prismFinset G ∧ ({a, b, c} : Finset V) ⊆ K) ↔
      ∃ u ∈ shellFixed G a b c,
        K = {a, b, c, u, shellCross G a b u, shellCross G b c (shellCross G a b u)} := by
  classical
  constructor
  · rintro ⟨hK, hTK⟩
    obtain ⟨eK⟩ := (Finset.mem_filter.mp hK).2
    let S : Finset (Fin 6) := Finset.univ.filter fun i => (eK i).1 ∈ ({a, b, c} : Finset V)
    have hS_img : S.image (fun i => (eK i).1) = {a, b, c} := by
      ext z; simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hz⟩ => hz ▸ hi, fun hz => ⟨eK.symm ⟨z, hTK hz⟩, by simp [hz], by simp⟩⟩
    have hT3 : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]; simp [hab.ne, hca.ne.symm]
    have hS_card : S.card = 3 := by
      have := Finset.card_image_of_injective S (fun _ _ h => eK.injective (Subtype.ext h))
      rw [hS_img, hT3] at this; exact this.symm
    have hS_cl : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → prismGraph.Adj i j := by
      intro i hi j hj hij
      refine eK.map_rel_iff.mp ?_
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      have hne : (eK i).1 ≠ (eK j).1 := fun h => hij (eK.injective (Subtype.ext h))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
      change G.Adj (eK i).1 (eK j).1
      rcases hi' with hi' | hi' | hi' <;> rcases hj' with hj' | hj' | hj' <;>
        rw [hi', hj'] at hne ⊢
      · exact absurd rfl hne
      · exact hab
      · exact hca.symm
      · exact hab.symm
      · exact absurd rfl hne
      · exact hbc
      · exact hca
      · exact hbc.symm
      · exact absurd rfl hne
    have hS_mem : S ∈ ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))) := by
      rw [← prismGraph_tri_list]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_card, hS_cl⟩
    let ia := eK.symm ⟨a, hTK (by simp)⟩
    let ib := eK.symm ⟨b, hTK (by simp)⟩
    let ic := eK.symm ⟨c, hTK (by simp)⟩
    have hia : ia ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ia]⟩
    have hib : ib ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ib]⟩
    have hic : ic ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ic]⟩
    obtain ⟨iu, hiu_notS, hia_iu, _, hcl_out⟩ := prismGraph_tri_matching S hS_mem ia hia
    obtain ⟨iv, hiv_notS, hib_iv, _, _⟩ := prismGraph_tri_matching S hS_mem ib hib
    obtain ⟨iw, hiw_notS, hic_iw, _, _⟩ := prismGraph_tri_matching S hS_mem ic hic
    set u := (eK iu).1
    set v := (eK iv).1
    set w := (eK iw).1
    have hnotT : ∀ {j : Fin 6}, j ∉ S → (eK j).1 ≠ a ∧ (eK j).1 ≠ b ∧ (eK j).1 ≠ c := by
      intro j hj
      have hj' : (eK j).1 ∉ ({a, b, c} : Finset V) := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj'
      exact ⟨hj'.1, hj'.2.1, hj'.2.2⟩
    have hau : G.Adj a u := by simpa [ia, u] using eK.map_rel_iff.mpr hia_iu
    have hbv : G.Adj b v := by simpa [ib, v] using eK.map_rel_iff.mpr hib_iv
    have hcw : G.Adj c w := by simpa [ic, w] using eK.map_rel_iff.mpr hic_iw
    have huA : u ∈ triShellArm G a b c :=
      Finset.mem_erase.mpr ⟨(hnotT hiu_notS).2.2, Finset.mem_erase.mpr ⟨(hnotT hiu_notS).2.1,
        (SimpleGraph.mem_neighborFinset G _ _).mpr hau⟩⟩
    have hvB : v ∈ triShellArm G b c a :=
      Finset.mem_erase.mpr ⟨(hnotT hiv_notS).1, Finset.mem_erase.mpr ⟨(hnotT hiv_notS).2.2,
        (SimpleGraph.mem_neighborFinset G _ _).mpr hbv⟩⟩
    have hwC : w ∈ triShellArm G c a b :=
      Finset.mem_erase.mpr ⟨(hnotT hiw_notS).2.1, Finset.mem_erase.mpr ⟨(hnotT hiw_notS).1,
        (SimpleGraph.mem_neighborFinset G _ _).mpr hcw⟩⟩
    have hiu_iv : iu ≠ iv := fun h => Finset.disjoint_left.mp (triShellArm_disjoint hG hab hbc hca) huA (by
      show u ∈ triShellArm G b c a; simp only [u, h]; exact hvB)
    have hiv_iw : iv ≠ iw := fun h => Finset.disjoint_left.mp (triShellArm_disjoint hG hbc hca hab) hvB (by
      show v ∈ triShellArm G c a b; simp only [v, h]; exact hwC)
    have hiw_iu : iw ≠ iu := fun h => Finset.disjoint_left.mp (triShellArm_disjoint hG hca hab hbc) hwC (by
      show w ∈ triShellArm G a b c; simp only [w, h]; exact huA)
    have huv : G.Adj u v := eK.map_rel_iff.mpr (hcl_out iu iv hiu_notS hiv_notS hiu_iv)
    have hvw : G.Adj v w := eK.map_rel_iff.mpr (hcl_out iv iw hiv_notS hiw_notS hiv_iw)
    have hwu : G.Adj w u := eK.map_rel_iff.mpr (hcl_out iw iu hiw_notS hiu_notS hiw_iu)
    have hv_eq : v = shellCross G a b u := shellCross_eq_of_mem hG hab hbc hca huA hvB huv
    have hw_eq : w = shellCross G b c v := shellCross_eq_of_mem hG hbc hca hab hvB hwC hvw
    have hu_eq : u = shellCross G c a w := shellCross_eq_of_mem hG hca hab hbc hwC huA hwu
    have hu_fix : u ∈ shellFixed G a b c :=
      Finset.mem_filter.mpr ⟨huA, by unfold shellHolonomy; rw [← hv_eq, ← hw_eq, ← hu_eq]⟩
    have hK_eq : K = {a, b, c, u, v, w} := by
      have hsub : ({a, b, c, u, v, w} : Finset V) ⊆ K := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hTK (by simp)
        · exact hTK (by simp)
        · exact hTK (by simp)
        · exact (eK iu).2
        · exact (eK iv).2
        · exact (eK iw).2
      have hK6 : K.card = 6 := by
        have := Fintype.card_congr eK.toEquiv; simpa using this.symm
      have h6_card : ({a, b, c, u, v, w} : Finset V).card = 6 := by
        have hdisj : Disjoint ({a, b, c} : Finset V) ({u, v, w} : Finset V) := by
          rw [Finset.disjoint_right]
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · have := hnotT hiu_notS; simp [u, this.1, this.2.1, this.2.2]
          · have := hnotT hiv_notS; simp [v, this.1, this.2.1, this.2.2]
          · have := hnotT hiw_notS; simp [w, this.1, this.2.1, this.2.2]
        have heq_u : ({a, b, c, u, v, w} : Finset V) = {a, b, c} ∪ {u, v, w} := by
          ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        have huvw3 : ({u, v, w} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hvw.ne]; simp [huv.ne, hwu.ne.symm]
        rw [heq_u, Finset.card_union_of_disjoint hdisj, hT3, huvw3]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    exact ⟨u, hu_fix, by rw [hK_eq, hw_eq, hv_eq]⟩
  · rintro ⟨u, hu_fix, rfl⟩
    have huA : u ∈ triShellArm G a b c := (Finset.mem_filter.mp hu_fix).1
    have hpi : shellCross G c a (shellCross G b c (shellCross G a b u)) = u := (Finset.mem_filter.mp hu_fix).2
    have ⟨hvB, huv, _, _⟩ := shellCross_spec hG hab hbc hca huA
    have ⟨hwC, hvw, _, _⟩ := shellCross_spec hG hbc hca hab hvB
    have ⟨_, hwu, _, _⟩ := shellCross_spec hG hca hab hbc hwC
    have huw : G.Adj u (shellCross G b c (shellCross G a b u)) := by
      have h := hwu.symm; rw [hpi] at h; exact h
    have hcw : G.Adj c (shellCross G b c (shellCross G a b u)) := (SimpleGraph.mem_neighborFinset G _ _).mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwC))
    have hmab : shellTriMate G a b = c := (shellTriMate_eq_of_adj hG hab hca.symm hbc).symm
    have hmuv : shellTriMate G (shellCross G a b u) u = shellCross G b c (shellCross G a b u) :=
      (shellTriMate_eq_of_adj hG huv.symm hvw huw).symm
    have hau : G.Adj a u := (SimpleGraph.mem_neighborFinset G _ _).mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huA))
    have hbv : G.Adj b (shellCross G a b u) := (SimpleGraph.mem_neighborFinset G _ _).mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvB))
    have ⟨hu_nb, _, _, hu_neb, _⟩ := triShellArm_not_adj_other hG hab hbc hca huA
    have ⟨_, hv_na, _, _, hv_nea⟩ := triShellArm_not_adj_other hG hbc hca hab hvB
    have hK_mem := mk_prism_of_c4_mates hG hab hbv huv.symm hau.symm hv_nea.symm hu_neb.symm
      (fun h => hv_na h.symm) (fun h => hu_nb h.symm) (by rw [hmab, hmuv]; exact hcw)
    rw [hmab, hmuv] at hK_mem
    have hK_eq : ({a, b, shellCross G a b u, u, c, shellCross G b c (shellCross G a b u)} : Finset V) =
        {a, b, c, u, shellCross G a b u, shellCross G b c (shellCross G a b u)} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    refine ⟨hK_eq ▸ hK_mem, fun z hz => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))

private lemma triFixedArmVerts_eq_shellFixed (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    triFixedArmVerts G {a, b, c} a = shellFixed G a b c := by
  classical
  have hArm : G.neighborFinset a \ ({a, b, c} : Finset V) = triShellArm G a b c := by
    ext u; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, not_or, triShellArm, Finset.mem_erase]
    exact ⟨fun ⟨hau, _, hub, huc⟩ => ⟨huc, hub, hau⟩,
      fun ⟨huc, hub, hau⟩ => ⟨hau, hau.ne.symm, hub, huc⟩⟩
  ext u
  simp only [triFixedArmVerts, hArm, Finset.mem_filter]
  constructor
  · rintro ⟨huA, K, hK, hTK, huK⟩
    obtain ⟨u', hu'_fix, hK_eq⟩ := (prism_containing_tri_iff hG hab hbc hca K).mp ⟨hK, hTK⟩
    rw [hK_eq] at huK
    have hu'A : u' ∈ triShellArm G a b c := (Finset.mem_filter.mp hu'_fix).1
    have hv'B := (shellCross_spec hG hab hbc hca hu'A).1
    have hw'C := (shellCross_spec hG hbc hca hab hv'B).1
    have hdAB := triShellArm_disjoint hG hab hbc hca
    have hdCA := triShellArm_disjoint hG hca hab hbc
    have hdTA := tri_disjoint_triShellArm hG hab hbc hca
    simp only [Finset.mem_insert, Finset.mem_singleton] at huK
    rcases huK with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd huA (Finset.disjoint_left.mp hdTA (by simp))
    · exact absurd huA (Finset.disjoint_left.mp hdTA (by simp))
    · exact absurd huA (Finset.disjoint_left.mp hdTA (by simp))
    · exact hu'_fix
    · exact absurd hv'B (Finset.disjoint_left.mp hdAB huA)
    · exact absurd huA (Finset.disjoint_left.mp hdCA hw'C)
  · intro hu_fix
    have huA : u ∈ triShellArm G a b c := (Finset.mem_filter.mp hu_fix).1
    have hK := (prism_containing_tri_iff hG hab hbc hca
      {a, b, c, u, shellCross G a b u, shellCross G b c (shellCross G a b u)}).mpr ⟨u, hu_fix, rfl⟩
    exact ⟨huA, _, hK.1, hK.2, by simp⟩

private lemma triPrismCount_eq_shellFixed_card (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    triPrismCount G {a, b, c} = (shellFixed G a b c).card := by
  classical
  unfold triPrismCount
  refine (Finset.card_bij
    (fun u _ => ({a, b, c, u, shellCross G a b u, shellCross G b c (shellCross G a b u)} : Finset V))
    ?_ ?_ ?_).symm
  · intro u hu
    have hK := (prism_containing_tri_iff hG hab hbc hca _).mpr ⟨u, hu, rfl⟩
    exact Finset.mem_filter.mpr hK
  · intro u₁ hu₁ u₂ hu₂ hEq
    have hu₁A : u₁ ∈ triShellArm G a b c := (Finset.mem_filter.mp hu₁).1
    have hu₂A : u₂ ∈ triShellArm G a b c := (Finset.mem_filter.mp hu₂).1
    have hv₂B := (shellCross_spec hG hab hbc hca hu₂A).1
    have hw₂C := (shellCross_spec hG hbc hca hab hv₂B).1
    have hm : u₁ ∈ ({a, b, c, u₂, shellCross G a b u₂, shellCross G b c (shellCross G a b u₂)} : Finset V) :=
      hEq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hu₁A (Finset.disjoint_left.mp (tri_disjoint_triShellArm hG hab hbc hca) (by simp))
    · exact absurd hu₁A (Finset.disjoint_left.mp (tri_disjoint_triShellArm hG hab hbc hca) (by simp))
    · exact absurd hu₁A (Finset.disjoint_left.mp (tri_disjoint_triShellArm hG hab hbc hca) (by simp))
    · rfl
    · exact absurd hv₂B (Finset.disjoint_left.mp (triShellArm_disjoint hG hab hbc hca) hu₁A)
    · exact absurd hu₁A (Finset.disjoint_left.mp (triShellArm_disjoint hG hca hab hbc) hw₂C)
  · intro K hK
    obtain ⟨u, hu, hKeq⟩ := (prism_containing_tri_iff hG hab hbc hca K).mp (Finset.mem_filter.mp hK)
    exact ⟨u, hu, hKeq.symm⟩

/-- Exact `36`-`C₄` partition of all `C₄`s sharing an edge with `{a, b, c}` across the `3` arms. -/
private lemma triC4_touching_partition (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (P : Finset V → Prop) [DecidablePred P] :
    ((c4Finset G).filter fun Q => (({a, b, c} : Finset V) ∩ Q).card = 2 ∧ P Q).card =
      ((triShellArm G a b c).filter fun u => P (shellQAB G a b u)).card +
      ((triShellArm G b c a).filter fun v => P (shellQAB G b c v)).card +
      ((triShellArm G c a b).filter fun w => P (shellQAB G c a w)).card := by
  classical
  have hQ_of_edge : ∀ {x y z : V} {Q : Finset V},
      G.Adj x y → G.Adj y z → G.Adj z x → Q ∈ c4Finset G →
      ({x, y, z} : Finset V) ∩ Q = {x, y} →
      ∃ u ∈ triShellArm G x y z, Q = shellQAB G x y u := by
    intro x y z Q hxy hyz hzx hQ hTQ
    obtain ⟨hQ4, hQreg⟩ := (Finset.mem_filter.mp hQ).2
    have hxQ : x ∈ Q := (Finset.mem_inter.mp (show x ∈ ({x, y, z} : Finset V) ∩ Q by rw [hTQ]; simp)).2
    have hyQ : y ∈ Q := (Finset.mem_inter.mp (show y ∈ ({x, y, z} : Finset V) ∩ Q by rw [hTQ]; simp)).2
    have hz_notQ : z ∉ Q := fun h => by
      have hm : z ∈ ({x, y} : Finset V) := hTQ ▸ Finset.mem_inter.mpr ⟨by simp, h⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hzx.ne rfl
      · exact hyz.ne.symm rfl
    have hy_in_Nx : y ∈ G.neighborFinset x ∩ Q :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxy, hyQ⟩
    have hNx_er : ((G.neighborFinset x ∩ Q).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem hy_in_Nx, hQreg x hxQ]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hNx_er
    have hu_in : u ∈ (G.neighborFinset x ∩ Q).erase y := by rw [hu_eq]; simp
    obtain ⟨huy, hu_int⟩ := Finset.mem_erase.mp hu_in
    obtain ⟨hxu, huQ⟩ := Finset.mem_inter.mp hu_int
    have hxu' : G.Adj x u := (SimpleGraph.mem_neighborFinset G _ _).mp hxu
    have huz : u ≠ z := fun h => hz_notQ (h ▸ huQ)
    have huA : u ∈ triShellArm G x y z :=
      Finset.mem_erase.mpr ⟨huz, Finset.mem_erase.mpr ⟨huy, hxu⟩⟩
    have hx_in_Ny : x ∈ G.neighborFinset y ∩ Q :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxy.symm, hxQ⟩
    have hNy_er : ((G.neighborFinset y ∩ Q).erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hx_in_Ny, hQreg y hyQ]
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hNy_er
    have hv_in : v ∈ (G.neighborFinset y ∩ Q).erase x := by rw [hv_eq]; simp
    obtain ⟨hvx, hv_int⟩ := Finset.mem_erase.mp hv_in
    obtain ⟨hyv, hvQ⟩ := Finset.mem_inter.mp hv_int
    have hvz : v ≠ z := fun h => hz_notQ (h ▸ hvQ)
    have hvB : v ∈ triShellArm G y z x :=
      Finset.mem_erase.mpr ⟨hvx, Finset.mem_erase.mpr ⟨hvz, hyv⟩⟩
    have huv_ne : u ≠ v := fun h => Finset.disjoint_left.mp (triShellArm_disjoint hG hxy hyz hzx) huA (h ▸ hvB)
    have hQsub : ({x, y, u, v} : Finset V) ⊆ Q := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    have h4_eq : ({x, y, u, v} : Finset V).card = 4 := by
      have ⟨_, _, hux, _, _⟩ := triShellArm_not_adj_other hG hxy hyz hzx huA
      have ⟨_, _, hvy, _, _⟩ := triShellArm_not_adj_other hG hyz hzx hxy hvB
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair huv_ne]
      · simp [huy.symm, hvy.symm]
      · simp [hxy.ne, hux.symm, hvx.symm]
    have hQeq : Q = {x, y, u, v} := (Finset.eq_of_subset_of_card_le hQsub (by omega)).symm
    -- `u` has degree `2` in `Q = {x, y, u, v}`, and `u ≁ y`, so `u ~ v`!
    have huv : G.Adj u v := by
      have hdeg_u := hQreg u huQ
      have h_nb_sub : G.neighborFinset u ∩ Q ⊆ {x, v} := by
        intro t ht
        obtain ⟨hut, htQ⟩ := Finset.mem_inter.mp ht
        have hut' : G.Adj u t := (SimpleGraph.mem_neighborFinset G _ _).mp hut
        rw [hQeq] at htQ
        simp only [Finset.mem_insert, Finset.mem_singleton] at htQ ⊢
        rcases htQ with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hut' (triShellArm_not_adj_other hG hxy hyz hzx huA).1
        · exact absurd hut' (G.loopless.irrefl _)
        · exact Or.inr rfl
      have hv_eq_sub : G.neighborFinset u ∩ Q = {x, v} :=
        Finset.eq_of_subset_of_card_le h_nb_sub (by rw [hdeg_u, Finset.card_pair hvx.symm])
      exact (SimpleGraph.mem_neighborFinset G _ _).mp
        (Finset.mem_inter.mp (show v ∈ G.neighborFinset u ∩ Q by rw [hv_eq_sub]; simp)).1
    have hv_cross : v = shellCross G x y u := shellCross_eq_of_mem hG hxy hyz hzx huA hvB huv
    exact ⟨u, huA, by rw [hQeq, hv_cross]; rfl⟩
  let S_ab := (c4Finset G).filter fun Q => ({a, b, c} : Finset V) ∩ Q = {a, b} ∧ P Q
  let S_bc := (c4Finset G).filter fun Q => ({a, b, c} : Finset V) ∩ Q = {b, c} ∧ P Q
  let S_ca := (c4Finset G).filter fun Q => ({a, b, c} : Finset V) ∩ Q = {c, a} ∧ P Q
  have hT_card2 : ∀ Q : Finset V, (({a, b, c} : Finset V) ∩ Q).card = 2 ↔
      ({a, b, c} : Finset V) ∩ Q = {a, b} ∨
      ({a, b, c} : Finset V) ∩ Q = {b, c} ∨
      ({a, b, c} : Finset V) ∩ Q = {c, a} := by
    intro Q; constructor
    · intro h2
      have hsub : ({a, b, c} : Finset V) ∩ Q ⊆ {a, b, c} := Finset.inter_subset_left
      have hT3 : ({a, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]; simp [hab.ne, hca.ne.symm]
      have hsdiff : ({a, b, c} \ (({a, b, c} : Finset V) ∩ Q)).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hsub; omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hsdiff
      have hz_mem : z ∈ ({a, b, c} : Finset V) :=
        (Finset.mem_sdiff.mp (show z ∈ {a, b, c} \ (({a, b, c} : Finset V) ∩ Q) by rw [hz_eq]; simp)).1
      have hcompl : ({a, b, c} : Finset V) ∩ Q = ({a, b, c} : Finset V).erase z := by
        ext t; constructor
        · intro ht
          refine Finset.mem_erase.mpr ⟨fun htz => ?_, Finset.mem_inter.mp ht |>.1⟩
          exact (Finset.mem_sdiff.mp (show z ∈ {a, b, c} \ (({a, b, c} : Finset V) ∩ Q) by rw [hz_eq]; simp)).2
            (htz ▸ ht)
        · intro ht
          obtain ⟨htz, htT⟩ := Finset.mem_erase.mp ht
          by_contra hnot
          have : t ∈ ({a, b, c} \ (({a, b, c} : Finset V) ∩ Q)) := Finset.mem_sdiff.mpr ⟨htT, hnot⟩
          rw [hz_eq, Finset.mem_singleton] at this; exact htz this
      rw [hcompl]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
      rcases hz_mem with rfl | rfl | rfl
      · right; left; ext t; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨htz, h⟩ => h.resolve_left htz,
          fun h => ⟨by rcases h with rfl | rfl; exact hab.ne.symm; exact hca.ne, Or.inr h⟩⟩
      · right; right; ext t; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨htz, h⟩ => by rcases h with rfl | rfl | rfl; exact Or.inr rfl; exact absurd rfl htz; exact Or.inl rfl,
          fun h => ⟨by rcases h with rfl | rfl; exact hbc.ne.symm; exact hab.ne,
            by rcases h with rfl | rfl; exact Or.inr (Or.inr rfl); exact Or.inl rfl⟩⟩
      · left; ext t; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨htz, h⟩ => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl htz,
          fun h => ⟨by rcases h with rfl | rfl; exact hca.ne.symm; exact hbc.ne,
            by rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)⟩⟩
    · rintro (h | h | h) <;> rw [h]
      · exact Finset.card_pair hab.ne
      · exact Finset.card_pair hbc.ne
      · exact Finset.card_pair hca.ne
  have hunion : ((c4Finset G).filter fun Q => (({a, b, c} : Finset V) ∩ Q).card = 2 ∧ P Q) =
      S_ab ∪ S_bc ∪ S_ca := by
    ext Q; simp only [Finset.mem_filter, Finset.mem_union, S_ab, S_bc, S_ca, hT_card2]; tauto
  have hd_ab_bc : Disjoint S_ab S_bc := by
    rw [Finset.disjoint_left]; intro Q h1 h2
    have heq : ({a, b} : Finset V) = {b, c} := (Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1
    have ha_in : a ∈ ({b, c} : Finset V) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
    rcases ha_in with h | h; exact hab.ne h; exact hca.ne.symm h
  have hd_bc_ca : Disjoint S_bc S_ca := by
    rw [Finset.disjoint_left]; intro Q h1 h2
    have heq : ({b, c} : Finset V) = {c, a} := (Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1
    have hb_in : b ∈ ({c, a} : Finset V) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
    rcases hb_in with h | h; exact hbc.ne h; exact hab.ne.symm h
  have hd_ca_ab : Disjoint S_ca S_ab := by
    rw [Finset.disjoint_left]; intro Q h1 h2
    have heq : ({c, a} : Finset V) = {a, b} := (Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1
    have hc_in : c ∈ ({a, b} : Finset V) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
    rcases hc_in with h | h; exact hca.ne h; exact hbc.ne.symm h
  have hbij_arm : ∀ {x y z : V}, G.Adj x y → G.Adj y z → G.Adj z x →
      ((c4Finset G).filter fun Q => ({x, y, z} : Finset V) ∩ Q = {x, y} ∧ P Q).card =
      ((triShellArm G x y z).filter fun u => P (shellQAB G x y u)).card := by
    intro x y z hxy hyz hzx
    refine (Finset.card_bij (fun u _ => shellQAB G x y u) ?_ ?_ ?_).symm
    · intro u hu
      obtain ⟨huA, hPu⟩ := Finset.mem_filter.mp hu
      have hsp := shellQAB_spec hG hxy hyz hzx huA
      exact Finset.mem_filter.mpr ⟨hsp.1, hsp.2.1, hPu⟩
    · intro u₁ hu₁ u₂ hu₂ hEq
      have hu₁A := (Finset.mem_filter.mp hu₁).1
      have hu₂A := (Finset.mem_filter.mp hu₂).1
      have hv₂B := (shellCross_spec hG hxy hyz hzx hu₂A).1
      have hm : u₁ ∈ shellQAB G x y u₂ := hEq ▸ by simp [shellQAB]
      simp only [shellQAB, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact absurd hu₁A (Finset.disjoint_left.mp (tri_disjoint_triShellArm hG hxy hyz hzx) (by simp))
      · exact absurd hu₁A (Finset.disjoint_left.mp (tri_disjoint_triShellArm hG hxy hyz hzx) (by simp))
      · rfl
      · exact absurd hv₂B (Finset.disjoint_left.mp (triShellArm_disjoint hG hxy hyz hzx) hu₁A)
    · intro Q hQ
      obtain ⟨hQc4, hTQ, hPQ⟩ := Finset.mem_filter.mp hQ
      obtain ⟨u, huA, hQeq⟩ := hQ_of_edge hxy hyz hzx hQc4 hTQ
      exact ⟨u, Finset.mem_filter.mpr ⟨huA, hQeq ▸ hPQ⟩, hQeq.symm⟩
  have hT_rot1 : ({a, b, c} : Finset V) = {b, c, a} := tri_rot1 a b c
  have hT_rot2 : ({a, b, c} : Finset V) = {c, a, b} := tri_rot2 a b c
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_ca_ab.symm, hd_bc_ca⟩),
    Finset.card_union_of_disjoint hd_ab_bc]
  dsimp only [S_ab, S_bc, S_ca]
  rw [hbij_arm hab hbc hca]
  have hbc_eq : ((c4Finset G).filter fun Q => ({a, b, c} : Finset V) ∩ Q = {b, c} ∧ P Q) =
      (c4Finset G).filter fun Q => ({b, c, a} : Finset V) ∩ Q = {b, c} ∧ P Q := by
    simp only [hT_rot1]
  have hca_eq : ((c4Finset G).filter fun Q => ({a, b, c} : Finset V) ∩ Q = {c, a} ∧ P Q) =
      (c4Finset G).filter fun Q => ({c, a, b} : Finset V) ∩ Q = {c, a} ∧ P Q := by
    simp only [hT_rot2]
  rw [hbc_eq, hca_eq, hbij_arm hbc hca hab, hbij_arm hca hab hbc]

private lemma triIsoG8915Count_eq_triC4Class2_of_no_l23 (hG : IsConway99 G)
    (hNoL23 : ∀ M : Finset V, ¬ IsInducedL23 G M) {T : Finset V} (hT : T ∈ trianglesFinset G) :
    triIsoG8915Count hG T = triC4ClassCount G 2 T := by
  classical
  have hL0 : (l23Finset G).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro M hM; exact hNoL23 M (Finset.mem_filter.mp hM).2
  obtain ⟨_, _, _, _, _, hc2_9L, _⟩ := conway99_c4_partition_and_prism_counts hG
  obtain ⟨_, _, hsum_g, hsum_cm, _⟩ := conway99_triangle_edge_c4_double_count hG
  have hsum_eq : ∑ T' ∈ trianglesFinset G, triIsoG8915Count hG T' =
      ∑ T' ∈ trianglesFinset G, triC4ClassCount G 2 T' := by
    rw [hsum_g, hsum_cm 2, hc2_9L, hL0]; ring
  have hle : ∀ T' ∈ trianglesFinset G, triIsoG8915Count hG T' ≤ triC4ClassCount G 2 T' := fun T' _ =>
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  by_contra hne
  have hlt : triIsoG8915Count hG T < triC4ClassCount G 2 T := Nat.lt_of_le_of_ne (hle T hT) hne
  have hsum_lt : ∑ T' ∈ trianglesFinset G, triIsoG8915Count hG T' <
      ∑ T' ∈ trianglesFinset G, triC4ClassCount G 2 T' :=
    Finset.sum_lt_sum hle ⟨T, hT, hlt⟩
  omega

/-- Key `Z`-coupling lemma: if `T₁ = {a, b, c}` has a prism vertex `u ∈ shellFixed G a b c` whose
cross-edge triangle `T' = {a, u, shellTriMate G a u}` lies in `Z` (`c₀(T') = 0`), then
`shellTriMate G a u ∈ shellFixed G a b c`! -/
private lemma z_cross_edge_forces_mate_fixed (hG : IsConway99 G)
    (hNoL23 : ∀ M : Finset V, ¬ IsInducedL23 G M)
    {a b c u : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hu : u ∈ shellFixed G a b c)
    (hZ : ({a, u, shellTriMate G a u} : Finset V) ∈ zeroShellTriFinset hG) :
    shellTriMate G a u ∈ shellFixed G a b c := by
  classical
  have huA : u ∈ triShellArm G a b c := (Finset.mem_filter.mp hu).1
  have hpi_u : shellHolonomy G a b c u = u := (Finset.mem_filter.mp hu).2
  set y := shellTriMate G a u
  have ⟨hyA, hyu_ne, hy_inv, _⟩ := shellTriMate_arm hG hab hbc hca huA
  have hc0_zero : triC4ClassCount G 0 {a, u, y} = 0 := (Finset.mem_filter.mp hZ).2.2
  have hnot_c0 : ∀ Q ∈ c4Finset G, (({a, u, y} : Finset V) ∩ Q).card = 2 → c4PrismCount G Q ≠ 0 := by
    intro Q hQ h2 h0
    have hm : Q ∈ (c4Class G 0).filter fun Q' => (({a, u, y} : Finset V) ∩ Q').card = 2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hQ, h0⟩, h2⟩
    have hpos : 0 < triC4ClassCount G 0 {a, u, y} := Finset.card_pos.mpr ⟨Q, hm⟩
    omega
  by_contra hy_not_fix
  have hpi_y : shellHolonomy G a b c y ≠ y := fun h => hy_not_fix (Finset.mem_filter.mpr ⟨hyA, h⟩)
  -- Arm `(a, b, c)`: `Q_b = shellQAB G a b y` shares `{a, y}` with `{a, u, y}`, so `c4PrismCount ≠ 0`
  have hQb := shellQAB_spec hG hab hbc hca hyA
  have hQb_inter : ({a, u, y} : Finset V) ∩ shellQAB G a b y = {a, y} := by
    have ⟨_, _, _, hy_neb, _⟩ := triShellArm_not_adj_other hG hab hbc hca hyA
    have ⟨_, _, hu_nea, hu_neb, _⟩ := triShellArm_not_adj_other hG hab hbc hca huA
    have hv'B := (shellCross_spec hG hab hbc hca hyA).1
    have ⟨_, _, _, _, hv'_nea⟩ := triShellArm_not_adj_other hG hbc hca hab hv'B
    have hdAB := triShellArm_disjoint hG hab hbc hca
    ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, shellQAB]
    constructor
    · rintro ⟨rfl | rfl | rfl, hq⟩
      · exact Or.inl rfl
      · rcases hq with h | h | h | h
        · exact absurd h hu_nea
        · exact absurd h hu_neb
        · exact absurd h hyu_ne.symm
        · exact absurd hv'B (Finset.disjoint_left.mp hdAB (h ▸ huA))
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr (Or.inl rfl))⟩
  have hay : G.Adj a y := (SimpleGraph.mem_neighborFinset G _ _).mp
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyA))
  have hQb_ne0 : c4PrismCount G (shellQAB G a b y) ≠ 0 :=
    hnot_c0 _ hQb.1 (by rw [hQb_inter, Finset.card_pair hay.ne])
  have hmatch_b : shellCross G a b u = shellTriMate G b (shellCross G a b y) := by
    have hcnt := hQb.2.2.2.2
    rw [ite_eq_right hpi_y, hy_inv] at hcnt
    by_contra hne
    rw [ite_eq_right hne] at hcnt
    exact hQb_ne0 hcnt
  have hmatch_b' : shellCross G a b y = shellTriMate G b (shellCross G a b u) := by
    have hv'B := (shellCross_spec hG hab hbc hca hyA).1
    have hinv := (shellTriMate_arm hG hbc hca hab hv'B).2.2.1
    rw [hmatch_b, hinv]
  -- Arm `(a, c, b)`: `Q_c = shellQAB G a c y` shares `{a, y}` with `{a, u, y}`, so `c4PrismCount ≠ 0`
  have hyA' : y ∈ triShellArm G a c b := triShellArm_swap (G := G) ▸ hyA
  have hQc := shellQAB_spec hG hca.symm hbc.symm hab.symm hyA'
  have hpi_y' : shellHolonomy G a c b y ≠ y :=
    fun h => hpi_y ((shellHolonomy_swap_inv hG hab hbc hca hyA).2.mp h)
  have hQc_inter : ({a, u, y} : Finset V) ∩ shellQAB G a c y = {a, y} := by
    have ⟨_, _, hu_nea, _, hu_nec⟩ := triShellArm_not_adj_other hG hab hbc hca huA
    have hw'C' := (shellCross_spec hG hca.symm hbc.symm hab.symm hyA').1
    have hw'C : shellCross G a c y ∈ triShellArm G c a b := triShellArm_swap (G := G) ▸ hw'C'
    have hdCA := triShellArm_disjoint hG hca hab hbc
    ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, shellQAB]
    constructor
    · rintro ⟨rfl | rfl | rfl, hq⟩
      · exact Or.inl rfl
      · rcases hq with h | h | h | h
        · exact absurd h hu_nea
        · exact absurd h hu_nec
        · exact absurd h hyu_ne.symm
        · exact absurd (h ▸ huA) (Finset.disjoint_left.mp hdCA hw'C)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr (Or.inl rfl))⟩
  have hQc_ne0 : c4PrismCount G (shellQAB G a c y) ≠ 0 :=
    hnot_c0 _ hQc.1 (by rw [hQc_inter, Finset.card_pair hay.ne])
  have hmatch_c : shellCross G a c u = shellTriMate G c (shellCross G a c y) := by
    have hcnt := hQc.2.2.2.2
    rw [ite_eq_right hpi_y', hy_inv] at hcnt
    by_contra hne
    rw [ite_eq_right hne] at hcnt
    exact hQc_ne0 hcnt
  -- Note `shellCross G a c u = shellCross G b c (shellCross G a b u)` since `shellHolonomy G a b c u = u`!
  have hw_eq : shellCross G a c u = shellCross G b c (shellCross G a b u) := by
    have hvB := (shellCross_spec hG hab hbc hca huA).1
    have hwC := (shellCross_spec hG hbc hca hab hvB).1
    have hinv := (shellCross_spec hG hca hab hbc hwC).2.2.1
    have hpi' : shellCross G c a (shellCross G b c (shellCross G a b u)) = u := hpi_u
    calc shellCross G a c u
        = shellCross G a c (shellCross G c a (shellCross G b c (shellCross G a b u))) :=
          congrArg (shellCross G a c) hpi'.symm
      _ = shellCross G b c (shellCross G a b u) := hinv
  have hmatch_c' : shellTriMate G c (shellCross G b c (shellCross G a b u)) = shellCross G a c y := by
    have hw'C' := (shellCross_spec hG hca.symm hbc.symm hab.symm hyA').1
    have hw'C : shellCross G a c y ∈ triShellArm G c a b := triShellArm_swap (G := G) ▸ hw'C'
    have hinv := (shellTriMate_arm hG hca hab hbc hw'C).2.2.1
    rw [← hw_eq, hmatch_c, hinv]
  exact (shellFixed_mate_laws_of_no_l23 hG hNoL23 hab hbc hca hu hmatch_b').2 hmatch_c'

/-- **Theorem 3 (`conway99_tshell_z_cross_edge_coupling`):**
Under `#L₂(3) = 0`, double-counting cross-edge incidences between `T' ∈ zeroShellTriFinset hG`
and `C^{(1)}` prism faces yields:
`∑ T ∈ zeroShellTriFinset hG, 2 * (36 - 3 * triPrismCount G T) ≤ ∑ T ∈ trianglesFinset G, 2 * triFixedInternalCap G T`. -/
theorem conway99_tshell_z_cross_edge_coupling (hG : IsConway99 G)
    (hNoL23 : ∀ M : Finset V, ¬ IsInducedL23 G M) :
    ∑ T ∈ zeroShellTriFinset hG, 2 * (36 - 3 * triPrismCount G T) ≤
      ∑ T ∈ trianglesFinset G, 2 * triFixedInternalCap G T := by
  classical
  -- Unpack any triangle `T ∈ trianglesFinset G` as `{a, b, c}`
  have htri_unpack : ∀ {T : Finset V}, T ∈ trianglesFinset G →
      ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ T = {a, b, c} := by
    intro T hT
    obtain ⟨hT3, hTcl⟩ := (Finset.mem_filter.mp hT).2
    obtain ⟨a, haT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    obtain ⟨b, c, hbc_ne, her⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_erase_of_mem haT, hT3] : (T.erase a).card = 2)
    have hb_e : b ∈ T.erase a := by rw [her]; simp
    have hc_e : c ∈ T.erase a := by rw [her]; simp
    have hT_eq : T = {a, b, c} := by have := Finset.insert_erase haT; rw [her] at this; exact this.symm
    exact ⟨a, b, c,
      hTcl a haT b (Finset.mem_of_mem_erase hb_e) (Finset.mem_erase.mp hb_e).1.symm,
      hTcl b (Finset.mem_of_mem_erase hb_e) c (Finset.mem_of_mem_erase hc_e) hbc_ne,
      hTcl c (Finset.mem_of_mem_erase hc_e) a haT (Finset.mem_erase.mp hc_e).1,
      hT_eq⟩
  -- Every prism `K` contains exact `2` triangles and `3` `C₄`s (each touching both triangles)
  have hprism_tris : ∀ {K : Finset V}, K ∈ prismFinset G →
      ((trianglesFinset G).filter fun T => T ⊆ K).card = 2 := by
    intro K hK
    obtain ⟨eK⟩ := (Finset.mem_filter.mp hK).2
    have hbij : ((trianglesFinset G).filter fun T => T ⊆ K).card =
        ((Finset.univ : Finset (Finset (Fin 6))).filter fun S =>
          S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → prismGraph.Adj u v).card := by
      refine (Finset.card_bij (fun S _ => S.image fun i => (eK i).1) ?_ ?_ ?_).symm
      · intro S hS
        obtain ⟨hS3, hScl⟩ := (Finset.mem_filter.mp hS).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · rw [Finset.card_image_of_injective S (fun _ _ h => eK.injective (Subtype.ext h))]; exact hS3
        · intro x hx y hy hxy
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
          exact eK.map_rel_iff.mpr (hScl i hi j hj fun h => hxy (congrArg (fun t => (eK t).1) h))
        · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (eK i).2
      · intro S₁ _ S₂ _ hEq
        ext i; constructor <;> intro hi
        · have hm : (eK i).1 ∈ S₂.image (fun j => (eK j).1) := hEq ▸ Finset.mem_image_of_mem _ hi
          obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hm
          exact (eK.injective (Subtype.ext hji)) ▸ hj
        · have hm : (eK i).1 ∈ S₁.image (fun j => (eK j).1) := hEq.symm ▸ Finset.mem_image_of_mem _ hi
          obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hm
          exact (eK.injective (Subtype.ext hji)) ▸ hj
      · intro T hT
        obtain ⟨hTtri, hTK⟩ := Finset.mem_filter.mp hT
        obtain ⟨hT3, hTcl⟩ := (Finset.mem_filter.mp hTtri).2
        let S : Finset (Fin 6) := Finset.univ.filter fun i => (eK i).1 ∈ T
        have hS_img : S.image (fun i => (eK i).1) = T := by
          ext z; simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi, hz⟩ => hz ▸ hi, fun hz => ⟨eK.symm ⟨z, hTK hz⟩, by simp [hz], by simp⟩⟩
        refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hS_img⟩
        · have := Finset.card_image_of_injective S (fun _ _ h => eK.injective (Subtype.ext h))
          rw [hS_img, hT3] at this; exact this.symm
        · intro i hi j hj hij
          exact eK.map_rel_iff.mp (hTcl _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
            fun h => hij (eK.injective (Subtype.ext h)))
    rw [hbij, prismGraph_tri_list]; decide
  -- For `T' ∈ zeroShellTriFinset hG`, exact `36 - 3 * triPrismCount G T'` `C₄`s touching `T'` are
  -- in `c4Class G 1` and NOT contained in any prism containing `T'`.
  let NonPrismC4 : Finset V → Finset (Finset V) := fun T' =>
    (c4Class G 1).filter fun Q => (T' ∩ Q).card = 2 ∧ ∀ K ∈ prismFinset G, Q ⊆ K → ¬ T' ⊆ K
  have hNonPrism_card : ∀ T' ∈ zeroShellTriFinset hG,
      (NonPrismC4 T').card = 36 - 3 * triPrismCount G T' := by
    intro T' hT'
    have hT'tri : T' ∈ trianglesFinset G := (Finset.mem_filter.mp hT').1
    obtain ⟨a, b, c, hab, hbc, hca, hT'eq⟩ := htri_unpack hT'tri
    have hc0_0 : triC4ClassCount G 0 T' = 0 := (Finset.mem_filter.mp hT').2.2
    have hg_0 : triIsoG8915Count hG T' = 0 := (Finset.mem_filter.mp hT').2.1
    have hc2_0 : triC4ClassCount G 2 T' = 0 :=
      (triIsoG8915Count_eq_triC4Class2_of_no_l23 hG hNoL23 hT'tri).symm.trans hg_0
    -- All `36` `C₄`s touching `T'` lie in `c4Class G 1`!
    let All36 : Finset (Finset V) := (c4Finset G).filter fun Q => (T' ∩ Q).card = 2
    have hAll36_card : All36.card = 36 := by
      have hp := triC4_touching_partition hG hab hbc hca (fun _ => True)
      have heq : All36 = (c4Finset G).filter fun Q => (({a, b, c} : Finset V) ∩ Q).card = 2 ∧ True := by
        ext Q; simp [All36, hT'eq]
      rw [heq, hp]
      simp only [Finset.filter_true, triShellArm_card hG hab hbc hca,
        triShellArm_card hG hbc hca hab, triShellArm_card hG hca hab hbc]
    have hAll36_c1 : ∀ Q ∈ All36, Q ∈ c4Class G 1 := by
      intro Q hQ
      obtain ⟨hQc4, h2⟩ := Finset.mem_filter.mp hQ
      have hle2 : c4PrismCount G Q ≤ 2 := by
        obtain ⟨_, hc4_2079, hsum, _, _, _, _⟩ := conway99_c4_partition_and_prism_counts hG
        have hsub0 : c4Class G 0 ⊆ c4Finset G := Finset.filter_subset _ _
        have hsub1 : c4Class G 1 ⊆ c4Finset G := Finset.filter_subset _ _
        have hsub2 : c4Class G 2 ⊆ c4Finset G := Finset.filter_subset _ _
        have hd01 : Disjoint (c4Class G 0) (c4Class G 1) := by
          rw [Finset.disjoint_left]; intro X h0 h1
          exact absurd ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2) (by decide)
        have hd02 : Disjoint (c4Class G 0) (c4Class G 2) := by
          rw [Finset.disjoint_left]; intro X h0 h2
          exact absurd ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h2).2) (by decide)
        have hd12 : Disjoint (c4Class G 1) (c4Class G 2) := by
          rw [Finset.disjoint_left]; intro X h1 h2
          exact absurd ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) (by decide)
        have hun : c4Class G 0 ∪ c4Class G 1 ∪ c4Class G 2 = c4Finset G := by
          refine Finset.eq_of_subset_of_card_le
            (Finset.union_subset (Finset.union_subset hsub0 hsub1) hsub2) ?_
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
            Finset.card_union_of_disjoint hd01, hc4_2079, hsum]
        have hm : Q ∈ c4Class G 0 ∪ c4Class G 1 ∪ c4Class G 2 := hun.symm ▸ hQc4
        simp only [Finset.mem_union] at hm
        rcases hm with (h0 | h1) | h2'
        · exact (Finset.mem_filter.mp h0).2 ▸ Nat.zero_le 2
        · exact (Finset.mem_filter.mp h1).2 ▸ Nat.le_succ 1
        · exact le_of_eq (Finset.mem_filter.mp h2').2
      have hne0 : c4PrismCount G Q ≠ 0 := fun h0 => by
        have hm : Q ∈ (c4Class G 0).filter fun Q' => (T' ∩ Q').card = 2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hQc4, h0⟩, h2⟩
        exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨Q, hm⟩) hc0_0
      have hne2 : c4PrismCount G Q ≠ 2 := fun h2' => by
        have hm : Q ∈ (c4Class G 2).filter fun Q' => (T' ∩ Q').card = 2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hQc4, h2'⟩, h2⟩
        exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨Q, hm⟩) hc2_0
      exact Finset.mem_filter.mpr ⟨hQc4, le_antisymm (Nat.lt_of_le_of_ne hle2 hne2 |> Nat.le_of_lt_succ)
        (Nat.pos_of_ne_zero hne0)⟩
    -- Count the subset `InPrism := All36.filter (fun Q => ∃ K ∈ prismFinset G, Q ⊆ K ∧ T' ⊆ K)`
    let InPrism := All36.filter fun Q => ∃ K ∈ prismFinset G, Q ⊆ K ∧ T' ⊆ K
    have hInPrism_card : InPrism.card = 3 * triPrismCount G T' := by
      -- Double count `(K, Q)` with `K ∈ prisms(T')` and `Q ∈ InPrism`, `Q ⊆ K`!
      let PrT := (prismFinset G).filter fun K => T' ⊆ K
      have hdc := double_count_zc PrT InPrism (fun K Q => Q ⊆ K)
      have hL : ∑ K ∈ PrT, (InPrism.filter fun Q => Q ⊆ K).card = 3 * PrT.card := by
        have hpt : ∀ K ∈ PrT, (InPrism.filter fun Q => Q ⊆ K).card = 3 := by
          intro K hK
          obtain ⟨hKp, hTK⟩ := Finset.mem_filter.mp hK
          obtain ⟨eK⟩ := (Finset.mem_filter.mp hKp).2
          have hbij : (InPrism.filter fun Q => Q ⊆ K).card =
              ((Finset.univ : Finset (Finset (Fin 6))).filter fun S =>
                S.card = 4 ∧ ∀ u ∈ S, (prismGraph.neighborFinset u ∩ S).card = 2).card := by
            refine (Finset.card_bij (fun S _ => S.image fun i => (eK i).1) ?_ ?_ ?_).symm
            · intro S hS
              obtain ⟨hS4, hSreg⟩ := (Finset.mem_filter.mp hS).2
              have hSmem : S ∈ ({{0, 1, 3, 4}, {1, 2, 4, 5}, {0, 2, 3, 5}} : Finset (Finset (Fin 6))) :=
                prismGraph_c4_list ▸ hS
              have hQsubK : S.image (fun i => (eK i).1) ⊆ K := fun x hx => by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (eK i).2
              have hQc4 : S.image (fun i => (eK i).1) ∈ c4Finset G := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
                · rw [Finset.card_image_of_injective S (fun _ _ h => eK.injective (Subtype.ext h))]; exact hS4
                · intro x hx
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
                  have hnb : (G.neighborFinset (eK i).1 ∩ S.image fun j => (eK j).1).card =
                      (prismGraph.neighborFinset i ∩ S).card := by
                    refine (Finset.card_bij (fun j _ => (eK j).1) ?_
                      (fun _ _ _ _ h => eK.injective (Subtype.ext h)) ?_).symm
                    · intro j hj
                      obtain ⟨hij, hjS⟩ := Finset.mem_inter.mp hj
                      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
                        (eK.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset prismGraph _ _).mp hij)),
                        Finset.mem_image_of_mem _ hjS⟩
                    · intro z hz
                      obtain ⟨hiz, hzS⟩ := Finset.mem_inter.mp hz
                      obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hzS
                      exact ⟨j, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset prismGraph _ _).mpr
                        (eK.map_rel_iff.mp ((SimpleGraph.mem_neighborFinset G _ _).mp hiz)), hjS⟩, rfl⟩
                  rw [hnb, hSreg i hi]
              -- Show `(T' ∩ Q).card = 2` via `prismGraph_c4_touch_tri`
              let TS : Finset (Fin 6) := Finset.univ.filter fun i => (eK i).1 ∈ T'
              have hTS_img : TS.image (fun i => (eK i).1) = T' := by
                ext z; simp only [Finset.mem_image, TS, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun ⟨i, hi, hz⟩ => hz ▸ hi, fun hz => ⟨eK.symm ⟨z, hTK hz⟩, by simp [hz], by simp⟩⟩
              have hTS_mem : TS ∈ ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))) := by
                rw [← prismGraph_tri_list]
                obtain ⟨hT3, hTcl⟩ := (Finset.mem_filter.mp hT'tri).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
                · have := Finset.card_image_of_injective TS (fun _ _ h => eK.injective (Subtype.ext h))
                  rw [hTS_img, hT3] at this; exact this.symm
                · intro i hi j hj hij
                  exact eK.map_rel_iff.mp (hTcl _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
                    fun h => hij (eK.injective (Subtype.ext h)))
              have hTQ2 : (T' ∩ S.image (fun i => (eK i).1)).card = 2 := by
                have hinj : Function.Injective (fun i : Fin 6 => (eK i).1) :=
                  fun _ _ h => eK.injective (Subtype.ext h)
                rw [← hTS_img, ← Finset.image_inter _ _ hinj,
                  Finset.card_image_of_injective _ hinj]
                exact prismGraph_c4_touch_tri TS hTS_mem S hSmem
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨hQc4, hTQ2⟩, ⟨K, hKp, hQsubK, hTK⟩⟩, hQsubK⟩
            · intro S₁ _ S₂ _ hEq
              ext i; constructor <;> intro hi
              · obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp (hEq ▸ Finset.mem_image_of_mem _ hi)
                exact (eK.injective (Subtype.ext hji)) ▸ hj
              · obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp (hEq.symm ▸ Finset.mem_image_of_mem _ hi)
                exact (eK.injective (Subtype.ext hji)) ▸ hj
            · intro Q hQ
              obtain ⟨hQin, hQK⟩ := Finset.mem_filter.mp hQ
              have hQc4 : Q ∈ c4Finset G := (Finset.mem_filter.mp (Finset.mem_filter.mp hQin).1).1
              obtain ⟨hQ4, hQreg⟩ := (Finset.mem_filter.mp hQc4).2
              let S : Finset (Fin 6) := Finset.univ.filter fun i => (eK i).1 ∈ Q
              have hS_img : S.image (fun i => (eK i).1) = Q := by
                ext z; simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun ⟨i, hi, hz⟩ => hz ▸ hi, fun hz => ⟨eK.symm ⟨z, hQK hz⟩, by simp [hz], by simp⟩⟩
              refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hS_img⟩
              · have := Finset.card_image_of_injective S (fun _ _ h => eK.injective (Subtype.ext h))
                rw [hS_img, hQ4] at this; exact this.symm
              · intro i hi
                have hnb : (prismGraph.neighborFinset i ∩ S).card = (G.neighborFinset (eK i).1 ∩ Q).card := by
                  refine Finset.card_bij (fun j _ => (eK j).1) ?_
                    (fun _ _ _ _ h => eK.injective (Subtype.ext h)) ?_
                  · intro j hj
                    obtain ⟨hij, hjS⟩ := Finset.mem_inter.mp hj
                    exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
                      (eK.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset prismGraph _ _).mp hij)),
                      (Finset.mem_filter.mp hjS).2⟩
                  · intro z hz
                    obtain ⟨hiz, hzQ⟩ := Finset.mem_inter.mp hz
                    refine ⟨eK.symm ⟨z, hQK hzQ⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp⟩
                    · exact (SimpleGraph.mem_neighborFinset prismGraph _ _).mpr
                        (eK.map_rel_iff.mp (by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hiz))
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hzQ⟩
                rw [hnb, hQreg (eK i).1 (Finset.mem_filter.mp hi).2]
          rw [hbij, prismGraph_c4_list]; decide
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
      have hR : ∑ Q ∈ InPrism, (PrT.filter fun K => Q ⊆ K).card = InPrism.card := by
        have hpt : ∀ Q ∈ InPrism, (PrT.filter fun K => Q ⊆ K).card = 1 := by
          intro Q hQ
          obtain ⟨hQ36, K0, hK0p, hQK0, hTK0⟩ := Finset.mem_filter.mp hQ
          have hQc1 : c4PrismCount G Q = 1 := (Finset.mem_filter.mp (hAll36_c1 Q hQ36)).2
          have hle1 : (PrT.filter fun K => Q ⊆ K).card ≤ 1 := by
            have hsub : PrT.filter (fun K => Q ⊆ K) ⊆ (prismFinset G).filter (fun K => Q ⊆ K) :=
              Finset.filter_subset_filter _ (Finset.filter_subset _ _)
            exact (Finset.card_le_card hsub).trans (le_of_eq hQc1)
          have hge1 : 1 ≤ (PrT.filter fun K => Q ⊆ K).card :=
            Finset.card_pos.mpr ⟨K0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hK0p, hTK0⟩, hQK0⟩⟩
          exact le_antisymm hle1 hge1
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one]
      rw [← hR, ← hdc, hL]; rfl
    have hNonEq : NonPrismC4 T' = All36 \ InPrism := by
      ext Q; simp only [NonPrismC4, InPrism, Finset.mem_sdiff, Finset.mem_filter, not_and,
        not_exists]
      constructor
      · rintro ⟨hQc1, h2, hno⟩
        exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hQc1).1, h2⟩,
          fun _ K hK hQK hTK => hno K hK hQK hTK⟩
      · rintro ⟨hQ36, hno⟩
        exact ⟨hAll36_c1 Q hQ36, (Finset.mem_filter.mp hQ36).2,
          fun K hK hQK hTK => hno hQ36 K hK hQK hTK⟩
    rw [hNonEq]
    have hsub : InPrism ⊆ All36 := Finset.filter_subset _ _
    have hadd := Finset.card_sdiff_add_card_eq_card hsub
    exact Nat.eq_sub_of_add_eq (by rw [← hInPrism_card, hadd, hAll36_card])
  -- Global double count on `S_Z × trianglesFinset G`
  let S_Z : Finset (Finset V × Finset V) :=
    (zeroShellTriFinset hG).biUnion fun T' => (NonPrismC4 T').image fun Q => (T', Q)
  have hSZ_card : S_Z.card = ∑ T' ∈ zeroShellTriFinset hG, (36 - 3 * triPrismCount G T') := by
    have hdisj : Set.PairwiseDisjoint (zeroShellTriFinset hG : Set (Finset V))
        (fun T' => (NonPrismC4 T').image fun Q => (T', Q)) := by
      intro T₁ _ T₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨Q₁, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨Q₂, _, hEq⟩ := Finset.mem_image.mp hp2
      exact hne (Prod.mk.inj hEq).1.symm
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun T' hT' => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hNonPrism_card T' hT']
  let R : (Finset V × Finset V) → Finset V → Prop :=
    fun p T₁ => ∃ K ∈ prismFinset G, p.2 ⊆ K ∧ T₁ ⊆ K
  have hdc := double_count_zc S_Z (trianglesFinset G) R
  -- LHS = `∑ p ∈ S_Z, 2 = 2 * S_Z.card`
  have hLHS : ∑ p ∈ S_Z, ((trianglesFinset G).filter fun T₁ => R p T₁).card =
      ∑ T' ∈ zeroShellTriFinset hG, 2 * (36 - 3 * triPrismCount G T') := by
    have hpt : ∀ p ∈ S_Z, ((trianglesFinset G).filter fun T₁ => R p T₁).card = 2 := by
      intro p hp
      obtain ⟨T', _, hp_img⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨Q, hQ_np, rfl⟩ := Finset.mem_image.mp hp_img
      have hQc1 : c4PrismCount G Q = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ_np).1).2
      obtain ⟨K0, hK0_eq⟩ := Finset.card_eq_one.mp hQc1
      have hK0_mem : K0 ∈ (prismFinset G).filter fun K => Q ⊆ K := by rw [hK0_eq]; simp
      obtain ⟨hK0p, hQK0⟩ := Finset.mem_filter.mp hK0_mem
      have hflt : (trianglesFinset G).filter (fun T₁ => R (T', Q) T₁) =
          (trianglesFinset G).filter fun T₁ => T₁ ⊆ K0 := by
        ext T₁; simp only [Finset.mem_filter, R]
        constructor
        · rintro ⟨hT₁, K, hKp, hQK, hT₁K⟩
          have hKm : K ∈ (prismFinset G).filter fun K' => Q ⊆ K' := Finset.mem_filter.mpr ⟨hKp, hQK⟩
          rw [hK0_eq, Finset.mem_singleton] at hKm
          exact ⟨hT₁, hKm ▸ hT₁K⟩
        · rintro ⟨hT₁, hT₁K0⟩
          exact ⟨hT₁, K0, hK0p, hQK0, hT₁K0⟩
      rw [hflt, hprism_tris hK0p]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm, hSZ_card, Finset.mul_sum]
  -- RHS: for each `T₁ ∈ trianglesFinset G`, fiber card `≤ 2 * triFixedInternalCap G T₁`!
  have hRHS : ∑ T₁ ∈ trianglesFinset G, (S_Z.filter fun p => R p T₁).card ≤
      ∑ T₁ ∈ trianglesFinset G, 2 * triFixedInternalCap G T₁ := by
    refine Finset.sum_le_sum fun T₁ hT₁ => ?_
    obtain ⟨a, b, c, hab, hbc, hca, hT₁eq⟩ := htri_unpack hT₁
    -- Each `(T', Q)` in the fiber produces a cross-edge `(x, u)` with `x ∈ T₁` and `u ∈ triFixedArmVerts G T₁ x`
    -- such that `shellTriMate G x u ∈ triFixedArmVerts G T₁ x`, `T' = {x, u, shellTriMate G x u}`,
    -- and `Q` is one of the `2` `C₄` faces of the unique prism `K(T₁, x, u)` containing `{x, u}`!
    let GoodPairs : Finset (V × V) :=
      T₁.biUnion fun x =>
        ((triFixedArmVerts G T₁ x).filter fun u => shellTriMate G x u ∈ triFixedArmVerts G T₁ x).image
          fun u => (x, u)
    have hGP_card : GoodPairs.card = triFixedInternalCap G T₁ := by
      have hdisj : Set.PairwiseDisjoint (T₁ : Set V)
          (fun x => ((triFixedArmVerts G T₁ x).filter fun u => shellTriMate G x u ∈ triFixedArmVerts G T₁ x).image
            fun u => (x, u)) := by
        intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro q hq1 hq2
        obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hq1
        obtain ⟨u₂, _, hEq⟩ := Finset.mem_image.mp hq2
        exact hne (Prod.mk.inj hEq).1.symm
      rw [Finset.card_biUnion hdisj]
      unfold triFixedInternalCap
      refine Finset.sum_congr rfl fun x _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    -- Map each `(x, u) ∈ GoodPairs` to the at-most-`2` pairs `(T', Q)` in the fiber with `T' ∩ Q = {x, u}`
    let Fiber := S_Z.filter fun p => R p T₁
    let EdgeC4s : (V × V) → Finset (Finset V × Finset V) := fun xu =>
      Fiber.filter fun p => p.1 ∩ p.2 = {xu.1, xu.2}
    have hFiber_sub : Fiber ⊆ GoodPairs.biUnion EdgeC4s := by
      intro p hp
      obtain ⟨hpSZ, K, hKp, hQK, hT₁K⟩ := Finset.mem_filter.mp hp
      obtain ⟨T', hT'Z, hp_img⟩ := Finset.mem_biUnion.mp hpSZ
      obtain ⟨Q, hQ_np, hp_eq⟩ := Finset.mem_image.mp hp_img
      subst hp_eq
      obtain ⟨hQc1, hT'Q2, hnoT'⟩ := Finset.mem_filter.mp hQ_np
      have hT'_notK : ¬ T' ⊆ K := hnoT' K hKp hQK
      have hT'tri : T' ∈ trianglesFinset G := (Finset.mem_filter.mp hT'Z).1
      -- Inside `K ≅ prismGraph`, the `2`-element subset `T' ∩ Q` is an edge of `Q`
      obtain ⟨x, u, hxu_ne, hT'Q_eq⟩ := Finset.card_eq_two.mp hT'Q2
      have hxT' : x ∈ T' := (Finset.mem_inter.mp (show x ∈ T' ∩ Q by rw [hT'Q_eq]; simp)).1
      have huT' : u ∈ T' := (Finset.mem_inter.mp (show u ∈ T' ∩ Q by rw [hT'Q_eq]; simp)).1
      have hxQ : x ∈ Q := (Finset.mem_inter.mp (show x ∈ T' ∩ Q by rw [hT'Q_eq]; simp)).2
      have huQ : u ∈ Q := (Finset.mem_inter.mp (show u ∈ T' ∩ Q by rw [hT'Q_eq]; simp)).2
      have hxu : G.Adj x u := (Finset.mem_filter.mp hT'tri).2.2 x hxT' u huT' hxu_ne
      obtain ⟨eK⟩ := (Finset.mem_filter.mp hKp).2
      let ix := eK.symm ⟨x, hQK hxQ⟩
      let iu := eK.symm ⟨u, hQK huQ⟩
      let TS : Finset (Fin 6) := Finset.univ.filter fun i => (eK i).1 ∈ T₁
      let QS : Finset (Fin 6) := Finset.univ.filter fun i => (eK i).1 ∈ Q
      have hTS_img : TS.image (fun i => (eK i).1) = T₁ := by
        ext z; simp only [Finset.mem_image, TS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hz⟩ => hz ▸ hi, fun hz => ⟨eK.symm ⟨z, hT₁K hz⟩, by simp [hz], by simp⟩⟩
      have hQS_img : QS.image (fun i => (eK i).1) = Q := by
        ext z; simp only [Finset.mem_image, QS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hz⟩ => hz ▸ hi, fun hz => ⟨eK.symm ⟨z, hQK hz⟩, by simp [hz], by simp⟩⟩
      have hTS_mem : TS ∈ ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))) := by
        rw [← prismGraph_tri_list]
        obtain ⟨hT3, hTcl⟩ := (Finset.mem_filter.mp hT₁).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · have := Finset.card_image_of_injective TS (fun _ _ h => eK.injective (Subtype.ext h))
          rw [hTS_img, hT3] at this; exact this.symm
        · intro i hi j hj hij
          exact eK.map_rel_iff.mp (hTcl _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
            fun h => hij (eK.injective (Subtype.ext h)))
      have hQS_mem : QS ∈ ({{0, 1, 3, 4}, {1, 2, 4, 5}, {0, 2, 3, 5}} : Finset (Finset (Fin 6))) := by
        rw [← prismGraph_c4_list]
        obtain ⟨hQ4, hQreg⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hQc1).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · have := Finset.card_image_of_injective QS (fun _ _ h => eK.injective (Subtype.ext h))
          rw [hQS_img, hQ4] at this; exact this.symm
        · intro i hi
          have hnb : (prismGraph.neighborFinset i ∩ QS).card = (G.neighborFinset (eK i).1 ∩ Q).card := by
            refine Finset.card_bij (fun j _ => (eK j).1) ?_
              (fun _ _ _ _ h => eK.injective (Subtype.ext h)) ?_
            · intro j hj
              obtain ⟨hij, hjS⟩ := Finset.mem_inter.mp hj
              exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
                (eK.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset prismGraph _ _).mp hij)),
                (Finset.mem_filter.mp hjS).2⟩
            · intro z hz
              obtain ⟨hiz, hzQ⟩ := Finset.mem_inter.mp hz
              refine ⟨eK.symm ⟨z, hQK hzQ⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp⟩
              · exact (SimpleGraph.mem_neighborFinset prismGraph _ _).mpr
                  (eK.map_rel_iff.mp (by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hiz))
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hzQ⟩
          rw [hnb, hQreg (eK i).1 (Finset.mem_filter.mp hi).2]
      have hix_Q : ix ∈ QS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ix, hxQ]⟩
      have hiu_Q : iu ∈ QS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [iu, huQ]⟩
      have hix_iu : prismGraph.Adj ix iu := eK.map_rel_iff.mp (by simpa [ix, iu] using hxu)
      -- An edge `{ix, iu}` inside either triangle `{0,1,2}` or `{3,4,5}` would force `T' ⊆ K` (`λ = 1`), contradiction!
      have hnot_in_tri : ∀ T0 ∈ ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))),
          ¬ (ix ∈ T0 ∧ iu ∈ T0) := by
        intro T0 hT0 ⟨h1, h2⟩
        have hT0_eq := prismGraph_tri_list ▸ hT0
        obtain ⟨hT03, hT0cl⟩ := (Finset.mem_filter.mp hT0_eq).2
        have hT0_sub : T0.image (fun i => (eK i).1) ⊆ K := fun z hz => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact (eK i).2
        -- Third vertex of `T0` is `shellTriMate G x u`, which is the third vertex of `T'`!
        have hT'_eq : T' = {x, u, shellTriMate G x u} := by
          obtain ⟨hT'3, hT'cl⟩ := (Finset.mem_filter.mp hT'tri).2
          have hsub : ({x, u} : Finset V) ⊆ T' := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
          have hsdiff : (T' \ {x, u}).card = 1 := by
            have h := Finset.card_sdiff_add_card_eq_card hsub
            rw [Finset.card_pair hxu_ne, hT'3] at h
            exact Nat.add_right_cancel h
          obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hsdiff
          have hm_mem : m ∈ T' \ {x, u} := hm_eq ▸ by simp
          obtain ⟨hmT', hm_not⟩ := Finset.mem_sdiff.mp hm_mem
          have hmx : m ≠ x := fun h => hm_not (by simp [h])
          have hmu : m ≠ u := fun h => hm_not (by simp [h])
          have hm_mate : m = shellTriMate G x u :=
            shellTriMate_eq_of_adj hG hxu (hT'cl x hxT' m hmT' hmx.symm) (hT'cl u huT' m hmT' hmu.symm)
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz
            by_cases h1' : z = x; · exact Or.inl h1'
            by_cases h2' : z = u; · exact Or.inr (Or.inl h2')
            have : z ∈ T' \ {x, u} := Finset.mem_sdiff.mpr ⟨hz, by simp [h1', h2']⟩
            rw [hm_eq, Finset.mem_singleton] at this; exact Or.inr (Or.inr (this.trans hm_mate))
          · rintro (rfl | rfl | rfl)
            · exact hxT'
            · exact huT'
            · exact hm_mate ▸ hmT'
        have hm_in_K : shellTriMate G x u ∈ K := by
          have hsub : ({ix, iu} : Finset (Fin 6)) ⊆ T0 := fun t ht => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
          have hsdiff : (T0 \ {ix, iu}).card = 1 := by
            have h := Finset.card_sdiff_add_card_eq_card hsub
            rw [Finset.card_pair hix_iu.ne, hT03] at h
            exact Nat.add_right_cancel h
          obtain ⟨im, him_eq⟩ := Finset.card_eq_one.mp hsdiff
          obtain ⟨himT0, him_not⟩ := Finset.mem_sdiff.mp (show im ∈ T0 \ {ix, iu} by rw [him_eq]; simp)
          have himx : ix ≠ im := fun h => him_not (by simp [h])
          have himu : iu ≠ im := fun h => him_not (by simp [h])
          have hxm : G.Adj x (eK im).1 := by simpa [ix] using eK.map_rel_iff.mpr (hT0cl ix h1 im himT0 himx)
          have hum : G.Adj u (eK im).1 := by simpa [iu] using eK.map_rel_iff.mpr (hT0cl iu h2 im himT0 himu)
          have heq : (eK im).1 = shellTriMate G x u := shellTriMate_eq_of_adj hG hxu hxm hum
          exact heq ▸ (eK im).2
        apply hT'_notK
        rw [hT'_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl; exact hQK hxQ; exact hQK huQ; exact hm_in_K
      -- Therefore ONE of `{x, u}` lies in `T₁` and the OTHER lies in `K \ T₁`!
      have hsplit := prismGraph_c4_edge_split QS hQS_mem ix hix_Q iu hiu_Q hix_iu
      have hcross : (x ∈ T₁ ∧ u ∉ T₁) ∨ (u ∈ T₁ ∧ x ∉ T₁) := by
        have hT01 : ({0, 1, 2} : Finset (Fin 6)) ∈ ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))) := by decide
        have hT34 : ({3, 4, 5} : Finset (Fin 6)) ∈ ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))) := by decide
        have hdisj03 : Disjoint ({0, 1, 2} : Finset (Fin 6)) ({3, 4, 5} : Finset (Fin 6)) := by decide
        simp only [Finset.mem_insert, Finset.mem_singleton] at hTS_mem
        rcases hsplit with h1 | h2 | ⟨hix0, hiu3⟩ | ⟨hiu0, hix3⟩
        · exact absurd h1 (hnot_in_tri _ hT01)
        · exact absurd h2 (hnot_in_tri _ hT34)
        · rcases hTS_mem with hTS | hTS
          · left
            refine ⟨by rw [← hTS_img, hTS]; exact Finset.mem_image.mpr ⟨ix, hix0, by simp [ix]⟩,
              fun hu1 => ?_⟩
            have : iu ∈ TS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [iu, hu1]⟩
            rw [hTS] at this; exact Finset.disjoint_left.mp hdisj03 this hiu3
          · right
            refine ⟨by rw [← hTS_img, hTS]; exact Finset.mem_image.mpr ⟨iu, hiu3, by simp [iu]⟩,
              fun hx1 => ?_⟩
            have : ix ∈ TS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ix, hx1]⟩
            rw [hTS] at this; exact Finset.disjoint_left.mp hdisj03 hix0 this
        · rcases hTS_mem with hTS | hTS
          · right
            refine ⟨by rw [← hTS_img, hTS]; exact Finset.mem_image.mpr ⟨iu, hiu0, by simp [iu]⟩,
              fun hx1 => ?_⟩
            have : ix ∈ TS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ix, hx1]⟩
            rw [hTS] at this; exact Finset.disjoint_left.mp hdisj03 this hix3
          · left
            refine ⟨by rw [← hTS_img, hTS]; exact Finset.mem_image.mpr ⟨ix, hix3, by simp [ix]⟩,
              fun hu1 => ?_⟩
            have : iu ∈ TS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [iu, hu1]⟩
            rw [hTS] at this; exact Finset.disjoint_left.mp hdisj03 hiu0 this
      -- Helper: given `(x₀, u₀)` with `x₀ ∈ T₁`, `u₀ ∉ T₁`, `G.Adj x₀ u₀`, `u₀ ∈ K`, `T' ∩ Q = {x₀, u₀}`:
      have hfinish : ∀ (x₀ u₀ : V), x₀ ∈ T₁ → u₀ ∉ T₁ → G.Adj x₀ u₀ → u₀ ∈ K →
          T' ∩ Q = {x₀, u₀} → (T', Q) ∈ GoodPairs.biUnion EdgeC4s := by
        intro x₀ u₀ hx₀T₁ hu₀nT₁ hx₀u₀ hu₀K hEq
        have hu₀_arm : u₀ ∈ triFixedArmVerts G T₁ x₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hx₀u₀, hu₀nT₁⟩,
            ⟨K, hKp, hT₁K, hu₀K⟩⟩
        have hT'_eq : T' = {x₀, u₀, shellTriMate G x₀ u₀} := by
          obtain ⟨hT'3, hT'cl⟩ := (Finset.mem_filter.mp hT'tri).2
          have hx₀T' : x₀ ∈ T' := (Finset.mem_inter.mp (show x₀ ∈ T' ∩ Q by rw [hEq]; simp)).1
          have hu₀T' : u₀ ∈ T' := (Finset.mem_inter.mp (show u₀ ∈ T' ∩ Q by rw [hEq]; simp)).1
          have hsub : ({x₀, u₀} : Finset V) ⊆ T' := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
          have hsdiff : (T' \ {x₀, u₀}).card = 1 := by
            have h := Finset.card_sdiff_add_card_eq_card hsub
            rw [Finset.card_pair hx₀u₀.ne, hT'3] at h
            exact Nat.add_right_cancel h
          obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hsdiff
          obtain ⟨hmT', hm_not⟩ := Finset.mem_sdiff.mp (show m ∈ T' \ {x₀, u₀} by rw [hm_eq]; simp)
          have hmx : m ≠ x₀ := fun h => hm_not (by simp [h])
          have hmu : m ≠ u₀ := fun h => hm_not (by simp [h])
          have hm_mate : m = shellTriMate G x₀ u₀ :=
            shellTriMate_eq_of_adj hG hx₀u₀ (hT'cl x₀ hx₀T' m hmT' hmx.symm) (hT'cl u₀ hu₀T' m hmT' hmu.symm)
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz
            by_cases h1' : z = x₀; · exact Or.inl h1'
            by_cases h2' : z = u₀; · exact Or.inr (Or.inl h2')
            have : z ∈ T' \ {x₀, u₀} := Finset.mem_sdiff.mpr ⟨hz, by simp [h1', h2']⟩
            rw [hm_eq, Finset.mem_singleton] at this; exact Or.inr (Or.inr (this.trans hm_mate))
          · rintro (rfl | rfl | rfl)
            · exact hx₀T'
            · exact hu₀T'
            · exact hm_mate ▸ hmT'
        -- Apply `z_cross_edge_forces_mate_fixed` to `T₁ = {x₀, y₀, z₀}`!
        have hmate_arm : shellTriMate G x₀ u₀ ∈ triFixedArmVerts G T₁ x₀ := by
          rw [hT₁eq] at hx₀T₁ hu₀_arm ⊢
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀T₁
          rcases hx₀T₁ with rfl | rfl | rfl
          · rw [triFixedArmVerts_eq_shellFixed hG hab hbc hca] at hu₀_arm ⊢
            exact z_cross_edge_forces_mate_fixed hG hNoL23 hab hbc hca hu₀_arm (hT'_eq ▸ hT'Z)
          · have hrot : ({a, x₀, c} : Finset V) = {x₀, c, a} := tri_rot1 a x₀ c
            rw [hrot, triFixedArmVerts_eq_shellFixed hG hbc hca hab] at hu₀_arm ⊢
            exact z_cross_edge_forces_mate_fixed hG hNoL23 hbc hca hab hu₀_arm (hT'_eq ▸ hT'Z)
          · have hrot : ({a, b, x₀} : Finset V) = {x₀, a, b} := tri_rot2 a b x₀
            rw [hrot, triFixedArmVerts_eq_shellFixed hG hca hab hbc] at hu₀_arm ⊢
            exact z_cross_edge_forces_mate_fixed hG hNoL23 hca hab hbc hu₀_arm (hT'_eq ▸ hT'Z)
        refine Finset.mem_biUnion.mpr ⟨(x₀, u₀), ?_, Finset.mem_filter.mpr ⟨hp, hEq⟩⟩
        exact Finset.mem_biUnion.mpr ⟨x₀, hx₀T₁, Finset.mem_image.mpr
          ⟨u₀, Finset.mem_filter.mpr ⟨hu₀_arm, hmate_arm⟩, rfl⟩⟩
      rcases hcross with ⟨hx1, hun1⟩ | ⟨hu1, hxn1⟩
      · exact hfinish x u hx1 hun1 hxu (hQK huQ) hT'Q_eq
      · exact hfinish u x hu1 hxn1 hxu.symm (hQK hxQ) (hT'Q_eq.trans (Finset.pair_comm x u))
    -- Each `(x, u) ∈ GoodPairs` has `(EdgeC4s (x, u)).card ≤ 2`!
    have hEdge_le2 : ∀ xu ∈ GoodPairs, (EdgeC4s xu).card ≤ 2 := by
      intro xu hxu
      obtain ⟨x, hxT₁, hxu_img⟩ := Finset.mem_biUnion.mp hxu
      obtain ⟨u, hu_filt, rfl⟩ := Finset.mem_image.mp hxu_img
      have hu_arm : u ∈ triFixedArmVerts G T₁ x := (Finset.mem_filter.mp hu_filt).1
      obtain ⟨hu_sdiff, K0, hK0p, hT₁K0, huK0⟩ := Finset.mem_filter.mp hu_arm
      have hxu_adj : G.Adj x u := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp hu_sdiff).1
      have hu_notT₁ : u ∉ T₁ := (Finset.mem_sdiff.mp hu_sdiff).2
      -- Any prism `K` containing `T₁` and `u` equals `K0`!
      have hK_uniq : ∀ K ∈ prismFinset G, T₁ ⊆ K → u ∈ K → K = K0 := by
        have huniq_abc : ∀ {x' y' z' : V} (hx'y' : G.Adj x' y') (hy'z' : G.Adj y' z') (hz'x' : G.Adj z' x'),
            T₁ = {x', y', z'} → u ∈ triShellArm G x' y' z' →
            ∀ K ∈ prismFinset G, T₁ ⊆ K → u ∈ K →
              K = {x', y', z', u, shellCross G x' y' u, shellCross G y' z' (shellCross G x' y' u)} := by
          intro x' y' z' hx'y' hy'z' hz'x' hTeq huA K hKp hTK huK
          obtain ⟨u', hu'_fix, hKeq⟩ := (prism_containing_tri_iff hG hx'y' hy'z' hz'x' K).mp ⟨hKp, hTeq ▸ hTK⟩
          rw [hKeq] at huK
          have hu'A := (Finset.mem_filter.mp hu'_fix).1
          have hv'B := (shellCross_spec hG hx'y' hy'z' hz'x' hu'A).1
          have hw'C := (shellCross_spec hG hy'z' hz'x' hx'y' hv'B).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at huK
          rcases huK with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd huA (Finset.disjoint_left.mp (tri_disjoint_triShellArm hG hx'y' hy'z' hz'x') (by simp))
          · exact absurd huA (Finset.disjoint_left.mp (tri_disjoint_triShellArm hG hx'y' hy'z' hz'x') (by simp))
          · exact absurd huA (Finset.disjoint_left.mp (tri_disjoint_triShellArm hG hx'y' hy'z' hz'x') (by simp))
          · exact hKeq
          · exact absurd hv'B (Finset.disjoint_left.mp (triShellArm_disjoint hG hx'y' hy'z' hz'x') huA)
          · exact absurd huA (Finset.disjoint_left.mp (triShellArm_disjoint hG hz'x' hx'y' hy'z') hw'C)
        have hxT₁' := hT₁eq ▸ hxT₁
        have hu_arm' : u ∈ G.neighborFinset x \ T₁ := hu_sdiff
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxT₁'
        intro K hKp hTK huK
        rcases hxT₁' with rfl | rfl | rfl
        · have huA : u ∈ triShellArm G x b c := by
            rw [hT₁eq] at hu_arm'
            exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hu_arm').2 (by simp [h]),
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hu_arm').2 (by simp [h]),
                (Finset.mem_sdiff.mp hu_arm').1⟩⟩
          exact (huniq_abc hab hbc hca hT₁eq huA K hKp hTK huK).trans
            (huniq_abc hab hbc hca hT₁eq huA K0 hK0p hT₁K0 huK0).symm
        · have hrot : T₁ = {x, c, a} := hT₁eq.trans (tri_rot1 a x c)
          have huA : u ∈ triShellArm G x c a := by
            rw [hrot] at hu_arm'
            exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hu_arm').2 (by simp [h]),
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hu_arm').2 (by simp [h]),
                (Finset.mem_sdiff.mp hu_arm').1⟩⟩
          exact (huniq_abc hbc hca hab hrot huA K hKp hTK huK).trans
            (huniq_abc hbc hca hab hrot huA K0 hK0p hT₁K0 huK0).symm
        · have hrot : T₁ = {x, a, b} := hT₁eq.trans (tri_rot2 a b x)
          have huA : u ∈ triShellArm G x a b := by
            rw [hrot] at hu_arm'
            exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hu_arm').2 (by simp [h]),
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hu_arm').2 (by simp [h]),
                (Finset.mem_sdiff.mp hu_arm').1⟩⟩
          exact (huniq_abc hca hab hbc hrot huA K hKp hTK huK).trans
            (huniq_abc hca hab hbc hrot huA K0 hK0p hT₁K0 huK0).symm
      -- Every `(T', Q) ∈ EdgeC4s (x, u)` has `T' = {x, u, shellTriMate G x u}` and `Q ⊆ K0` with `{x, u} ⊆ Q`!
      obtain ⟨eK⟩ := (Finset.mem_filter.mp hK0p).2
      let ix := eK.symm ⟨x, hT₁K0 hxT₁⟩
      let iu := eK.symm ⟨u, huK0⟩
      let TS : Finset (Fin 6) := Finset.univ.filter fun i => (eK i).1 ∈ T₁
      have hTS_img : TS.image (fun i => (eK i).1) = T₁ := by
        ext z; simp only [Finset.mem_image, TS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hz⟩ => hz ▸ hi, fun hz => ⟨eK.symm ⟨z, hT₁K0 hz⟩, by simp [hz], by simp⟩⟩
      have hTS_mem : TS ∈ ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))) := by
        rw [← prismGraph_tri_list]
        obtain ⟨hT3, hTcl⟩ := (Finset.mem_filter.mp hT₁).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · have := Finset.card_image_of_injective TS (fun _ _ h => eK.injective (Subtype.ext h))
          rw [hTS_img, hT3] at this; exact this.symm
        · intro i hi j hj hij
          exact eK.map_rel_iff.mp (hTcl _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
            fun h => hij (eK.injective (Subtype.ext h)))
      have hix_TS : ix ∈ TS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ix, hxT₁]⟩
      have hiu_notTS : iu ∉ TS := fun h => hu_notT₁ (by simpa [iu] using (Finset.mem_filter.mp h).2)
      have hix_iu : prismGraph.Adj ix iu := eK.map_rel_iff.mp (by simpa [ix, iu] using hxu_adj)
      have h2 := prismGraph_c4_cross_count TS hTS_mem ix hix_TS iu hiu_notTS hix_iu
      rw [← h2]
      refine Finset.card_le_card_of_injOn (fun p => Finset.univ.filter fun i : Fin 6 => (eK i).1 ∈ p.2) ?_ ?_
      · intro p hp
        obtain ⟨hpF, hp_eq⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpSZ, K, hKp, hQK, hT₁K⟩ := Finset.mem_filter.mp hpF
        obtain ⟨T', hT'Z, hp_img⟩ := Finset.mem_biUnion.mp hpSZ
        obtain ⟨Q, hQ_np, hp_rfl⟩ := Finset.mem_image.mp hp_img
        subst hp_rfl
        have hp_eq' : T' ∩ Q = {x, u} := hp_eq
        have huQ : u ∈ Q := (Finset.mem_inter.mp (show u ∈ T' ∩ Q by rw [hp_eq']; simp)).2
        have hxQ : x ∈ Q := (Finset.mem_inter.mp (show x ∈ T' ∩ Q by rw [hp_eq']; simp)).2
        have hK_eq : K = K0 := hK_uniq K hKp hT₁K (hQK huQ)
        have hQK0 : Q ⊆ K0 := hK_eq ▸ hQK
        have hQc4 : Q ∈ c4Finset G := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ_np).1).1
        obtain ⟨hQ4, hQreg⟩ := (Finset.mem_filter.mp hQc4).2
        let QS : Finset (Fin 6) := Finset.univ.filter fun i => (eK i).1 ∈ Q
        have hQS_img : QS.image (fun i => (eK i).1) = Q := by
          ext z; simp only [Finset.mem_image, QS, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi, hz⟩ => hz ▸ hi, fun hz => ⟨eK.symm ⟨z, hQK0 hz⟩, by simp [hz], by simp⟩⟩
        have hQS_mem : QS ∈ ({{0, 1, 3, 4}, {1, 2, 4, 5}, {0, 2, 3, 5}} : Finset (Finset (Fin 6))) := by
          rw [← prismGraph_c4_list]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · have := Finset.card_image_of_injective QS (fun _ _ h => eK.injective (Subtype.ext h))
            rw [hQS_img, hQ4] at this; exact this.symm
          · intro i hi
            have hnb : (prismGraph.neighborFinset i ∩ QS).card = (G.neighborFinset (eK i).1 ∩ Q).card := by
              refine Finset.card_bij (fun j _ => (eK j).1) ?_
                (fun _ _ _ _ h => eK.injective (Subtype.ext h)) ?_
              · intro j hj
                obtain ⟨hij, hjS⟩ := Finset.mem_inter.mp hj
                exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
                  (eK.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset prismGraph _ _).mp hij)),
                  (Finset.mem_filter.mp hjS).2⟩
              · intro z hz
                obtain ⟨hiz, hzQ⟩ := Finset.mem_inter.mp hz
                refine ⟨eK.symm ⟨z, hQK0 hzQ⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩, by simp⟩
                · exact (SimpleGraph.mem_neighborFinset prismGraph _ _).mpr
                    (eK.map_rel_iff.mp (by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hiz))
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hzQ⟩
            rw [hnb, hQreg (eK i).1 (Finset.mem_filter.mp hi).2]
        exact Finset.mem_filter.mpr ⟨hQS_mem,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ix, hxQ]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [iu, huQ]⟩⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        obtain ⟨hp₁F, hp₁_eq⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hp₂F, hp₂_eq⟩ := Finset.mem_filter.mp hp₂
        obtain ⟨hp₁SZ, K₁, hK₁p, hQ₁K₁, hT₁K₁⟩ := Finset.mem_filter.mp hp₁F
        obtain ⟨hp₂SZ, K₂, hK₂p, hQ₂K₂, hT₁K₂⟩ := Finset.mem_filter.mp hp₂F
        obtain ⟨T₁', hT₁'Z, hp₁_img⟩ := Finset.mem_biUnion.mp hp₁SZ
        obtain ⟨Q₁, _, hp₁_rfl⟩ := Finset.mem_image.mp hp₁_img
        obtain ⟨T₂', hT₂'Z, hp₂_img⟩ := Finset.mem_biUnion.mp hp₂SZ
        obtain ⟨Q₂, _, hp₂_rfl⟩ := Finset.mem_image.mp hp₂_img
        subst hp₁_rfl; subst hp₂_rfl
        have hp₁_eq' : T₁' ∩ Q₁ = {x, u} := hp₁_eq
        have hp₂_eq' : T₂' ∩ Q₂ = {x, u} := hp₂_eq
        have huQ₁ : u ∈ Q₁ := (Finset.mem_inter.mp (show u ∈ T₁' ∩ Q₁ by rw [hp₁_eq']; simp)).2
        have huQ₂ : u ∈ Q₂ := (Finset.mem_inter.mp (show u ∈ T₂' ∩ Q₂ by rw [hp₂_eq']; simp)).2
        have hQ₁K0 : Q₁ ⊆ K0 := (hK_uniq K₁ hK₁p hT₁K₁ (hQ₁K₁ huQ₁)) ▸ hQ₁K₁
        have hQ₂K0 : Q₂ ⊆ K0 := (hK_uniq K₂ hK₂p hT₁K₂ (hQ₂K₂ huQ₂)) ▸ hQ₂K₂
        dsimp only at hEq
        have hQ_eq : Q₁ = Q₂ := by
          ext z; constructor <;> intro hz
          · have hm : eK.symm ⟨z, hQ₁K0 hz⟩ ∈ Finset.univ.filter fun i : Fin 6 => (eK i).1 ∈ Q₂ := by
              rw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hz⟩
            simpa using (Finset.mem_filter.mp hm).2
          · have hm : eK.symm ⟨z, hQ₂K0 hz⟩ ∈ Finset.univ.filter fun i : Fin 6 => (eK i).1 ∈ Q₁ := by
              rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hz⟩
            simpa using (Finset.mem_filter.mp hm).2
        have hT_eq : T₁' = T₂' := by
          have hT_of : ∀ {T' : Finset V}, T' ∈ trianglesFinset G → x ∈ T' → u ∈ T' →
              T' = {x, u, shellTriMate G x u} := by
            intro T' hT' hxT' huT'
            obtain ⟨h3, hcl⟩ := (Finset.mem_filter.mp hT').2
            have hsub : ({x, u} : Finset V) ⊆ T' := fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
            have hsdiff : (T' \ {x, u}).card = 1 := by
              have h := Finset.card_sdiff_add_card_eq_card hsub
              rw [Finset.card_pair hxu_adj.ne, h3] at h
              exact Nat.add_right_cancel h
            obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hsdiff
            obtain ⟨hmT', hm_not⟩ := Finset.mem_sdiff.mp (show m ∈ T' \ {x, u} by rw [hm_eq]; simp)
            have hm_mate : m = shellTriMate G x u :=
              shellTriMate_eq_of_adj hG hxu_adj (hcl x hxT' m hmT' fun h => hm_not (by simp [h]))
                (hcl u huT' m hmT' fun h => hm_not (by simp [h]))
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hz
              by_cases h1' : z = x; · exact Or.inl h1'
              by_cases h2' : z = u; · exact Or.inr (Or.inl h2')
              have : z ∈ T' \ {x, u} := Finset.mem_sdiff.mpr ⟨hz, by simp [h1', h2']⟩
              rw [hm_eq, Finset.mem_singleton] at this; exact Or.inr (Or.inr (this.trans hm_mate))
            · rintro (rfl | rfl | rfl); exact hxT'; exact huT'; exact hm_mate ▸ hmT'
          exact (hT_of (Finset.mem_filter.mp hT₁'Z).1
              (Finset.mem_inter.mp (show x ∈ T₁' ∩ Q₁ by rw [hp₁_eq']; simp)).1
              (Finset.mem_inter.mp (show u ∈ T₁' ∩ Q₁ by rw [hp₁_eq']; simp)).1).trans
            (hT_of (Finset.mem_filter.mp hT₂'Z).1
              (Finset.mem_inter.mp (show x ∈ T₂' ∩ Q₂ by rw [hp₂_eq']; simp)).1
              (Finset.mem_inter.mp (show u ∈ T₂' ∩ Q₂ by rw [hp₂_eq']; simp)).1).symm
        exact Prod.ext hT_eq hQ_eq
    calc Fiber.card ≤ (GoodPairs.biUnion EdgeC4s).card := Finset.card_le_card hFiber_sub
      _ ≤ ∑ xu ∈ GoodPairs, (EdgeC4s xu).card := Finset.card_biUnion_le
      _ ≤ ∑ _xu ∈ GoodPairs, 2 := Finset.sum_le_sum hEdge_le2
      _ = 2 * GoodPairs.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = 2 * triFixedInternalCap G T₁ := by rw [hGP_card]
  linarith only [hLHS, hdc, hRHS]

end ZCrossEdgeCoupling

/-! ### Section 4: Per-Triangle `Z`-Coupled Dual & `#g8[915] | #L₂(3) = 0 ≤ 337` -/

section G8915Le337

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No two fixed-point-free involutions on a `12`-element finite set can agree on exact `10`
elements (the `2`-element complement `{x, y}` is preserved by both, forcing `f₁ x = y = f₂ x`). -/
private lemma fpf_invol_agree_ne_ten {α : Type*} [DecidableEq α] (A : Finset α)
    (hA : A.card = 12) (f₁ f₂ : α → α)
    (hm1 : ∀ x ∈ A, f₁ x ∈ A) (hi1 : ∀ x ∈ A, f₁ (f₁ x) = x) (hn1 : ∀ x ∈ A, f₁ x ≠ x)
    (hm2 : ∀ x ∈ A, f₂ x ∈ A) (hi2 : ∀ x ∈ A, f₂ (f₂ x) = x) (hn2 : ∀ x ∈ A, f₂ x ≠ x) :
    (A.filter fun x => f₁ x = f₂ x).card ≠ 10 := by
  intro h10
  set E := A.filter fun x => f₁ x = f₂ x
  have hsub : E ⊆ A := Finset.filter_subset _ _
  have hc2 : (A \ E).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card hsub; omega
  obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp hc2
  have hx_in : x ∈ A \ E := hEq ▸ by simp
  have hxA : x ∈ A := (Finset.mem_sdiff.mp hx_in).1
  have hx_notE : x ∉ E := (Finset.mem_sdiff.mp hx_in).2
  have hpres : ∀ (f : α → α), (∀ z ∈ A, f z ∈ A) → (∀ z ∈ A, f (f z) = z) →
      (∀ z ∈ E, f z ∈ E) → f x ∈ A \ E := by
    intro f hmf hif hfE
    refine Finset.mem_sdiff.mpr ⟨hmf x hxA, fun hfxE => hx_notE ?_⟩
    have := hfE (f x) hfxE; rwa [hif x hxA] at this
  have hf1E : ∀ z ∈ E, f₁ z ∈ E := by
    intro z hz
    obtain ⟨hzA, heq⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨hm1 z hzA, ?_⟩
    rw [hi1 z hzA, heq, hi2 z hzA]
  have hf2E : ∀ z ∈ E, f₂ z ∈ E := by
    intro z hz
    obtain ⟨hzA, heq⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨hm2 z hzA, ?_⟩
    rw [← heq, hi1 z hzA, heq, hi2 z hzA]
  have h1_in : f₁ x ∈ ({x, y} : Finset α) := hEq ▸ hpres f₁ hm1 hi1 hf1E
  have h2_in : f₂ x ∈ ({x, y} : Finset α) := hEq ▸ hpres f₂ hm2 hi2 hf2E
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1_in h2_in
  have h1y : f₁ x = y := h1_in.resolve_left (hn1 x hxA)
  have h2y : f₂ x = y := h2_in.resolve_left (hn2 x hxA)
  exact hx_notE (Finset.mem_filter.mpr ⟨hxA, h1y.trans h2y.symm⟩)

/-- Tiny pure-`ℕ` helpers keeping `omega` isolated from large tactic contexts. -/
private lemma sum3_eq_one_cases {x y z : ℕ} (h : x + y + z = 1) :
    x = 1 ∨ y = 1 ∨ z = 1 := by omega

private lemma even_le_nine_le_eight {n r : ℕ} (h1 : n ≤ 9) (h2 : n = 2 * r) : n ≤ 8 := by omega

private lemma two_mul_le_eleven {q : ℕ} (h : 2 * q ≤ 11) : q ≤ 5 := by omega

private lemma three_even_sum_two_cases {x y z a b c : ℕ}
    (hx : x + 2 * a = 12) (hy : y + 2 * b = 12) (hz : z + 2 * c = 12)
    (hsum : x + y + z = 2) :
    2 * a = 10 ∨ 2 * b = 10 ∨ 2 * c = 10 := by omega

/-- Pure-`ℕ` per-triangle `Z`-coupled dual arithmetic lemma (`6` variables, `< 0.1s` via `linarith only`). -/
private lemma z_dual_arith
    {p g c0 Q R K : ℕ}
    (hp12 : p ≤ 12) (hp11 : p ≠ 11) (hg_le_p : g ≤ p)
    (hRQ : R ≤ Q) (hQ_ub : 2 * Q + 3 * p + 2 * g ≤ 36)
    (hK_eq : K + 36 = 2 * Q + 6 * p)
    (hc0_eq : c0 + g + 2 * R = 3 * (12 - p))
    (hcut11 : 11 * g ≤ 3 * p + 7 * c0)
    (h3div : R = Q → ∃ q : ℕ, Q = 3 * q)
    (h00 : p = 0 → g = 0 → c0 ≠ 2)
    (h11 : p = 1 → g = 1 → R ≤ 14) :
    216 + 614 * g + 6 * K ≤
      91 * (6 * p + c0) + (if g = 0 ∧ c0 = 0 then 6 * (36 - 3 * p) else 0) := by
  have hc0_lin : c0 + g + 2 * R + 3 * p = 36 := by
    have hsub36 : 3 * (12 - p) + 3 * p = 36 := by rw [← mul_add, Nat.sub_add_cancel hp12]
    linarith only [hc0_eq, hsub36]
  by_cases hgp : g < p
  · have hgp1 : g + 1 ≤ p := hgp
    have hmain : 216 + 614 * g + 6 * K ≤ 91 * (6 * p + c0) := by
      linarith only [hgp1, hRQ, hQ_ub, hK_eq, hc0_lin]
    by_cases hZ : g = 0 ∧ c0 = 0
    · rw [ite_eq_left hZ]; linarith only [hmain]
    · rw [ite_eq_right hZ]; exact hmain
  · have hge : g = p := by omega
    by_cases hp0 : p = 0
    · have hg0 : g = 0 := by omega
      have hne2 : c0 ≠ 2 := h00 hp0 hg0
      by_cases hc0 : c0 = 0
      · rw [ite_eq_left ⟨hg0, hc0⟩]
        have h36 : 36 - 3 * p = 36 := by omega
        rw [h36]
        linarith only [hp0, hg0, hc0, hRQ, hQ_ub, hK_eq, hc0_lin]
      · rw [ite_eq_right (fun h => hc0 h.2)]
        have hR16 : R ≤ 16 := by
          have : c0 + 2 * R = 36 := by linarith only [hp0, hg0, hc0_lin]
          omega
        linarith only [hp0, hg0, hR16, hQ_ub, hK_eq, hc0_lin]
    · have hnotZ : ¬ (g = 0 ∧ c0 = 0) := fun h => hp0 (hge ▸ h.1)
      rw [ite_eq_right hnotZ]
      by_cases hp1 : p = 1
      · have hg1 : g = 1 := by omega
        have hR14 : R ≤ 14 := h11 hp1 hg1
        linarith only [hp1, hg1, hR14, hQ_ub, hK_eq, hc0_lin]
      · by_cases hp3 : p = 3
        · have hR9 : R ≤ 9 := by
            by_contra h
            have hQ10 : Q ≤ 10 := by
              have : 2 * Q ≤ 21 := by linarith only [hp3, hge, hQ_ub]
              omega
            have hRQ_eq : R = Q := by linarith only [h, hRQ, hQ10]
            have hQ_eq : Q = 10 := by linarith only [h, hRQ, hQ10]
            obtain ⟨q, hq⟩ := h3div hRQ_eq
            omega
          linarith only [hp3, hge, hR9, hQ_ub, hK_eq, hc0_lin]
        · by_cases hp5 : p = 5
          · have hR4 : R ≤ 4 := by
              by_contra h
              have hQ5 : Q ≤ 5 := by
                have : 2 * Q ≤ 11 := by linarith only [hp5, hge, hQ_ub]
                omega
              have hRQ_eq : R = Q := by linarith only [h, hRQ, hQ5]
              have hQ_eq : Q = 5 := by linarith only [h, hRQ, hQ5]
              obtain ⟨q, hq⟩ := h3div hRQ_eq
              omega
            linarith only [hp5, hge, hR4, hQ_ub, hK_eq, hc0_lin]
          · have hcases : p = 2 ∨ p = 4 ∨ p = 6 ∨ p = 7 ∨ 8 ≤ p := by omega
            rcases hcases with rfl | rfl | rfl | rfl | hp8
            · have hc0_4 : 4 ≤ c0 := by
                have h1 : 16 ≤ 7 * c0 := by linarith only [hge, hcut11]
                have h2 : c0 + 2 * R = 28 := by linarith only [hge, hc0_lin]
                omega
              linarith only [hge, hQ_ub, hK_eq, hc0_4]
            · have hc0_6 : 6 ≤ c0 := by
                have h1 : 32 ≤ 7 * c0 := by linarith only [hge, hcut11]
                have h2 : c0 + 2 * R = 20 := by linarith only [hge, hc0_lin]
                omega
              linarith only [hge, hQ_ub, hK_eq, hc0_6]
            · have hc0_8 : 8 ≤ c0 := by
                have h1 : 48 ≤ 7 * c0 := by linarith only [hge, hcut11]
                have h2 : c0 + 2 * R = 12 := by linarith only [hge, hc0_lin]
                omega
              linarith only [hge, hQ_ub, hK_eq, hc0_8]
            · have hQ0 : Q = 0 := by
                have : 2 * Q ≤ 1 := by linarith only [hge, hQ_ub]
                omega
              have hc0_8 : 8 ≤ c0 := by
                have : 56 ≤ 7 * c0 := by linarith only [hge, hcut11]
                omega
              linarith only [hge, hQ0, hK_eq, hc0_8]
            · linarith only [hp8, hge, hQ_ub]

private lemma ite_add_ite_eq_zero {P Q : Prop} [Decidable P] [Decidable Q]
    (h : (if P then 1 else 0) + (if Q then 1 else 0) = 0) : ¬ P ∧ ¬ Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ] at h ⊢

private lemma ite_add_ite_eq_two {P Q : Prop} [Decidable P] [Decidable Q]
    (h : (if P then 1 else 0) + (if Q then 1 else 0) = 2) : P ∧ Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ] at h ⊢

open Classical in
/-- Arm-indexed subsets for the per-triangle `Z`-coupled dual decomposition. -/
private noncomputable def shellArmF (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) : Finset V :=
  (shellFixed G x y z).filter fun u =>
    shellCross G x y (shellTriMate G x u) = shellTriMate G y (shellCross G x y u)

open Classical in
private noncomputable def shellArmE (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) : Finset V :=
  (shellMoved G x y z).filter fun u =>
    shellCross G x y (shellTriMate G x u) = shellTriMate G y (shellCross G x y u) ∧
    shellTriMate G x u ∈ shellMoved G x y z

open Classical in
private noncomputable def shellArmS (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) : Finset V :=
  (shellMoved G x y z).filter fun u => shellTriMate G x u ∈ shellMoved G x y z

open Classical in
private noncomputable def shellArmK (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) : Finset V :=
  (shellFixed G x y z).filter fun u => shellTriMate G x u ∈ shellFixed G x y z

/-- Per-arm structural & parity laws for the `Z`-coupled triangle-shell dual (under `#L₂(3) = 0`). -/
private lemma shell_arm_dual_props (hG : IsConway99 G)
    (hNoL23 : ∀ M : Finset V, ¬ IsInducedL23 G M)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    let p := (shellFixed G x y z).card
    let M := (shellMoved G x y z).card
    p + M = 12 ∧
    (shellFixed G x y z).card = (shellFixed G y z x).card ∧
    (shellArmK G x y z).card + 12 = (shellArmS G x y z).card + 2 * p ∧
    2 ∣ (shellArmS G x y z).card ∧
    2 ∣ (shellArmE G x y z).card ∧
    (shellArmE G x y z).card ≤ (shellArmS G x y z).card ∧
    (shellArmE G x y z).card ≤ (shellArmS G y z x).card ∧
    (shellArmS G x y z).card + (shellArmF G x y z).card + (shellArmF G z x y).card ≤ M ∧
    ((triShellArm G x y z).filter fun u => c4PrismCount G (shellQAB G x y u) = 0).card +
      (shellArmF G x y z).card + (shellArmE G x y z).card = M ∧
    ((triShellArm G x y z).filter fun u => c4PrismCount G (shellQAB G x y u) = 2).card =
      (shellArmF G x y z).card ∧
    (p = 0 → (shellArmE G x y z).card ≠ 10) := by
  classical
  intro p M
  have hA12 := triShellArm_card hG hxy hyz hzx
  have hFN : p + M = 12 := by
    have := Finset.card_filter_add_card_filter_not (s := triShellArm G x y z)
      (p := fun u => shellHolonomy G x y z u = u)
    simpa only [p, M, shellFixed, shellMoved, hA12] using this
  have hF_bij : (shellFixed G x y z).card = (shellFixed G y z x).card := by
    refine Finset.card_bij (fun u _ => shellCross G x y u) ?_ ?_ ?_
    · intro u hu; exact (shellCross_maps_fixed hG hxy hyz hzx (Finset.mem_filter.mp hu).1).2.1.mp hu
    · intro u₁ hu₁ u₂ hu₂ h
      have h1 := (shellCross_spec hG hxy hyz hzx (Finset.mem_filter.mp hu₁).1).2.2.1
      have h2 := (shellCross_spec hG hxy hyz hzx (Finset.mem_filter.mp hu₂).1).2.2.1
      rw [← h1, ← h2, h]
    · intro v hv
      have hvB := (Finset.mem_filter.mp hv).1
      have hvB' : v ∈ triShellArm G y x z := triShellArm_swap (G := G) ▸ hvB
      have ⟨huA', _, hinv, _⟩ := shellCross_spec hG hxy.symm hzx.symm hyz.symm hvB'
      have huA : shellCross G y x v ∈ triShellArm G x y z := triShellArm_swap (G := G) ▸ huA'
      exact ⟨shellCross G y x v, (shellCross_maps_fixed hG hxy hyz hzx huA).2.1.mpr (hinv.symm ▸ hv), hinv⟩
  have hcross_FN : ((shellFixed G x y z).filter fun u => shellTriMate G x u ∈ shellMoved G x y z).card =
      ((shellMoved G x y z).filter fun u => shellTriMate G x u ∈ shellFixed G x y z).card := by
    refine Finset.card_bij (fun u _ => shellTriMate G x u) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huF, hmN⟩ := Finset.mem_filter.mp hu
      have hinv := (shellTriMate_arm hG hxy hyz hzx (Finset.mem_filter.mp huF).1).2.2.1
      exact Finset.mem_filter.mpr ⟨hmN, hinv.symm ▸ huF⟩
    · intro u₁ hu₁ u₂ hu₂ h
      have h1 := (shellTriMate_arm hG hxy hyz hzx (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).1).2.2.1
      have h2 := (shellTriMate_arm hG hxy hyz hzx (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).1).2.2.1
      rw [← h1, ← h2, h]
    · intro u hu
      obtain ⟨huN, hmF⟩ := Finset.mem_filter.mp hu
      have hinv := (shellTriMate_arm hG hxy hyz hzx (Finset.mem_filter.mp huN).1).2.2.1
      exact ⟨shellTriMate G x u, Finset.mem_filter.mpr ⟨hmF, hinv.symm ▸ huN⟩, hinv⟩
  have hF_split : (shellArmK G x y z).card +
      ((shellFixed G x y z).filter fun u => shellTriMate G x u ∈ shellMoved G x y z).card = p := by
    have hpart := Finset.card_filter_add_card_filter_not (s := shellFixed G x y z)
      (p := fun u => shellTriMate G x u ∈ shellFixed G x y z)
    have heq : (shellFixed G x y z).filter (fun u => shellTriMate G x u ∉ shellFixed G x y z) =
        (shellFixed G x y z).filter fun u => shellTriMate G x u ∈ shellMoved G x y z := by
      ext u; simp only [Finset.mem_filter, shellFixed, shellMoved]
      constructor
      · rintro ⟨⟨huA, hpi⟩, hnot⟩
        have hmA := (shellTriMate_arm hG hxy hyz hzx huA).1
        exact ⟨⟨huA, hpi⟩, hmA, fun hm => hnot ⟨hmA, hm⟩⟩
      · rintro ⟨⟨huA, hpi⟩, _, hm⟩
        exact ⟨⟨huA, hpi⟩, fun ⟨_, h⟩ => hm h⟩
    rw [heq] at hpart; exact hpart
  have hN_split : (shellArmS G x y z).card +
      ((shellMoved G x y z).filter fun u => shellTriMate G x u ∈ shellFixed G x y z).card = M := by
    have hpart := Finset.card_filter_add_card_filter_not (s := shellMoved G x y z)
      (p := fun u => shellTriMate G x u ∈ shellMoved G x y z)
    have heq : (shellMoved G x y z).filter (fun u => shellTriMate G x u ∉ shellMoved G x y z) =
        (shellMoved G x y z).filter fun u => shellTriMate G x u ∈ shellFixed G x y z := by
      ext u; simp only [Finset.mem_filter, shellFixed, shellMoved]
      constructor
      · rintro ⟨⟨huA, hpi⟩, hnot⟩
        have hmA := (shellTriMate_arm hG hxy hyz hzx huA).1
        refine ⟨⟨huA, hpi⟩, hmA, ?_⟩; by_contra hne; exact hnot ⟨hmA, hne⟩
      · rintro ⟨⟨huA, hpi⟩, _, hm⟩
        exact ⟨⟨huA, hpi⟩, fun ⟨_, h⟩ => h hm⟩
    rw [heq] at hpart; exact hpart
  have hKS_rel : (shellArmK G x y z).card + 12 = (shellArmS G x y z).card + 2 * p := by
    linarith only [hFN, hcross_FN, hF_split, hN_split]
  have hS_even : 2 ∣ (shellArmS G x y z).card := by
    refine even_card_of_fpf_invol (shellArmS G x y z) (shellTriMate G x) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huN, hmN⟩ := Finset.mem_filter.mp hu
      have hinv := (shellTriMate_arm hG hxy hyz hzx (Finset.mem_filter.mp huN).1).2.2.1
      exact Finset.mem_filter.mpr ⟨hmN, hinv.symm ▸ huN⟩
    · intro u hu
      exact (shellTriMate_arm hG hxy hyz hzx (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).2.2.1
    · intro u hu
      exact (shellTriMate_arm hG hxy hyz hzx (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).2.1
  have hE_even : 2 ∣ (shellArmE G x y z).card := by
    refine even_card_of_fpf_invol (shellArmE G x y z) (shellTriMate G x) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huN, hmatch, hmN⟩ := Finset.mem_filter.mp hu
      have huA := (Finset.mem_filter.mp huN).1
      have hinv_x := (shellTriMate_arm hG hxy hyz hzx huA).2.2.1
      have hvB := (shellCross_spec hG hxy hyz hzx huA).1
      have hinv_y := (shellTriMate_arm hG hyz hzx hxy hvB).2.2.1
      refine Finset.mem_filter.mpr ⟨hmN, ?_, hinv_x.symm ▸ huN⟩
      rw [hinv_x, hmatch, hinv_y]
    · intro u hu
      exact (shellTriMate_arm hG hxy hyz hzx (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).2.2.1
    · intro u hu
      exact (shellTriMate_arm hG hxy hyz hzx (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).2.1
  have hE_le_Sx : (shellArmE G x y z).card ≤ (shellArmS G x y z).card :=
    Finset.card_le_card fun u hu => by
      obtain ⟨huN, _, hmN⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨huN, hmN⟩
  have hE_le_Sy : (shellArmE G x y z).card ≤ (shellArmS G y z x).card := by
    refine Finset.card_le_card_of_injOn (shellCross G x y) ?_ ?_
    · intro u hu
      obtain ⟨huN, hmatch, hmN⟩ := Finset.mem_filter.mp hu
      have huA := (Finset.mem_filter.mp huN).1
      have hmA := (Finset.mem_filter.mp hmN).1
      have hvN := (shellCross_maps_fixed hG hxy hyz hzx huA).2.2.mp huN
      have hmvN := (shellCross_maps_fixed hG hxy hyz hzx hmA).2.2.mp hmN
      exact Finset.mem_filter.mpr ⟨hvN, hmatch ▸ hmvN⟩
    · intro u₁ hu₁ u₂ hu₂ h
      have h1 := (shellCross_spec hG hxy hyz hzx (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).1).2.2.1
      have h2 := (shellCross_spec hG hxy hyz hzx (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).1).2.2.1
      rw [← h1, ← h2, h]
  have hS_add_F : (shellArmS G x y z).card + (shellArmF G x y z).card + (shellArmF G z x y).card ≤ M := by
    let Fout := (shellFixed G x y z).filter fun u => shellTriMate G x u ∈ shellMoved G x y z
    let Fzx' := (shellArmF G z x y).image (shellCross G z x)
    have hFxy_sub : shellArmF G x y z ⊆ Fout := fun u hu => by
      obtain ⟨huF, hmatch⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨huF, (shellFixed_mate_laws_of_no_l23 hG hNoL23 hxy hyz hzx huF hmatch).1⟩
    have hFzx'_sub : Fzx' ⊆ Fout := fun u hu => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hwF, hmatch⟩ := Finset.mem_filter.mp hw
      have hwC := (Finset.mem_filter.mp hwF).1
      have huF := (shellCross_maps_fixed hG hzx hxy hyz hwC).2.1.mp hwF
      have hmwN := (shellFixed_mate_laws_of_no_l23 hG hNoL23 hzx hxy hyz hwF hmatch).1
      have hmwC := (Finset.mem_filter.mp hmwN).1
      have hmuN := (shellCross_maps_fixed hG hzx hxy hyz hmwC).2.2.mp hmwN
      exact Finset.mem_filter.mpr ⟨huF, hmatch ▸ hmuN⟩
    have hFzx'_card : Fzx'.card = (shellArmF G z x y).card := by
      refine Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ h => ?_
      have h1 := (shellCross_spec hG hzx hxy hyz (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).1).2.2.1
      have h2 := (shellCross_spec hG hzx hxy hyz (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).1).2.2.1
      rw [← h1, ← h2, h]
    have hdisj : Disjoint (shellArmF G x y z) Fzx' := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      obtain ⟨huF, hmatch1⟩ := Finset.mem_filter.mp hu1
      obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hu2
      obtain ⟨hwF, hmatch2⟩ := Finset.mem_filter.mp hw
      have huA := (Finset.mem_filter.mp huF).1
      have hpi_u := (Finset.mem_filter.mp huF).2
      have hwC := (Finset.mem_filter.mp hwF).1
      have hvB := (shellCross_spec hG hxy hyz hzx huA).1
      have hw'C := (shellCross_spec hG hyz hzx hxy hvB).1
      have hw_is_w' : w = shellCross G y z (shellCross G x y u) := by
        have h1 := (shellCross_spec hG hzx hxy hyz hwC).2.2.1
        have h2 := (shellCross_spec hG hzx hxy hyz hw'C).2.2.1
        have hpi_u' : shellCross G z x (shellCross G y z (shellCross G x y u)) = u := hpi_u
        calc w = shellCross G x z (shellCross G z x w) := h1.symm
          _ = shellCross G x z u := congrArg (shellCross G x z) hw_eq
          _ = shellCross G x z (shellCross G z x (shellCross G y z (shellCross G x y u))) :=
            congrArg (shellCross G x z) hpi_u'.symm
          _ = shellCross G y z (shellCross G x y u) := h2
      have hy_match : shellTriMate G z w = shellCross G x z (shellTriMate G x u) := by
        have hmwC := (shellTriMate_arm hG hzx hxy hyz hwC).1
        have hinv := (shellCross_spec hG hzx hxy hyz hmwC).2.2.1
        rw [← hinv, hmatch2, hw_eq]
      exact (shellFixed_mate_laws_of_no_l23 hG hNoL23 hxy hyz hzx huF hmatch1).2 (hw_is_w' ▸ hy_match)
    have hle : (shellArmF G x y z).card + (shellArmF G z x y).card ≤ Fout.card := by
      rw [← hFzx'_card, ← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hFxy_sub hFzx'_sub)
    linarith only [hcross_FN, hN_split, hle]
  have hc0_arm : ((triShellArm G x y z).filter fun u => c4PrismCount G (shellQAB G x y u) = 0).card +
      (shellArmF G x y z).card + (shellArmE G x y z).card = M := by
    let C0A := (triShellArm G x y z).filter fun u => c4PrismCount G (shellQAB G x y u) = 0
    let M1 := (shellMoved G x y z).filter fun u =>
      shellCross G x y (shellTriMate G x u) = shellTriMate G y (shellCross G x y u)
    have hC0_eq : C0A = (shellMoved G x y z).filter fun u =>
        shellCross G x y (shellTriMate G x u) ≠ shellTriMate G y (shellCross G x y u) := by
      ext u; simp only [C0A, Finset.mem_filter, shellMoved]
      constructor
      · rintro ⟨huA, h0⟩
        rw [(shellQAB_spec hG hxy hyz hzx huA).2.2.2.2] at h0
        have ⟨hpi, hne⟩ := ite_add_ite_eq_zero h0
        exact ⟨⟨huA, hpi⟩, hne⟩
      · rintro ⟨⟨huA, hpi⟩, hne⟩
        refine ⟨huA, ?_⟩
        rw [(shellQAB_spec hG hxy hyz hzx huA).2.2.2.2, ite_eq_right hpi, ite_eq_right hne]
    have hsplit_N : C0A.card + M1.card = M := by
      have h := Finset.card_filter_add_card_filter_not (s := shellMoved G x y z)
        (p := fun u => shellCross G x y (shellTriMate G x u) = shellTriMate G y (shellCross G x y u))
      rw [← hC0_eq] at h; linarith only [h]
    have hM1_F : (M1.filter fun u => shellTriMate G x u ∈ shellFixed G x y z).card = (shellArmF G x y z).card := by
      refine Finset.card_bij (fun u _ => shellTriMate G x u) ?_ ?_ ?_
      · intro u hu
        obtain ⟨huM1, hmF⟩ := Finset.mem_filter.mp hu
        obtain ⟨huN, hmatch⟩ := Finset.mem_filter.mp huM1
        have huA := (Finset.mem_filter.mp huN).1
        have hinv_x := (shellTriMate_arm hG hxy hyz hzx huA).2.2.1
        have hvB := (shellCross_spec hG hxy hyz hzx huA).1
        have hinv_y := (shellTriMate_arm hG hyz hzx hxy hvB).2.2.1
        exact Finset.mem_filter.mpr ⟨hmF, by rw [hinv_x, hmatch, hinv_y]⟩
      · intro u₁ hu₁ u₂ hu₂ h
        have h1 := (shellTriMate_arm hG hxy hyz hzx (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).1).1).2.2.1
        have h2 := (shellTriMate_arm hG hxy hyz hzx (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).1).1).2.2.1
        rw [← h1, ← h2, h]
      · intro w hw
        obtain ⟨hwF, hmatch⟩ := Finset.mem_filter.mp hw
        have hwA := (Finset.mem_filter.mp hwF).1
        have hmN := (shellFixed_mate_laws_of_no_l23 hG hNoL23 hxy hyz hzx hwF hmatch).1
        have hinv_x := (shellTriMate_arm hG hxy hyz hzx hwA).2.2.1
        have hvB := (shellCross_spec hG hxy hyz hzx hwA).1
        have hinv_y := (shellTriMate_arm hG hyz hzx hxy hvB).2.2.1
        refine ⟨shellTriMate G x w, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hmN, by rw [hinv_x, hmatch, hinv_y]⟩, hinv_x.symm ▸ hwF⟩, hinv_x⟩
    have hM1_E : M1.filter (fun u => shellTriMate G x u ∉ shellFixed G x y z) = shellArmE G x y z := by
      ext u; simp only [M1, shellArmE, Finset.mem_filter, shellFixed, shellMoved]
      constructor
      · rintro ⟨⟨⟨huA, hpi⟩, hmatch⟩, hnot⟩
        have hmA := (shellTriMate_arm hG hxy hyz hzx huA).1
        exact ⟨⟨huA, hpi⟩, hmatch, hmA, fun hm => hnot ⟨hmA, hm⟩⟩
      · rintro ⟨⟨huA, hpi⟩, hmatch, _, hm⟩
        exact ⟨⟨⟨huA, hpi⟩, hmatch⟩, fun ⟨_, h⟩ => hm h⟩
    have hM1_split := Finset.card_filter_add_card_filter_not (s := M1)
      (p := fun u => shellTriMate G x u ∈ shellFixed G x y z)
    rw [hM1_F, hM1_E] at hM1_split
    change C0A.card + (shellArmF G x y z).card + (shellArmE G x y z).card = M
    linarith only [hsplit_N, hM1_split]
  have hc2_arm : ((triShellArm G x y z).filter fun u => c4PrismCount G (shellQAB G x y u) = 2).card =
      (shellArmF G x y z).card := by
    congr 1; ext u; simp only [shellArmF, shellFixed, Finset.mem_filter]
    constructor
    · rintro ⟨huA, h2⟩
      rw [(shellQAB_spec hG hxy hyz hzx huA).2.2.2.2] at h2
      have ⟨hpi, hmatch⟩ := ite_add_ite_eq_two h2
      exact ⟨⟨huA, hpi⟩, hmatch⟩
    · rintro ⟨⟨huA, hpi⟩, hmatch⟩
      refine ⟨huA, ?_⟩
      rw [(shellQAB_spec hG hxy hyz hzx huA).2.2.2.2, ite_eq_left hpi, ite_eq_left hmatch]
  have hp0_ne10 : p = 0 → (shellArmE G x y z).card ≠ 10 := by
    intro hp0
    have hN_eq : shellMoved G x y z = triShellArm G x y z := by
      have hF0 : shellFixed G x y z = ∅ := Finset.card_eq_zero.mp hp0
      ext u; simp only [shellMoved, Finset.mem_filter]
      exact ⟨And.left, fun huA => ⟨huA, fun hpi => Finset.notMem_empty u (hF0 ▸ Finset.mem_filter.mpr ⟨huA, hpi⟩)⟩⟩
    let f₁ : V → V := shellTriMate G x
    let f₂ : V → V := fun u => shellCross G y x (shellTriMate G y (shellCross G x y u))
    have hE_eq : shellArmE G x y z = (triShellArm G x y z).filter fun u => f₁ u = f₂ u := by
      ext u; simp only [shellArmE, hN_eq, Finset.mem_filter]
      constructor
      · rintro ⟨huA, hmatch, _⟩
        refine ⟨huA, ?_⟩
        dsimp only [f₁, f₂]
        rw [← hmatch, (shellCross_spec hG hxy hyz hzx (shellTriMate_arm hG hxy hyz hzx huA).1).2.2.1]
      · rintro ⟨huA, heq⟩
        have hmA := (shellTriMate_arm hG hxy hyz hzx huA).1
        have hvB := (shellCross_spec hG hxy hyz hzx huA).1
        have hmvB := (shellTriMate_arm hG hyz hzx hxy hvB).1
        have hmvB' : shellTriMate G y (shellCross G x y u) ∈ triShellArm G y x z :=
          triShellArm_swap (G := G) ▸ hmvB
        have hinv := (shellCross_spec hG hxy.symm hzx.symm hyz.symm hmvB').2.2.1
        refine ⟨huA, ?_, hmA⟩
        dsimp only [f₁, f₂] at heq
        rw [heq, hinv]
    rw [hE_eq]
    refine fpf_invol_agree_ne_ten (triShellArm G x y z) hA12 f₁ f₂
      (fun u hu => (shellTriMate_arm hG hxy hyz hzx hu).1)
      (fun u hu => (shellTriMate_arm hG hxy hyz hzx hu).2.2.1)
      (fun u hu => (shellTriMate_arm hG hxy hyz hzx hu).2.1) ?_ ?_ ?_
    · intro u hu
      have hvB := (shellCross_spec hG hxy hyz hzx hu).1
      have hmvB' : shellTriMate G y (shellCross G x y u) ∈ triShellArm G y x z :=
        triShellArm_swap (G := G) ▸ (shellTriMate_arm hG hyz hzx hxy hvB).1
      exact triShellArm_swap (G := G) ▸ (shellCross_spec hG hxy.symm hzx.symm hyz.symm hmvB').1
    · intro u hu
      dsimp only [f₂]
      have hvB := (shellCross_spec hG hxy hyz hzx hu).1
      have hmvB := (shellTriMate_arm hG hyz hzx hxy hvB).1
      have hmvB' : shellTriMate G y (shellCross G x y u) ∈ triShellArm G y x z :=
        triShellArm_swap (G := G) ▸ hmvB
      rw [(shellCross_spec hG hxy.symm hzx.symm hyz.symm hmvB').2.2.1,
        (shellTriMate_arm hG hyz hzx hxy hvB).2.2.1, (shellCross_spec hG hxy hyz hzx hu).2.2.1]
    · intro u hu heq
      have hvB := (shellCross_spec hG hxy hyz hzx hu).1
      have hmvB := (shellTriMate_arm hG hyz hzx hxy hvB).1
      have hmvB' : shellTriMate G y (shellCross G x y u) ∈ triShellArm G y x z :=
        triShellArm_swap (G := G) ▸ hmvB
      have h := congrArg (shellCross G x y) heq
      dsimp only [f₂] at h
      rw [(shellCross_spec hG hxy.symm hzx.symm hyz.symm hmvB').2.2.1] at h
      exact (shellTriMate_arm hG hyz hzx hxy hvB).2.1 h
  exact ⟨hFN, hF_bij, hKS_rel, hS_even, hE_even, hE_le_Sx, hE_le_Sy, hS_add_F, hc0_arm, hc2_arm, hp0_ne10⟩

/-- **Theorem 4 (`conway99_tshell_z_coupled_per_triangle_dual`):**
Under `#L₂(3) = 0`, EVERY triangle `T ∈ trianglesFinset G` satisfies the exact `Z`-coupled integer
dual inequality:
`216 + 614 * g_T + 6 * triFixedInternalCap G T ≤ 91 * (6 * p_T + c₀(T)) + (if T ∈ Z then 6 * (36 - 3 * p_T) else 0)`. -/
theorem conway99_tshell_z_coupled_per_triangle_dual (hG : IsConway99 G)
    (hNoL23 : ∀ M : Finset V, ¬ IsInducedL23 G M)
    {T : Finset V} (hT : T ∈ trianglesFinset G) :
    216 + 614 * triIsoG8915Count hG T + 6 * triFixedInternalCap G T ≤
      91 * (6 * triPrismCount G T + triC4ClassCount G 0 T) +
      (if T ∈ zeroShellTriFinset hG then 6 * (36 - 3 * triPrismCount G T) else 0) := by
  classical
  obtain ⟨hT3, hTcl⟩ := (Finset.mem_filter.mp hT).2
  obtain ⟨a, haT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨b, c, hbc_ne, her⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem haT, hT3] : (T.erase a).card = 2)
  have hb_e : b ∈ T.erase a := by rw [her]; simp
  have hc_e : c ∈ T.erase a := by rw [her]; simp
  have hT_eq : T = {a, b, c} := by have := Finset.insert_erase haT; rw [her] at this; exact this.symm
  have hab : G.Adj a b := hTcl a haT b (Finset.mem_of_mem_erase hb_e) (Finset.mem_erase.mp hb_e).1.symm
  have hbc : G.Adj b c := hTcl b (Finset.mem_of_mem_erase hb_e) c (Finset.mem_of_mem_erase hc_e) hbc_ne
  have hca : G.Adj c a := hTcl c (Finset.mem_of_mem_erase hc_e) a haT (Finset.mem_erase.mp hc_e).1
  have hcut := conway99_triangle_shell_per_triangle_cut hG hT
  have hp12 : triPrismCount G T ≤ 12 := hcut.1
  have hp11 : triPrismCount G T ≠ 11 := hcut.2.1
  have hcut11 : 11 * triIsoG8915Count hG T ≤ 3 * triPrismCount G T + 7 * triC4ClassCount G 0 T :=
    hcut.2.2.2.2.1
  -- Instantiate on all `3` arms `(a, b, c)`, `(b, c, a)`, `(c, a, b)`
  have hA := shell_arm_dual_props hG hNoL23 hab hbc hca
  have hB := shell_arm_dual_props hG hNoL23 hbc hca hab
  have hC := shell_arm_dual_props hG hNoL23 hca hab hbc
  have hp_eq : triPrismCount G T = (shellFixed G a b c).card := by
    rw [hT_eq]; exact triPrismCount_eq_shellFixed_card hG hab hbc hca
  have hp_B : (shellFixed G b c a).card = triPrismCount G T := by rw [← hA.2.1, hp_eq]
  have hp_C : (shellFixed G c a b).card = triPrismCount G T := by rw [← hB.2.1, hp_B]
  have hM_A : (shellMoved G a b c).card = 12 - triPrismCount G T :=
    Nat.eq_sub_of_add_eq' (hp_eq ▸ hA.1)
  have hM_B : (shellMoved G b c a).card = 12 - triPrismCount G T :=
    Nat.eq_sub_of_add_eq' (hp_B ▸ hB.1)
  have hM_C : (shellMoved G c a b).card = 12 - triPrismCount G T :=
    Nat.eq_sub_of_add_eq' (hp_C ▸ hC.1)
  -- Relate `triFixedInternalCap G T` to `shellArmK G a b c + shellArmK G b c a + shellArmK G c a b`
  have hK_sum : triFixedInternalCap G T = (shellArmK G a b c).card + (shellArmK G b c a).card + (shellArmK G c a b).card := by
    unfold triFixedInternalCap
    rw [hT_eq, Finset.sum_insert (by simp [hab.ne, hca.ne.symm]), Finset.sum_pair hbc.ne]
    have hrot1 : ({a, b, c} : Finset V) = {b, c, a} := tri_rot1 a b c
    have hrot2 : ({a, b, c} : Finset V) = {c, a, b} := tri_rot2 a b c
    rw [triFixedArmVerts_eq_shellFixed hG hab hbc hca]
    have h2 : triFixedArmVerts G {a, b, c} b = shellFixed G b c a := by
      rw [hrot1]; exact triFixedArmVerts_eq_shellFixed hG hbc hca hab
    have h3 : triFixedArmVerts G {a, b, c} c = shellFixed G c a b := by
      rw [hrot2]; exact triFixedArmVerts_eq_shellFixed hG hca hab hbc
    rw [h2, h3]; unfold shellArmK; ring
  -- Relate `triC4ClassCount G 0 T` and `triIsoG8915Count hG T` to the `3` arms
  have hc0_sum : triC4ClassCount G 0 T =
      ((triShellArm G a b c).filter fun u => c4PrismCount G (shellQAB G a b u) = 0).card +
      ((triShellArm G b c a).filter fun v => c4PrismCount G (shellQAB G b c v) = 0).card +
      ((triShellArm G c a b).filter fun w => c4PrismCount G (shellQAB G c a w) = 0).card := by
    have h := triC4_touching_partition hG hab hbc hca (fun Q => c4PrismCount G Q = 0)
    have heq : ((c4Class G 0).filter fun Q => (T ∩ Q).card = 2) =
        (c4Finset G).filter fun Q => (({a, b, c} : Finset V) ∩ Q).card = 2 ∧ c4PrismCount G Q = 0 := by
      ext Q; simp only [c4Class, Finset.mem_filter, hT_eq]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    unfold triC4ClassCount; rw [heq]; exact h
  have hg_sum : triIsoG8915Count hG T = (shellArmF G a b c).card + (shellArmF G b c a).card + (shellArmF G c a b).card := by
    rw [triIsoG8915Count_eq_triC4Class2_of_no_l23 hG hNoL23 hT]
    have h := triC4_touching_partition hG hab hbc hca (fun Q => c4PrismCount G Q = 2)
    have heq : ((c4Class G 2).filter fun Q => (T ∩ Q).card = 2) =
        (c4Finset G).filter fun Q => (({a, b, c} : Finset V) ∩ Q).card = 2 ∧ c4PrismCount G Q = 2 := by
      ext Q; simp only [c4Class, Finset.mem_filter, hT_eq]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    unfold triC4ClassCount; rw [heq, h, hA.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.1]
  have hg_le_p : triIsoG8915Count hG T ≤ triPrismCount G T := by
    have hF_disj : ∀ {x y z : V}, G.Adj x y → G.Adj y z → G.Adj z x →
        Disjoint (shellArmF G x y z) ((shellArmF G z x y).image (shellCross G z x)) := by
      intro x y z hxy hyz hzx
      rw [Finset.disjoint_left]; intro u hu1 hu2
      obtain ⟨huF, hmatch1⟩ := Finset.mem_filter.mp hu1
      obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hu2
      obtain ⟨hwF, hmatch2⟩ := Finset.mem_filter.mp hw
      have huA := (Finset.mem_filter.mp huF).1
      have hpi_u := (Finset.mem_filter.mp huF).2
      have hwC := (Finset.mem_filter.mp hwF).1
      have hvB := (shellCross_spec hG hxy hyz hzx huA).1
      have hw'C := (shellCross_spec hG hyz hzx hxy hvB).1
      have hw_is_w' : w = shellCross G y z (shellCross G x y u) := by
        have h1 := (shellCross_spec hG hzx hxy hyz hwC).2.2.1
        have h2 := (shellCross_spec hG hzx hxy hyz hw'C).2.2.1
        have hpi_u' : shellCross G z x (shellCross G y z (shellCross G x y u)) = u := hpi_u
        calc w = shellCross G x z (shellCross G z x w) := h1.symm
          _ = shellCross G x z u := congrArg (shellCross G x z) hw_eq
          _ = shellCross G x z (shellCross G z x (shellCross G y z (shellCross G x y u))) :=
            congrArg (shellCross G x z) hpi_u'.symm
          _ = shellCross G y z (shellCross G x y u) := h2
      have hy_match : shellTriMate G z w = shellCross G x z (shellTriMate G x u) := by
        have hmwC := (shellTriMate_arm hG hzx hxy hyz hwC).1
        have hinv := (shellCross_spec hG hzx hxy hyz hmwC).2.2.1
        rw [← hinv, hmatch2, hw_eq]
      exact (shellFixed_mate_laws_of_no_l23 hG hNoL23 hxy hyz hzx huF hmatch1).2 (hw_is_w' ▸ hy_match)
    -- Map `shellArmF G b c a` and `shellArmF G c a b` into `shellFixed G a b c` (all `3` pairwise disjoint!)
    let F1 := shellArmF G a b c
    let F2 := (shellArmF G b c a).image (shellCross G b a)
    let F3 := (shellArmF G c a b).image (shellCross G c a)
    have hF2_card : F2.card = (shellArmF G b c a).card := Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ h => by
      have hv₁' : v₁ ∈ triShellArm G b a c := triShellArm_swap (G := G) ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).1
      have hv₂' : v₂ ∈ triShellArm G b a c := triShellArm_swap (G := G) ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).1
      have h1 := (shellCross_spec hG hab.symm hca.symm hbc.symm hv₁').2.2.1
      have h2 := (shellCross_spec hG hab.symm hca.symm hbc.symm hv₂').2.2.1
      rw [← h1, ← h2, h]
    have hF3_card : F3.card = (shellArmF G c a b).card := Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ h => by
      have h1 := (shellCross_spec hG hca hab hbc (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).1).2.2.1
      have h2 := (shellCross_spec hG hca hab hbc (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).1).2.2.1
      rw [← h1, ← h2, h]
    have hF1_sub : F1 ⊆ shellFixed G a b c := Finset.filter_subset _ _
    have hF2_sub : F2 ⊆ shellFixed G a b c := fun u hu => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      have hvF := (Finset.mem_filter.mp hv).1
      have hvB := (Finset.mem_filter.mp hvF).1
      have hvB' : v ∈ triShellArm G b a c := triShellArm_swap (G := G) ▸ hvB
      have ⟨huA', _, hinv, _⟩ := shellCross_spec hG hab.symm hca.symm hbc.symm hvB'
      have huA : shellCross G b a v ∈ triShellArm G a b c := triShellArm_swap (G := G) ▸ huA'
      exact (shellCross_maps_fixed hG hab hbc hca huA).2.1.mpr (hinv.symm ▸ hvF)
    have hF3_sub : F3 ⊆ shellFixed G a b c := fun u hu => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      exact (shellCross_maps_fixed hG hca hab hbc (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).2.1.mp
        (Finset.mem_filter.mp hw).1
    have hd13 : Disjoint F1 F3 := hF_disj hab hbc hca
    have hd12 : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu2
      have hvB := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
      have hvB' : v ∈ triShellArm G b a c := triShellArm_swap (G := G) ▸ hvB
      have hinv := (shellCross_spec hG hab.symm hca.symm hbc.symm hvB').2.2.1
      have hm : v ∈ (shellArmF G a b c).image (shellCross G a b) := Finset.mem_image.mpr ⟨_, hu1, hinv⟩
      exact Finset.disjoint_left.mp (hF_disj hbc hca hab) hv hm
    have hd23 : Disjoint F2 F3 := by
      rw [Finset.disjoint_left]; intro u hu2 hu3
      obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp hu2
      obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hu3
      have hvB := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
      have hvB' : v ∈ triShellArm G b a c := triShellArm_swap (G := G) ▸ hvB
      have hinv_v := (shellCross_spec hG hab.symm hca.symm hbc.symm hvB').2.2.1
      have hwF := (Finset.mem_filter.mp hw).1
      have hwC := (Finset.mem_filter.mp hwF).1
      have hpi_w := (Finset.mem_filter.mp hwF).2
      have hw_is_bv : shellCross G b c v = w := by
        have h1 : shellCross G a b (shellCross G c a w) = v := by rw [hw_eq, ← hv_eq, hinv_v]
        have hpi_w' : shellCross G b c (shellCross G a b (shellCross G c a w)) = w := hpi_w
        rw [← h1]; exact hpi_w'
      have hm : w ∈ (shellArmF G b c a).image (shellCross G b c) := Finset.mem_image.mpr ⟨v, hv, hw_is_bv⟩
      exact Finset.disjoint_left.mp (hF_disj hca hab hbc) hw hm
    have hle := Finset.card_le_card (Finset.union_subset (Finset.union_subset hF1_sub hF2_sub) hF3_sub)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12, hF2_card, hF3_card] at hle
    linarith only [hle, hp_eq, hg_sum]
  -- `(p, g) = (0, 0) ⇒ c₀ ≠ 2`
  have h00 : triPrismCount G T = 0 → triIsoG8915Count hG T = 0 → triC4ClassCount G 0 T ≠ 2 := by
    intro hp0 hg0 hc0_2
    obtain ⟨rab, hrab⟩ := hA.2.2.2.2.1
    obtain ⟨rbc, hrbc⟩ := hB.2.2.2.2.1
    obtain ⟨rca, hrca⟩ := hC.2.2.2.2.1
    have hneA := hA.2.2.2.2.2.2.2.2.2.2 (hp_eq ▸ hp0)
    have hneB := hB.2.2.2.2.2.2.2.2.2.2 (hp_B.trans hp0)
    have hneC := hC.2.2.2.2.2.2.2.2.2.2 (hp_C.trans hp0)
    have h1 := hA.2.2.2.2.2.2.2.2.1
    have h2 := hB.2.2.2.2.2.2.2.2.1
    have h3 := hC.2.2.2.2.2.2.2.2.1
    have hfa0 : (shellArmF G a b c).card = 0 := by linarith only [hg_sum, hg0]
    have hfb0 : (shellArmF G b c a).card = 0 := by linarith only [hg_sum, hg0]
    have hfc0 : (shellArmF G c a b).card = 0 := by linarith only [hg_sum, hg0]
    have hma12 : (shellMoved G a b c).card = 12 := by rw [hM_A, hp0]
    have hmb12 : (shellMoved G b c a).card = 12 := by rw [hM_B, hp0]
    have hmc12 : (shellMoved G c a b).card = 12 := by rw [hM_C, hp0]
    have h1' : ((triShellArm G a b c).filter fun u => c4PrismCount G (shellQAB G a b u) = 0).card + 2 * rab = 12 := by
      linarith only [h1, hfa0, hrab, hma12]
    have h2' : ((triShellArm G b c a).filter fun u => c4PrismCount G (shellQAB G b c u) = 0).card + 2 * rbc = 12 := by
      linarith only [h2, hfb0, hrbc, hmb12]
    have h3' : ((triShellArm G c a b).filter fun u => c4PrismCount G (shellQAB G c a u) = 0).card + 2 * rca = 12 := by
      linarith only [h3, hfc0, hrca, hmc12]
    have hsum' : ((triShellArm G a b c).filter fun u => c4PrismCount G (shellQAB G a b u) = 0).card +
        ((triShellArm G b c a).filter fun u => c4PrismCount G (shellQAB G b c u) = 0).card +
        ((triShellArm G c a b).filter fun u => c4PrismCount G (shellQAB G c a u) = 0).card = 2 := by
      linarith only [hc0_sum, hc0_2]
    have hcases := three_even_sum_two_cases h1' h2' h3' hsum'
    rcases hcases with h | h | h
    · exact hneA (hrab.trans h)
    · exact hneB (hrbc.trans h)
    · exact hneC (hrca.trans h)
  -- `(p, g) = (1, 1)` single-element complement disjointness (`shellArmF G x y z = 1 ⇒ shellArmE G y z x ≤ 8`)
  have h11_arm : ∀ {x y z : V}, G.Adj x y → G.Adj y z → G.Adj z x →
      (shellFixed G x y z).card = 1 → (shellArmF G x y z).card = 1 → (shellArmE G y z x).card ≤ 8 := by
    intro x y z hxy hyz hzx hp1 hf1
    obtain ⟨u0, hu0_eq⟩ := Finset.card_eq_one.mp hf1
    have hu0 : u0 ∈ shellArmF G x y z := by rw [hu0_eq]; simp
    obtain ⟨hu0F, hmatch⟩ := Finset.mem_filter.mp hu0
    have hu0A := (Finset.mem_filter.mp hu0F).1
    set v0 := shellCross G x y u0
    set w0 := shellCross G y z v0
    have hv0F := (shellCross_maps_fixed hG hxy hyz hzx hu0A).2.1.mp hu0F
    have hv0B := (Finset.mem_filter.mp hv0F).1
    have hw0F := (shellCross_maps_fixed hG hyz hzx hxy hv0B).2.1.mp hv0F
    have hw0C := (Finset.mem_filter.mp hw0F).1
    -- `shellFixed G y z x = {v0}` and `shellFixed G z x y = {w0}`!
    have hF_y : shellFixed G y z x = {v0} := by
      have h1 : (shellFixed G y z x).card = 1 := by
        rw [← (shell_arm_dual_props hG hNoL23 hxy hyz hzx).2.1, hp1]
      obtain ⟨v', hv'⟩ := Finset.card_eq_one.mp h1
      rw [hv', Finset.mem_singleton] at hv0F
      have hv0_eq : v0 = v' := hv0F
      rw [hv', hv0_eq]
    have hF_z : shellFixed G z x y = {w0} := by
      have h1 : (shellFixed G z x y).card = 1 := by
        rw [← (shell_arm_dual_props hG hNoL23 hyz hzx hxy).2.1,
          ← (shell_arm_dual_props hG hNoL23 hxy hyz hzx).2.1, hp1]
      obtain ⟨w', hw'⟩ := Finset.card_eq_one.mp h1
      rw [hw', Finset.mem_singleton] at hw0F
      have hw0_eq : w0 = w' := hw0F
      rw [hw', hw0_eq]
    -- `v1 := shellTriMate G y v0 ∈ shellMoved G y z x` and `w1 := shellTriMate G z w0 ∈ shellMoved G z x y`,
    -- and `shellCross G y z v1 ≠ w1` by `shellFixed_mate_laws_of_no_l23`!
    set v1 := shellTriMate G y v0
    set w1 := shellTriMate G z w0
    have hv1B := (shellTriMate_arm hG hyz hzx hxy hv0B).1
    have hv1_notF : v1 ∉ shellFixed G y z x := fun h => by
      rw [hF_y, Finset.mem_singleton] at h
      exact (shellTriMate_arm hG hyz hzx hxy hv0B).2.1 h
    have hv1N : v1 ∈ shellMoved G y z x := Finset.mem_filter.mpr ⟨hv1B, fun h => hv1_notF (Finset.mem_filter.mpr ⟨hv1B, h⟩)⟩
    have hw1C := (shellTriMate_arm hG hzx hxy hyz hw0C).1
    have hw1_notF : w1 ∉ shellFixed G z x y := fun h => by
      rw [hF_z, Finset.mem_singleton] at h
      exact (shellTriMate_arm hG hzx hxy hyz hw0C).2.1 h
    have hw1N : w1 ∈ shellMoved G z x y := Finset.mem_filter.mpr ⟨hw1C, fun h => hw1_notF (Finset.mem_filter.mpr ⟨hw1C, h⟩)⟩
    set v2 := shellCross G z y w1
    have hw1C' : w1 ∈ triShellArm G z y x := triShellArm_swap (G := G) ▸ hw1C
    have ⟨hv2B', _, hinv_v2, _⟩ := shellCross_spec hG hyz.symm hxy.symm hzx.symm hw1C'
    have hv2B : v2 ∈ triShellArm G y z x := triShellArm_swap (G := G) ▸ hv2B'
    have hv2N : v2 ∈ shellMoved G y z x := (shellCross_maps_fixed hG hyz hzx hxy hv2B).2.2.mpr (hinv_v2.symm ▸ hw1N)
    have hv1_ne_v2 : v1 ≠ v2 := by
      intro heq
      have hw1_eq : w1 = shellCross G y z v1 := by rw [heq, hinv_v2]
      -- `v1 = shellCross G x y (shellTriMate G x u0)` (by `hmatch`), so `w1` has `3` neighbors `{z, w0, v1}` in `H`!
      obtain ⟨eH⟩ := g8915_of_shell_arm_mate hG hxy hyz hzx hu0F hmatch
      have hle2 := (conway99_g8915_unique_profile_of_no_local_l23 hG eH fun t _ hL => hNoL23 _ hL).1
      set H : Finset V := {z, w0, shellTriMate G x u0, x, u0, shellCross G x y (shellTriMate G x u0), y, v0}
      have hw1_notH : w1 ∉ H := by
        intro hm
        have hdBC := triShellArm_disjoint hG hyz hzx hxy
        have hdCA := triShellArm_disjoint hG hzx hxy hyz
        have hTC := tri_disjoint_triShellArm hG hzx hxy hyz
        have hyA := (shellTriMate_arm hG hxy hyz hzx hu0A).1
        have hv1B' := (shellCross_spec hG hxy hyz hzx hyA).1
        simp only [H, Finset.mem_insert, Finset.mem_singleton] at hm
        have hw1C' : w1 ∈ triShellArm G z x y := hw1C
        rcases hm with h | h | h | h | h | h | h | h
        · exact Finset.disjoint_left.mp hTC (by simp) (h ▸ hw1C')
        · exact (shellTriMate_arm hG hzx hxy hyz hw0C).2.1 h
        · exact Finset.disjoint_left.mp hdCA (h ▸ hw1C') hyA
        · exact Finset.disjoint_left.mp hTC (by simp) (h ▸ hw1C')
        · exact Finset.disjoint_left.mp hdCA (h ▸ hw1C') hu0A
        · exact Finset.disjoint_right.mp hdBC (h ▸ hw1C') hv1B'
        · exact Finset.disjoint_left.mp hTC (by simp) (h ▸ hw1C')
        · exact Finset.disjoint_right.mp hdBC (by change v0 ∈ triShellArm G z x y; rw [← h]; exact hw1C') hv0B
      have hzw0 : G.Adj z w0 := (SimpleGraph.mem_neighborFinset G _ _).mp
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw0C))
      have hzw1 : G.Adj z w1 := (shellTriMate_spec hG hzw0).1
      have hw0w1 : G.Adj w0 w1 := (shellTriMate_spec hG hzw0).2.1
      have hv1w1 : G.Adj v1 w1 := hw1_eq ▸ (shellCross_spec hG hyz hzx hxy hv1B).2.1
      have hsub3 : ({z, w0, v1} : Finset V) ⊆ G.neighborFinset w1 ∩ H := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hzw1.symm, by simp [H]⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hw0w1.symm, by simp [H]⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hv1w1.symm, by
            show v1 ∈ H; rw [show v1 = shellCross G x y (shellTriMate G x u0) from hmatch.symm]; simp [H]⟩
      have hzv1 : z ≠ v1 := (triShellArm_not_adj_other hG hyz hzx hxy hv1B).2.2.2.1.symm
      have hw0v1 : w0 ≠ v1 := fun h => Finset.disjoint_right.mp (triShellArm_disjoint hG hyz hzx hxy) hw0C (by change w0 ∈ triShellArm G y z x; rw [h]; exact hv1B)
      have hc3 : ({z, w0, v1} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hw0v1]; simp [hzw0.ne, hzv1]
      linarith only [hle2 w1 hw1_notH, Finset.card_le_card hsub3, hc3]
    -- `shellArmE G y z x ⊆ (shellMoved G y z x).erase v1 |>.erase v2` (card `11 - 2 = 9`), and `2 ∣ card`, so `≤ 8`!
    have hsub9 : shellArmE G y z x ⊆ ((shellMoved G y z x).erase v1).erase v2 := by
      intro v hv
      obtain ⟨hvN, hmv, hmvN⟩ := Finset.mem_filter.mp hv
      have hne1 : v ≠ v1 := by
        intro rfl
        have hinv := (shellTriMate_arm hG hyz hzx hxy hv0B).2.2.1
        have : v0 ∈ shellMoved G y z x := by
          change shellCross G x y u0 ∈ shellMoved G y z x
          rw [← hinv]; exact hmvN
        exact (Finset.mem_filter.mp this).2 (Finset.mem_filter.mp hv0F).2
      have hne2 : v ≠ v2 := by
        intro rfl
        have hmv_w : shellCross G y z (shellTriMate G y v2) = w0 := by
          rw [hmv, hinv_v2]; exact (shellTriMate_arm hG hzx hxy hyz hw0C).2.2.1
        have hmvN_z := (shellCross_maps_fixed hG hyz hzx hxy (Finset.mem_filter.mp hmvN).1).2.2.mp hmvN
        rw [hmv_w] at hmvN_z
        exact (Finset.mem_filter.mp hmvN_z).2 (Finset.mem_filter.mp hw0F).2
      exact Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hvN⟩⟩
    have hM11 : (shellMoved G y z x).card = 11 := by
      have h1 := (shell_arm_dual_props hG hNoL23 hyz hzx hxy).1
      have h2 := (shell_arm_dual_props hG hNoL23 hxy hyz hzx).2.1
      linarith only [h1, h2, hp1]
    have hcard9 : (((shellMoved G y z x).erase v1).erase v2).card = 9 := by
      have hv2_er : v2 ∈ (shellMoved G y z x).erase v1 := Finset.mem_erase.mpr ⟨hv1_ne_v2.symm, hv2N⟩
      rw [Finset.card_erase_of_mem hv2_er, Finset.card_erase_of_mem hv1N, hM11]
    have hle9 : (shellArmE G y z x).card ≤ 9 := (Finset.card_le_card hsub9).trans (le_of_eq hcard9)
    obtain ⟨r, hr⟩ := (shell_arm_dual_props hG hNoL23 hyz hzx hxy).2.2.2.2.1
    exact even_le_nine_le_eight hle9 hr
  -- Extract halves `qa, qb, qc` and `rab, rbc, rca` and apply `z_dual_arith`!
  obtain ⟨qa, hqa⟩ := hA.2.2.2.1
  obtain ⟨qb, hqb⟩ := hB.2.2.2.1
  obtain ⟨qc, hqc⟩ := hC.2.2.2.1
  obtain ⟨rab, hrab⟩ := hA.2.2.2.2.1
  obtain ⟨rbc, hrbc⟩ := hB.2.2.2.2.1
  obtain ⟨rca, hrca⟩ := hC.2.2.2.2.1
  have hZ_iff : T ∈ zeroShellTriFinset hG ↔ triIsoG8915Count hG T = 0 ∧ triC4ClassCount G 0 T = 0 := by
    simp [zeroShellTriFinset, hT]
  have hite : (if T ∈ zeroShellTriFinset hG then 6 * (36 - 3 * triPrismCount G T) else 0) =
      (if triIsoG8915Count hG T = 0 ∧ triC4ClassCount G 0 T = 0 then 6 * (36 - 3 * triPrismCount G T) else 0) := by
    by_cases h : T ∈ zeroShellTriFinset hG
    · rw [ite_eq_left h, ite_eq_left (hZ_iff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hZ_iff.mpr h'))]
  rw [hite, hK_sum]
  have hrab1 : rab ≤ qa := by have := hA.2.2.2.2.2.1; linarith only [this, hrab, hqa]
  have hrab2 : rab ≤ qb := by have := hA.2.2.2.2.2.2.1; linarith only [this, hrab, hqb]
  have hrbc1 : rbc ≤ qb := by have := hB.2.2.2.2.2.1; linarith only [this, hrbc, hqb]
  have hrbc2 : rbc ≤ qc := by have := hB.2.2.2.2.2.2.1; linarith only [this, hrbc, hqc]
  have hrca1 : rca ≤ qc := by have := hC.2.2.2.2.2.1; linarith only [this, hrca, hqc]
  have hrca2 : rca ≤ qa := by have := hC.2.2.2.2.2.2.1; linarith only [this, hrca, hqa]
  have hRQ : rab + rbc + rca ≤ qa + qb + qc := by
    linarith only [hrab1, hrab2, hrbc1, hrbc2, hrca1, hrca2]
  have hQ_ub : 2 * (qa + qb + qc) + 3 * triPrismCount G T + 2 * triIsoG8915Count hG T ≤ 36 := by
    have h1 := hA.2.2.2.2.2.2.2.1
    have h2 := hB.2.2.2.2.2.2.2.1
    have h3 := hC.2.2.2.2.2.2.2.1
    have hM3 : 3 * (12 - triPrismCount G T) + 3 * triPrismCount G T = 36 := by
      rw [← mul_add, Nat.sub_add_cancel hp12]
    linarith only [h1, h2, h3, hqa, hqb, hqc, hM_A, hM_B, hM_C, hg_sum, hM3]
  have hK_eq : ((shellArmK G a b c).card + (shellArmK G b c a).card + (shellArmK G c a b).card) + 36 =
      2 * (qa + qb + qc) + 6 * triPrismCount G T := by
    have h1 := hA.2.2.1; have h2 := hB.2.2.1; have h3 := hC.2.2.1
    linarith only [h1, h2, h3, hqa, hqb, hqc, hp_eq, hp_B, hp_C]
  have hc0_eq : triC4ClassCount G 0 T + triIsoG8915Count hG T + 2 * (rab + rbc + rca) =
      3 * (12 - triPrismCount G T) := by
    have h1 := hA.2.2.2.2.2.2.2.2.1
    have h2 := hB.2.2.2.2.2.2.2.2.1
    have h3 := hC.2.2.2.2.2.2.2.2.1
    linarith only [h1, h2, h3, hc0_sum, hg_sum, hrab, hrbc, hrca, hM_A, hM_B, hM_C]
  have h3div : rab + rbc + rca = qa + qb + qc → ∃ q : ℕ, qa + qb + qc = 3 * q := fun heq =>
    ⟨qa, by linarith only [heq, hrab1, hrab2, hrbc1, hrbc2, hrca1, hrca2]⟩
  have h11 : triPrismCount G T = 1 → triIsoG8915Count hG T = 1 → rab + rbc + rca ≤ 14 := by
    intro hp1 hg1
    have hM_A11 : (shellMoved G a b c).card = 11 := by rw [hM_A, hp1]
    have hM_B11 : (shellMoved G b c a).card = 11 := by rw [hM_B, hp1]
    have hM_C11 : (shellMoved G c a b).card = 11 := by rw [hM_C, hp1]
    have hqa5 : qa ≤ 5 := two_mul_le_eleven (by
      have := hA.2.2.2.2.2.2.2.1; linarith only [this, hqa, hM_A11])
    have hqb5 : qb ≤ 5 := two_mul_le_eleven (by
      have := hB.2.2.2.2.2.2.2.1; linarith only [this, hqb, hM_B11])
    have hqc5 : qc ≤ 5 := two_mul_le_eleven (by
      have := hC.2.2.2.2.2.2.2.1; linarith only [this, hqc, hM_C11])
    have hcase : (shellArmF G a b c).card = 1 ∨ (shellArmF G b c a).card = 1 ∨ (shellArmF G c a b).card = 1 :=
      sum3_eq_one_cases (by rw [← hg_sum, hg1])
    rcases hcase with hf1 | hf1 | hf1
    · have hle8 := h11_arm hab hbc hca (hp_eq ▸ hp1) hf1
      linarith only [hle8, hrbc, hrab1, hrca1, hqa5, hqc5]
    · have hle8 := h11_arm hbc hca hab (hp_B.trans hp1) hf1
      linarith only [hle8, hrca, hrab1, hrbc1, hqa5, hqb5]
    · have hle8 := h11_arm hca hab hbc (hp_C.trans hp1) hf1
      linarith only [hle8, hrab, hrbc1, hrca1, hqb5, hqc5]
  exact z_dual_arith hp12 hp11 hg_le_p hRQ hQ_ub hK_eq hc0_eq hcut11 h3div h00 h11

/-- **Theorem 5 (`conway99_g8915_le_337_of_no_l23`):**
In **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)` with `#L₂(3) = 0` (**zero symmetry, zero FP**),
combining `conway99_tshell_z_cross_edge_coupling` with `conway99_tshell_z_coupled_per_triangle_dual`
yields **`523 * inducedSubgraphCount G g8915 ≤ 176,715`** and hence
**`inducedSubgraphCount G g8915 ≤ 337`**! -/
theorem conway99_g8915_le_337_of_no_l23 (hG : IsConway99 G)
    (hNoL23 : ∀ M : Finset V, ¬ IsInducedL23 G M) :
    523 * inducedSubgraphCount G g8915 ≤ 176715 ∧
    inducedSubgraphCount G g8915 ≤ 337 := by
  classical
  have hG0_eq : (isoG8915Finset G).card = inducedSubgraphCount G g8915 :=
    ((conway99_prism_g8915_pareto_cut hG).2.2.2.2 hNoL23).2.1
  have hL0 : (l23Finset G).card = 0 :=
    ((conway99_prism_g8915_pareto_cut hG).2.2.2.2 hNoL23).1
  obtain ⟨hTri231, _, _, _, _, hc2_9L, _⟩ := conway99_c4_partition_and_prism_counts hG
  obtain ⟨_, _, hsum_g, hsum_cm, hsum_8316⟩ := conway99_triangle_edge_c4_double_count hG
  have hsum_dual :
      ∑ T ∈ trianglesFinset G, (216 + 614 * triIsoG8915Count hG T + 6 * triFixedInternalCap G T) ≤
      ∑ T ∈ trianglesFinset G, (91 * (6 * triPrismCount G T + triC4ClassCount G 0 T) +
        (if T ∈ zeroShellTriFinset hG then 6 * (36 - 3 * triPrismCount G T) else 0)) :=
    Finset.sum_le_sum fun T hT => conway99_tshell_z_coupled_per_triangle_dual hG hNoL23 hT
  have hZ_sub : zeroShellTriFinset hG ⊆ trianglesFinset G := Finset.filter_subset _ _
  have hZ_sum : ∑ T ∈ trianglesFinset G,
      (if T ∈ zeroShellTriFinset hG then 6 * (36 - 3 * triPrismCount G T) else 0) =
      3 * ∑ T ∈ zeroShellTriFinset hG, 2 * (36 - 3 * triPrismCount G T) := by
    rw [← Finset.sum_filter,
      show (trianglesFinset G).filter (fun T => T ∈ zeroShellTriFinset hG) = zeroShellTriFinset hG by
        ext T; simp only [Finset.mem_filter]; exact ⟨And.right, fun h => ⟨hZ_sub h, h⟩⟩,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by ring
  have hcap_sum : ∑ T ∈ trianglesFinset G, 6 * triFixedInternalCap G T =
      3 * ∑ T ∈ trianglesFinset G, 2 * triFixedInternalCap G T := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by ring
  have h91 : ∑ T ∈ trianglesFinset G, 91 * (6 * triPrismCount G T + triC4ClassCount G 0 T) =
      91 * ∑ T ∈ trianglesFinset G, (6 * triPrismCount G T + triC4ClassCount G 0 T) :=
    (Finset.mul_sum ..).symm
  have h614 : ∑ T ∈ trianglesFinset G, 614 * triIsoG8915Count hG T =
      614 * ∑ T ∈ trianglesFinset G, triIsoG8915Count hG T :=
    (Finset.mul_sum ..).symm
  have hcoupling := conway99_tshell_z_cross_edge_coupling hG hNoL23
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hTri231,
    h614, hsum_g, hcap_sum,
    Finset.sum_add_distrib, h91, hsum_8316, hZ_sum] at hsum_dual
  have hc2_eq : ∑ T ∈ trianglesFinset G, triC4ClassCount G 2 T = 4 * inducedSubgraphCount G g8915 := by
    rw [hsum_cm 2, hc2_9L, hL0, hG0_eq]; ring
  rw [hc2_eq, hG0_eq] at hsum_dual
  have h523 : 523 * inducedSubgraphCount G g8915 ≤ 176715 := by
    linarith only [hsum_dual, hcoupling]
  exact ⟨h523, by omega⟩

end G8915Le337

end Graphs.Conway99
