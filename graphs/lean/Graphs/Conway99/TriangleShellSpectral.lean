import Graphs.Conway99.G8915SpectralKernel
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Universal Pure-`ℤ` Triangle-Shell Spectral Theorem (`V5-9`)

For **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)` (**zero symmetry, zero `#L₂(3) = 0`
assumption, zero floating point, zero `ℝ`, zero `native_decide`, zero `sorry`, strictly standard
axioms `[propext, Classical.choice, Quot.sound]`**) and **ANY** triangle `T = {a, b, c}` in `G`,
let `A = N(a) \ {b, c}`, `B = N(b) \ {c, a}`, `C = N(c) \ {a, b}` be the three `12`-vertex arms,
`S₃₆ = A ⊔ B ⊔ C = N(T) \ T`, and `N[T] = T ⊔ S₃₆` (`39` vertices).

This module formalizes the complete pure-`ℤ` local and global spectral theory of `N[T]` (`V5-9`):

1. **`3`-Regularity & Component Arm Equipartition (`conway99_tshell_3reg_and_component_arms`):**
   Every vertex of `S₃₆` has exact `1` neighbor in `A`, `1` in `B`, and `1` in `C`, so
   `A₃₆ = G[S₃₆]` is `3`-regular. Consequently, every `A₃₆`-closed subset `K ⊆ S₃₆` (and in
   particular every connected component of `G.induce S₃₆`) satisfies
   `|K ∩ A| = |K ∩ B| = |K ∩ C| = s_K`, `|K| = 3 s_K`, and `2 ∣ s_K`.
2. **Exact Pure-`ℤ` `W₆ ⊕ W₃₃` Sum-of-Squares & Universal `M_±|_{39} ⪰ 0`
   (`conway99_tshell_mminus_mplus_sos_psd`):**
   For any `x : V → ℤ`, setting `U = x_a + x_b + x_c`, `S_A = ∑_{u ∈ A} x_u`, `S_B = ∑_{u ∈ B} x_u`,
   `S_C = ∑_{u ∈ C} x_u`, `Vsum = S_A + S_B + S_C`, `S = U + Vsum`, and centered scaled arm
   residuals `z_u = 12 x_u - S_{arm(u)}` on `S₃₆`:
   - `288 · Q₋(x|_{N[T]}) = 288 (2 U - Vsum)² + 216 ∑_{cyc} (4 (x_a - x_b) - (S_A - S_B))² + 9 ∑_{u ~ v in S₃₆} (z_u - z_v)² ≥ 0`,
   - `288 · Q₊(x|_{N[T]}) = 40 (12 U + Vsum)² + 352 ∑_{cyc} (3 (x_a - x_b) + (S_A - S_B))² + 22 ∑_{u ∈ S₃₆} z_u² + 11 ∑_{u ~ v in S₃₆} (z_u + z_v)² ≥ 0`.
3. **Explicit Pure-`ℤ` Global Kernel Vectors & Outside Arm Balance
   (`conway99_tshell_nullvectors_and_arm_balance`):**
   Lifting `v_{a,b} = 3(e_a - e_b) + 1_A - 1_B`, `v_{a,c} = 3(e_a - e_c) + 1_A - 1_C`,
   `u_T = 6 · 1_T + 1_{S₃₆}`, and the `M₊` nullvector `p_A = -3 e_a + e_b + e_c + 1_A` globally
   via `conway99_mminus_psd_and_kernel_lift_int` / `conway99_mplus_psd_and_kernel_lift_int`
   yields `|N(v) ∩ A| = |N(v) ∩ B| = |N(v) ∩ C| = 2` and `|N(v) ∩ S₃₆| = 6` for every `v ∉ N[T]`.
4. **Universal Component-Balance Theorem (`conway99_tshell_component_balance`,
   `conway99_tshell_connectedComponent_balance`):**
   For every `A₃₆`-closed subset (in particular, every connected component) `K ⊆ S₃₆`, the
   pure-`ℤ` vector `w_K = s_K · 1_{S₃₆} - 12 · 1_K` is a global `λ = 3` eigenvector of `G`,
   forcing **`2 · |N(v) ∩ K| = s_K`** and **`6 · |N(v) ∩ K| = |K|`** for EVERY outside vertex
   `v ∈ V \ N[T]`!
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Triangle-Shell Sets, Canonical Maps, and `3`-Regularity -/

section TriShellSets

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The `12`-vertex outer arm `A = N(a) \ {b, c}` attached to vertex `a` of triangle `{a, b, c}`. -/
def triShellArm (a b c : V) : Finset V :=
  ((G.neighborFinset a).erase b).erase c

/-- The `36`-vertex outer triangle shell `S₃₆ = N(T) \ T = A ⊔ B ⊔ C`. -/
def triShell36 (a b c : V) : Finset V :=
  triShellArm G a b c ∪ triShellArm G b c a ∪ triShellArm G c a b

/-- The `39`-vertex closed triangle neighborhood `N[T] = {a, b, c} ⊔ S₃₆`. -/
def triShellClosed (a b c : V) : Finset V :=
  ({a, b, c} : Finset V) ∪ triShell36 G a b c

/-- Predicate: `K ⊆ S₃₆` is closed under adjacency inside `A₃₆ = G[S₃₆]` (i.e. a union of
connected components of `A₃₆`). -/
def IsShellClosed (a b c : V) (K : Finset V) : Prop :=
  K ⊆ triShell36 G a b c ∧
    ∀ u ∈ K, ∀ v ∈ triShell36 G a b c, G.Adj u v → v ∈ K

/-- Vertex set `Finset V` of a connected component `comp` of `G.induce (triShell36 G a b c)`. -/
noncomputable def shellCompVerts (a b c : V)
    (comp : (G.induce (triShell36 G a b c : Set V)).ConnectedComponent) : Finset V := by
  classical
  exact (triShell36 G a b c).filter fun v =>
    ∃ hv : v ∈ triShell36 G a b c,
      (G.induce (triShell36 G a b c : Set V)).connectedComponentMk ⟨v, hv⟩ = comp

/-- Unique triangle mate of an adjacent pair `(u, v)` (`λ = 1`), falling back to `u` if not
unique. -/
noncomputable def shellTriMate (u v : V) : V := by
  classical
  exact if h : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty then h.choose else u

/-- Unique common neighbor of `u` and `b` other than `a` (`μ = 2`), defining the arm bijection
`A → B` around triangle `{a, b, c}`. -/
noncomputable def shellCross (a b u : V) : V := by
  classical
  exact if h : ((G.neighborFinset u ∩ G.neighborFinset b).erase a).Nonempty then h.choose else u

/-- Triangle-shell `S₁₂` holonomy `π = φ_{ca} ∘ φ_{bc} ∘ φ_{ab}` acting on arm `A`. -/
noncomputable def shellHolonomy (a b c u : V) : V :=
  shellCross G c a (shellCross G b c (shellCross G a b u))

/-- Fixed-point subset `F = {u ∈ A : π(u) = u}` of the triangle-shell holonomy (`|F| = p_T`). -/
noncomputable def shellFixed (a b c : V) : Finset V := by
  classical
  exact (triShellArm G a b c).filter fun u => shellHolonomy G a b c u = u

/-- Moved subset `N = {u ∈ A : π(u) ≠ u}` of the triangle-shell holonomy (`|N| = 12 - p_T`). -/
noncomputable def shellMoved (a b c : V) : Finset V := by
  classical
  exact (triShellArm G a b c).filter fun u => shellHolonomy G a b c u ≠ u

/-- Pure-`ℤ` arm-difference vector `v_{a,b} = 3(e_a - e_b) + 1_A - 1_B`. -/
def tshellArmDiffVec (a b c : V) (w : V) : ℤ :=
  (if w = a then 3 else 0) - (if w = b then 3 else 0) +
  (if w ∈ triShellArm G a b c then 1 else 0) - (if w ∈ triShellArm G b c a then 1 else 0)

/-- Pure-`ℤ` `M₋` triangle-shell nullvector `u_T = 6 · 1_T + 1_{S₃₆}` (sum `54`). -/
def tshellSumVec (a b c : V) (w : V) : ℤ :=
  (if w ∈ ({a, b, c} : Finset V) then 6 else 0) +
  (if w ∈ triShell36 G a b c then 1 else 0)

/-- Pure-`ℤ` `M₊` triangle-shell arm nullvector `p_A = -3 e_a + e_b + e_c + 1_A` (sum `11`). -/
def tshellMPlusArmVec (a b c : V) (w : V) : ℤ :=
  (if w = a then -3 else 0) + (if w = b then 1 else 0) + (if w = c then 1 else 0) +
  (if w ∈ triShellArm G a b c then 1 else 0)

/-- Pure-`ℤ` component nullvector `w_K = s_K · 1_{S₃₆} - 12 · 1_K` (zero sum, `λ = 3`). -/
def tshellCompVec (a b c : V) (K : Finset V) (w : V) : ℤ :=
  (if w ∈ triShell36 G a b c then ((K ∩ triShellArm G a b c).card : ℤ) else 0) -
  (if w ∈ K then 12 else 0)

end TriShellSets

section TriShellStructure

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

lemma triShellArm_swap {a b c : V} :
    triShellArm G a c b = triShellArm G a b c := by
  ext u
  simp only [triShellArm, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  tauto

lemma triShell36_rot {a b c : V} :
    triShell36 G b c a = triShell36 G a b c := by
  ext u
  simp only [triShell36, Finset.mem_union]
  tauto

lemma triShellClosed_rot {a b c : V} :
    triShellClosed G b c a = triShellClosed G a b c := by
  ext u
  simp only [triShellClosed, triShell36, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma triShell36_swap {a b c : V} :
    triShell36 G a c b = triShell36 G a b c := by
  ext u
  simp only [triShell36, triShellArm_swap, Finset.mem_union]
  tauto

lemma triShellClosed_swap {a b c : V} :
    triShellClosed G a c b = triShellClosed G a b c := by
  ext u
  simp only [triShellClosed, triShell36_swap, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

lemma tri_adj_cn_eq (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    G.neighborFinset a ∩ G.neighborFinset b = {c} := by
  have hc : c ∈ G.neighborFinset a ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hca.symm,
      (SimpleGraph.mem_neighborFinset G _ _).mpr hbc⟩
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hc, fun x hx => by
    have hcard : (G.neighborFinset a ∩ G.neighborFinset b).card = 1 := hG.srg.adj_common hab
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
    rw [hy, Finset.mem_singleton] at hc hx
    exact hx.trans hc.symm⟩

lemma triShellArm_card (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (triShellArm G a b c).card = 12 := by
  have hne : c ≠ b := hbc.ne.symm
  have hb : b ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G _ _).mpr hab
  have hc : c ∈ (G.neighborFinset a).erase b :=
    Finset.mem_erase.mpr ⟨hne, (SimpleGraph.mem_neighborFinset G _ _).mpr hca.symm⟩
  unfold triShellArm
  rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb, hG.srg.deg a]

lemma triShellArm_not_adj_other (hG : IsConway99 G) {a b c u : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hu : u ∈ triShellArm G a b c) :
    ¬ G.Adj u b ∧ ¬ G.Adj u c ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c := by
  simp only [triShellArm, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
  obtain ⟨huc, hub, hau⟩ := hu
  have hua : u ≠ a := hau.ne.symm
  have hnb : ¬ G.Adj u b := by
    intro h
    have hm : u ∈ G.neighborFinset a ∩ G.neighborFinset b :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hau,
        (SimpleGraph.mem_neighborFinset G _ _).mpr h.symm⟩
    rw [tri_adj_cn_eq hG hab hbc hca, Finset.mem_singleton] at hm
    exact huc hm
  have hnc : ¬ G.Adj u c := by
    intro h
    have hm : u ∈ G.neighborFinset c ∩ G.neighborFinset a :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h.symm,
        (SimpleGraph.mem_neighborFinset G _ _).mpr hau⟩
    rw [tri_adj_cn_eq hG hca hab hbc, Finset.mem_singleton] at hm
    exact hub hm
  exact ⟨hnb, hnc, hua, hub, huc⟩

lemma triShellArm_disjoint (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    Disjoint (triShellArm G a b c) (triShellArm G b c a) := by
  rw [Finset.disjoint_left]
  intro u huA huB
  have hnb := (triShellArm_not_adj_other hG hab hbc hca huA).1
  simp only [triShellArm, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at huB
  exact hnb huB.2.2.symm

lemma tri_disjoint_triShellArm (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    Disjoint ({a, b, c} : Finset V) (triShellArm G a b c) := by
  rw [Finset.disjoint_left]
  intro u huT huA
  have ⟨_, _, hua, hub, huc⟩ := triShellArm_not_adj_other hG hab hbc hca huA
  simp only [Finset.mem_insert, Finset.mem_singleton] at huT
  rcases huT with rfl | rfl | rfl
  · exact hua rfl
  · exact hub rfl
  · exact huc rfl

lemma tri_disjoint_triShell36 (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    Disjoint ({a, b, c} : Finset V) (triShell36 G a b c) := by
  have hT_eq1 : ({a, b, c} : Finset V) = {b, c, a} := by ext x; simp; tauto
  have hT_eq2 : ({a, b, c} : Finset V) = {c, a, b} := by ext x; simp; tauto
  refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
    ⟨tri_disjoint_triShellArm hG hab hbc hca, ?_⟩, ?_⟩
  · rw [hT_eq1]; exact tri_disjoint_triShellArm hG hbc hca hab
  · rw [hT_eq2]; exact tri_disjoint_triShellArm hG hca hab hbc

lemma triShell36_card (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (triShell36 G a b c).card = 36 := by
  have hdAB := triShellArm_disjoint hG hab hbc hca
  have hdBC := triShellArm_disjoint hG hbc hca hab
  have hdCA := triShellArm_disjoint hG hca hab hbc
  unfold triShell36
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdCA.symm, hdBC⟩),
    Finset.card_union_of_disjoint hdAB,
    triShellArm_card hG hab hbc hca, triShellArm_card hG hbc hca hab,
    triShellArm_card hG hca hab hbc]

lemma triShellClosed_card (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (triShellClosed G a b c).card = 39 := by
  have hT3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
    simp [hab.ne, hca.ne.symm]
  unfold triShellClosed
  rw [Finset.card_union_of_disjoint (tri_disjoint_triShell36 hG hab hbc hca),
    hT3, triShell36_card hG hab hbc hca]

lemma shellTriMate_spec (hG : IsConway99 G) {u v : V} (huv : G.Adj u v) :
    G.Adj u (shellTriMate G u v) ∧ G.Adj v (shellTriMate G u v) ∧
    G.neighborFinset u ∩ G.neighborFinset v = {shellTriMate G u v} := by
  have hcard : (G.neighborFinset u ∩ G.neighborFinset v).card = 1 := hG.srg.adj_common huv
  have hne : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty := Finset.card_pos.mp (by omega)
  have hmem : shellTriMate G u v ∈ G.neighborFinset u ∩ G.neighborFinset v := by
    unfold shellTriMate; simp only [hne, ↓reduceDIte]; exact hne.choose_spec
  have heq : G.neighborFinset u ∩ G.neighborFinset v = {shellTriMate G u v} := by
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
    rw [hy, Finset.mem_singleton] at hmem
    rw [hy, hmem]
  obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hmem
  exact ⟨(SimpleGraph.mem_neighborFinset G _ _).mp h1,
    (SimpleGraph.mem_neighborFinset G _ _).mp h2, heq⟩

lemma shellTriMate_eq_of_adj (hG : IsConway99 G) {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    w = shellTriMate G u v := by
  have hmem : w ∈ G.neighborFinset u ∩ G.neighborFinset v :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr huw,
      (SimpleGraph.mem_neighborFinset G _ _).mpr hvw⟩
  rw [(shellTriMate_spec hG huv).2.2, Finset.mem_singleton] at hmem
  exact hmem

lemma shellTriMate_arm (hG : IsConway99 G) {a b c u : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hu : u ∈ triShellArm G a b c) :
    shellTriMate G a u ∈ triShellArm G a b c ∧
    shellTriMate G a u ≠ u ∧
    shellTriMate G a (shellTriMate G a u) = u ∧
    G.neighborFinset u ∩ triShellArm G a b c = {shellTriMate G a u} := by
  have hau : G.Adj a u := (SimpleGraph.mem_neighborFinset G _ _).mp
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
  have ⟨hnb, hnc, _, _, _⟩ := triShellArm_not_adj_other hG hab hbc hca hu
  obtain ⟨ham, hum, _⟩ := shellTriMate_spec hG hau
  set m := shellTriMate G a u
  have hmb : m ≠ b := fun h => hnb (h ▸ hum)
  have hmc : m ≠ c := fun h => hnc (h ▸ hum)
  have hmA : m ∈ triShellArm G a b c :=
    Finset.mem_erase.mpr ⟨hmc, Finset.mem_erase.mpr ⟨hmb,
      (SimpleGraph.mem_neighborFinset G _ _).mpr ham⟩⟩
  have hmu : m ≠ u := hum.ne.symm
  have hinv : shellTriMate G a m = u := (shellTriMate_eq_of_adj hG ham hau hum.symm).symm
  have hinter : G.neighborFinset u ∩ triShellArm G a b c = {m} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hum, hmA⟩,
      fun x hx => ?_⟩
    obtain ⟨hux, hxA⟩ := Finset.mem_inter.mp hx
    have hax : G.Adj a x := (SimpleGraph.mem_neighborFinset G _ _).mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxA))
    exact shellTriMate_eq_of_adj hG hau hax ((SimpleGraph.mem_neighborFinset G _ _).mp hux)
  exact ⟨hmA, hmu, hinv, hinter⟩

lemma shellCross_spec (hG : IsConway99 G) {a b c u : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hu : u ∈ triShellArm G a b c) :
    shellCross G a b u ∈ triShellArm G b c a ∧
    G.Adj u (shellCross G a b u) ∧
    shellCross G b a (shellCross G a b u) = u ∧
    G.neighborFinset u ∩ triShellArm G b c a = {shellCross G a b u} := by
  have hau : G.Adj a u := (SimpleGraph.mem_neighborFinset G _ _).mp
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
  have ⟨hnb, hnc, _, hub, _⟩ := triShellArm_not_adj_other hG hab hbc hca hu
  have ha_cn : a ∈ G.neighborFinset u ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hau.symm,
      (SimpleGraph.mem_neighborFinset G _ _).mpr hab.symm⟩
  have hcard1 : ((G.neighborFinset u ∩ G.neighborFinset b).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha_cn, hG.srg.nonadj_common hub hnb]
  have hne : ((G.neighborFinset u ∩ G.neighborFinset b).erase a).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hmem : shellCross G a b u ∈ (G.neighborFinset u ∩ G.neighborFinset b).erase a := by
    unfold shellCross; simp only [hne, ↓reduceDIte]; exact hne.choose_spec
  set v := shellCross G a b u
  have heq : (G.neighborFinset u ∩ G.neighborFinset b).erase a = {v} := by
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
    rw [hy, Finset.mem_singleton] at hmem
    rw [hy, hmem]
  obtain ⟨hva, hv_cn⟩ := Finset.mem_erase.mp hmem
  obtain ⟨huv, hbv⟩ := Finset.mem_inter.mp hv_cn
  have huv' : G.Adj u v := (SimpleGraph.mem_neighborFinset G _ _).mp huv
  have hbv' : G.Adj b v := (SimpleGraph.mem_neighborFinset G _ _).mp hbv
  have hvc : v ≠ c := fun h => hnc (h ▸ huv')
  have hvB : v ∈ triShellArm G b c a :=
    Finset.mem_erase.mpr ⟨hva, Finset.mem_erase.mpr ⟨hvc,
      (SimpleGraph.mem_neighborFinset G _ _).mpr hbv'⟩⟩
  have hv_na : ¬ G.Adj v a := (triShellArm_not_adj_other hG hbc hca hab hvB).2.1
  have hv_nea : v ≠ a := hva
  have hb_cn : b ∈ G.neighborFinset v ∩ G.neighborFinset a :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hbv'.symm,
      (SimpleGraph.mem_neighborFinset G _ _).mpr hab⟩
  have hcard1' : ((G.neighborFinset v ∩ G.neighborFinset a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb_cn, hG.srg.nonadj_common hv_nea hv_na]
  have hne' : ((G.neighborFinset v ∩ G.neighborFinset a).erase b).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hmem' : shellCross G b a v ∈ (G.neighborFinset v ∩ G.neighborFinset a).erase b := by
    unfold shellCross; simp only [hne', ↓reduceDIte]; exact hne'.choose_spec
  have hu_in : u ∈ (G.neighborFinset v ∩ G.neighborFinset a).erase b :=
    Finset.mem_erase.mpr ⟨hub, Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr huv'.symm,
       (SimpleGraph.mem_neighborFinset G _ _).mpr hau⟩⟩
  have hinv : shellCross G b a v = u := by
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1'
    rw [hy, Finset.mem_singleton] at hmem' hu_in
    exact hmem'.trans hu_in.symm
  have hinter : G.neighborFinset u ∩ triShellArm G b c a = {v} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr huv', hvB⟩,
      fun x hx => ?_⟩
    obtain ⟨hux, hxB⟩ := Finset.mem_inter.mp hx
    have hxa : x ≠ a := (Finset.mem_erase.mp hxB).1
    have hbx : G.Adj b x := (SimpleGraph.mem_neighborFinset G _ _).mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxB))
    have hx_in : x ∈ (G.neighborFinset u ∩ G.neighborFinset b).erase a :=
      Finset.mem_erase.mpr ⟨hxa, Finset.mem_inter.mpr
        ⟨hux, (SimpleGraph.mem_neighborFinset G _ _).mpr hbx⟩⟩
    rw [heq, Finset.mem_singleton] at hx_in
    exact hx_in
  exact ⟨hvB, huv', hinv, hinter⟩

lemma shellCross_eq_of_mem (hG : IsConway99 G) {a b c u v : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hu : u ∈ triShellArm G a b c) (hv : v ∈ triShellArm G b c a) (huv : G.Adj u v) :
    v = shellCross G a b u := by
  have hm : v ∈ G.neighborFinset u ∩ triShellArm G b c a :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr huv, hv⟩
  rw [(shellCross_spec hG hab hbc hca hu).2.2.2, Finset.mem_singleton] at hm
  exact hm

lemma triShellArm_inter_card_one (hG : IsConway99 G) {a b c u : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hu : u ∈ triShell36 G a b c) :
    (G.neighborFinset u ∩ triShellArm G a b c).card = 1 ∧
    (G.neighborFinset u ∩ triShellArm G b c a).card = 1 ∧
    (G.neighborFinset u ∩ triShellArm G c a b).card = 1 ∧
    (G.neighborFinset u ∩ triShell36 G a b c).card = 3 := by
  have hdAB := triShellArm_disjoint hG hab hbc hca
  have hdBC := triShellArm_disjoint hG hbc hca hab
  have hdCA := triShellArm_disjoint hG hca hab hbc
  have hsplit : ∀ x : V, (G.neighborFinset x ∩ triShell36 G a b c).card =
      (G.neighborFinset x ∩ triShellArm G a b c).card +
      (G.neighborFinset x ∩ triShellArm G b c a).card +
      (G.neighborFinset x ∩ triShellArm G c a b).card := by
    intro x
    unfold triShell36
    rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact hdAB.mono Finset.inter_subset_right Finset.inter_subset_right
    · exact Finset.disjoint_union_left.mpr
        ⟨hdCA.symm.mono Finset.inter_subset_right Finset.inter_subset_right,
         hdBC.mono Finset.inter_subset_right Finset.inter_subset_right⟩
  have hA : ∀ x ∈ triShellArm G a b c,
      (G.neighborFinset x ∩ triShellArm G a b c).card = 1 ∧
      (G.neighborFinset x ∩ triShellArm G b c a).card = 1 ∧
      (G.neighborFinset x ∩ triShellArm G c a b).card = 1 := by
    intro x hx
    have h1 := (shellTriMate_arm hG hab hbc hca hx).2.2.2
    have h2 := (shellCross_spec hG hab hbc hca hx).2.2.2
    have hx' : x ∈ triShellArm G a c b := triShellArm_swap (G := G) ▸ hx
    have h3 := (shellCross_spec hG hca.symm hbc.symm hab.symm hx').2.2.2
    rw [triShellArm_swap (G := G)] at h3
    exact ⟨by rw [h1, Finset.card_singleton], by rw [h2, Finset.card_singleton],
      by rw [h3, Finset.card_singleton]⟩
  simp only [triShell36, Finset.mem_union] at hu
  rcases hu with (huA | huB) | huC
  · obtain ⟨c1, c2, c3⟩ := hA u huA
    exact ⟨c1, c2, c3, by rw [hsplit u, c1, c2, c3]⟩
  · have hB := (shellTriMate_arm hG hbc hca hab huB).2.2.2
    have hBC := (shellCross_spec hG hbc hca hab huB).2.2.2
    have huB' : u ∈ triShellArm G b a c := triShellArm_swap (G := G) ▸ huB
    have hBA := (shellCross_spec hG hab.symm hca.symm hbc.symm huB').2.2.2
    rw [triShellArm_swap (G := G)] at hBA
    have c1 : (G.neighborFinset u ∩ triShellArm G a b c).card = 1 := by
      rw [hBA, Finset.card_singleton]
    have c2 : (G.neighborFinset u ∩ triShellArm G b c a).card = 1 := by
      rw [hB, Finset.card_singleton]
    have c3 : (G.neighborFinset u ∩ triShellArm G c a b).card = 1 := by
      rw [hBC, Finset.card_singleton]
    exact ⟨c1, c2, c3, by rw [hsplit u, c1, c2, c3]⟩
  · have hC := (shellTriMate_arm hG hca hab hbc huC).2.2.2
    have hCA := (shellCross_spec hG hca hab hbc huC).2.2.2
    have huC' : u ∈ triShellArm G c b a := triShellArm_swap (G := G) ▸ huC
    have hCB := (shellCross_spec hG hbc.symm hab.symm hca.symm huC').2.2.2
    rw [triShellArm_swap (G := G)] at hCB
    have c1 : (G.neighborFinset u ∩ triShellArm G a b c).card = 1 := by
      rw [hCA, Finset.card_singleton]
    have c2 : (G.neighborFinset u ∩ triShellArm G b c a).card = 1 := by
      rw [hCB, Finset.card_singleton]
    have c3 : (G.neighborFinset u ∩ triShellArm G c a b).card = 1 := by
      rw [hC, Finset.card_singleton]
    exact ⟨c1, c2, c3, by rw [hsplit u, c1, c2, c3]⟩

/-- Any finite set equipped with a fixed-point-free involution has even cardinality. -/
lemma even_card_of_fpf_invol {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x) (hne : ∀ x ∈ S, f x ≠ x) :
    2 ∣ S.card := by
  classical
  induction hN : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases h0 : S = ∅
    · rw [← hN, h0, Finset.card_empty]; exact dvd_zero 2
    · obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp h0
      set y := f x
      have hy : y ∈ S := hmem x hx
      have hxy : x ≠ y := (hne x hx).symm
      set S' := (S.erase x).erase y
      have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      have hcard' : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hy'
        have h2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hmem' : ∀ z ∈ S', f z ∈ S' := by
        intro z hz
        obtain ⟨hzy, hmem1⟩ := Finset.mem_erase.mp hz
        obtain ⟨hzx, hzS⟩ := Finset.mem_erase.mp hmem1
        refine Finset.mem_erase.mpr ⟨fun hfzy => hzx ?_,
          Finset.mem_erase.mpr ⟨fun hfzx => hzy ?_, hmem z hzS⟩⟩
        · have := congrArg f hfzy; rw [hinv z hzS, hinv x hx] at this; exact this
        · have := congrArg f hfzx; rw [hinv z hzS] at this; exact this
      have hsub : S' ⊆ S := (Finset.erase_subset y _).trans (Finset.erase_subset x _)
      have h2 := ih S'.card (by omega) S' hmem'
        (fun z hz => hinv z (hsub hz)) (fun z hz => hne z (hsub hz)) rfl
      omega

lemma shellCompVerts_closed_and_nonempty (a b c : V)
    (comp : (G.induce (triShell36 G a b c : Set V)).ConnectedComponent) :
    IsShellClosed G a b c (shellCompVerts G a b c comp) ∧
    (shellCompVerts G a b c comp).Nonempty := by
  classical
  refine ⟨⟨Finset.filter_subset _ _, fun u hu v hv huv => ?_⟩, ?_⟩
  · obtain ⟨hu36, _, hcomp⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hv, hv, ?_⟩
    have hadj : (G.induce (triShell36 G a b c : Set V)).Adj ⟨u, hu36⟩ ⟨v, hv⟩ := huv
    rw [← hcomp]
    exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
  · obtain ⟨⟨u, hu36⟩, hu⟩ := comp.exists_rep
    exact ⟨u, Finset.mem_filter.mpr ⟨hu36, hu36, hu⟩⟩

/-- **Theorem 1 (`conway99_tshell_3reg_and_component_arms`):**
Around any triangle `{a, b, c}` in any Conway-99 graph `G`:
1. The three `12`-vertex arms `A, B, C` are pairwise disjoint, `|S₃₆| = 36`, `|N[T]| = 39`;
2. Every vertex `u ∈ S₃₆` has exact `1` neighbor in each arm `A, B, C` and degree `3` in `A₃₆`;
3. Every `A₃₆`-closed subset `K ⊆ S₃₆` has equal even arm sizes
   `|K ∩ A| = |K ∩ B| = |K ∩ C|`, `|K| = 3 |K ∩ A|`, and `2 ∣ |K ∩ A|`;
4. Every connected component `comp` of `G.induce S₃₆` has `2 ≤ |K ∩ A|`, equal even arm sizes,
   and `6 ∣ |K|`. -/
theorem conway99_tshell_3reg_and_component_arms (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    let A := triShellArm G a b c
    let B := triShellArm G b c a
    let C := triShellArm G c a b
    let S36 := triShell36 G a b c
    A.card = 12 ∧ B.card = 12 ∧ C.card = 12 ∧ S36.card = 36 ∧
    (triShellClosed G a b c).card = 39 ∧
    (∀ u ∈ S36,
      (G.neighborFinset u ∩ A).card = 1 ∧
      (G.neighborFinset u ∩ B).card = 1 ∧
      (G.neighborFinset u ∩ C).card = 1 ∧
      (G.neighborFinset u ∩ S36).card = 3) ∧
    (∀ K : Finset V, IsShellClosed G a b c K →
      (K ∩ A).card = (K ∩ B).card ∧
      (K ∩ B).card = (K ∩ C).card ∧
      K.card = 3 * (K ∩ A).card ∧
      2 ∣ (K ∩ A).card) ∧
    (∀ comp : (G.induce (S36 : Set V)).ConnectedComponent,
      let K := shellCompVerts G a b c comp
      IsShellClosed G a b c K ∧
      2 ≤ (K ∩ A).card ∧
      (K ∩ A).card = (K ∩ B).card ∧
      (K ∩ B).card = (K ∩ C).card ∧
      K.card = 3 * (K ∩ A).card ∧
      2 ∣ (K ∩ A).card ∧
      6 ∣ K.card) := by
  intro A B C S36
  have hAB : ∀ K : Finset V, IsShellClosed G a b c K →
      (K ∩ A).card = (K ∩ B).card := by
    intro K hK
    refine Finset.card_bij (fun u _ => shellCross G a b u) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huK, huA⟩ := Finset.mem_inter.mp hu
      have ⟨hvB, huv, _, _⟩ := shellCross_spec hG hab hbc hca huA
      have hv36 : shellCross G a b u ∈ S36 :=
        Finset.mem_union_left _ (Finset.mem_union_right _ hvB)
      exact Finset.mem_inter.mpr ⟨hK.2 u huK _ hv36 huv, hvB⟩
    · intro u₁ hu₁ u₂ hu₂ h
      have h1 := (shellCross_spec hG hab hbc hca (Finset.mem_inter.mp hu₁).2).2.2.1
      have h2 := (shellCross_spec hG hab hbc hca (Finset.mem_inter.mp hu₂).2).2.2.1
      rw [← h1, ← h2, h]
    · intro v hv
      obtain ⟨hvK, hvB⟩ := Finset.mem_inter.mp hv
      have hvB' : v ∈ triShellArm G b a c := triShellArm_swap (G := G) ▸ hvB
      have ⟨huA', hvu, hinv, _⟩ := shellCross_spec hG hab.symm hca.symm hbc.symm hvB'
      have huA : shellCross G b a v ∈ A := by
        dsimp only [A]; exact triShellArm_swap (G := G) ▸ huA'
      have hu36 : shellCross G b a v ∈ S36 :=
        Finset.mem_union_left _ (Finset.mem_union_left _ huA)
      exact ⟨shellCross G b a v, Finset.mem_inter.mpr ⟨hK.2 v hvK _ hu36 hvu, huA⟩, hinv⟩
  have hBC : ∀ K : Finset V, IsShellClosed G a b c K →
      (K ∩ B).card = (K ∩ C).card := by
    intro K hK
    refine Finset.card_bij (fun u _ => shellCross G b c u) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huK, huB⟩ := Finset.mem_inter.mp hu
      have ⟨hvC, huv, _, _⟩ := shellCross_spec hG hbc hca hab huB
      have hv36 : shellCross G b c u ∈ S36 := Finset.mem_union_right _ hvC
      exact Finset.mem_inter.mpr ⟨hK.2 u huK _ hv36 huv, hvC⟩
    · intro u₁ hu₁ u₂ hu₂ h
      have h1 := (shellCross_spec hG hbc hca hab (Finset.mem_inter.mp hu₁).2).2.2.1
      have h2 := (shellCross_spec hG hbc hca hab (Finset.mem_inter.mp hu₂).2).2.2.1
      rw [← h1, ← h2, h]
    · intro v hv
      obtain ⟨hvK, hvC⟩ := Finset.mem_inter.mp hv
      have hvC' : v ∈ triShellArm G c b a := triShellArm_swap (G := G) ▸ hvC
      have ⟨huB', hvu, hinv, _⟩ := shellCross_spec hG hbc.symm hab.symm hca.symm hvC'
      have huB : shellCross G c b v ∈ B := by
        dsimp only [B]; exact triShellArm_swap (G := G) ▸ huB'
      have hu36 : shellCross G c b v ∈ S36 :=
        Finset.mem_union_left _ (Finset.mem_union_right _ huB)
      exact ⟨shellCross G c b v, Finset.mem_inter.mpr ⟨hK.2 v hvK _ hu36 hvu, huB⟩, hinv⟩
  have hclosed : ∀ K : Finset V, IsShellClosed G a b c K →
      (K ∩ A).card = (K ∩ B).card ∧
      (K ∩ B).card = (K ∩ C).card ∧
      K.card = 3 * (K ∩ A).card ∧
      2 ∣ (K ∩ A).card := by
    intro K hK
    have eAB := hAB K hK
    have eBC := hBC K hK
    have hKeq : K = (K ∩ A) ∪ (K ∩ B) ∪ (K ∩ C) := by
      have h1 : K = K ∩ S36 := (Finset.inter_eq_left.mpr hK.1).symm
      conv_lhs => rw [h1]
      dsimp only [S36, A, B, C]
      unfold triShell36
      rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
    have hdAB := triShellArm_disjoint hG hab hbc hca
    have hdBC := triShellArm_disjoint hG hbc hca hab
    have hdCA := triShellArm_disjoint hG hca hab hbc
    have hKcard : K.card = (K ∩ A).card + (K ∩ B).card + (K ∩ C).card := by
      conv_lhs => rw [hKeq]
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · exact hdAB.mono Finset.inter_subset_right Finset.inter_subset_right
      · exact Finset.disjoint_union_left.mpr
          ⟨hdCA.symm.mono Finset.inter_subset_right Finset.inter_subset_right,
           hdBC.mono Finset.inter_subset_right Finset.inter_subset_right⟩
    have heven : 2 ∣ (K ∩ A).card := by
      refine even_card_of_fpf_invol (K ∩ A) (shellTriMate G a) ?_ ?_ ?_
      · intro u hu
        obtain ⟨huK, huA⟩ := Finset.mem_inter.mp hu
        have ⟨hmA, _, _, _⟩ := shellTriMate_arm hG hab hbc hca huA
        have hau : G.Adj a u := (SimpleGraph.mem_neighborFinset G _ _).mp
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huA))
        have hum : G.Adj u (shellTriMate G a u) := (shellTriMate_spec hG hau).2.1
        have hm36 : shellTriMate G a u ∈ S36 :=
          Finset.mem_union_left _ (Finset.mem_union_left _ hmA)
        exact Finset.mem_inter.mpr ⟨hK.2 u huK _ hm36 hum, hmA⟩
      · intro u hu; exact (shellTriMate_arm hG hab hbc hca (Finset.mem_inter.mp hu).2).2.2.1
      · intro u hu; exact (shellTriMate_arm hG hab hbc hca (Finset.mem_inter.mp hu).2).2.1
    exact ⟨eAB, eBC, by omega, heven⟩
  refine ⟨triShellArm_card hG hab hbc hca, triShellArm_card hG hbc hca hab,
    triShellArm_card hG hca hab hbc, triShell36_card hG hab hbc hca,
    triShellClosed_card hG hab hbc hca,
    fun u hu => triShellArm_inter_card_one hG hab hbc hca hu, hclosed, fun comp => ?_⟩
  intro K
  obtain ⟨hKc, hKne⟩ := shellCompVerts_closed_and_nonempty (G := G) a b c comp
  obtain ⟨eAB, eBC, hK3, h2⟩ := hclosed K hKc
  have hKpos : 0 < K.card := Finset.card_pos.mpr hKne
  obtain ⟨r, hr⟩ := h2
  refine ⟨hKc, by omega, eAB, eBC, hK3, ⟨r, hr⟩, ⟨r, by omega⟩⟩

end TriShellStructure

/-! ### Section 2: Pure-`ℤ` `W₆ ⊕ W₃₃` Sum-of-Squares & Universal `M_±|_{39} ⪰ 0` -/

section LocalSoS

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
private lemma sum_arm_scale_sq (X : Finset V) (hX : X.card = 12) (x : V → ℤ) :
    let S := ∑ u ∈ X, x u
    144 * (∑ u ∈ X, x u * x u) = 12 * (S * S) + ∑ u ∈ X, (12 * x u - S) * (12 * x u - S) := by
  intro S
  have hexp : ∑ u ∈ X, (12 * x u - S) * (12 * x u - S) =
      144 * (∑ u ∈ X, x u * x u) - 24 * S * (∑ u ∈ X, x u) + (X.card : ℤ) * (S * S) := by
    have hpt : ∀ u ∈ X, (12 * x u - S) * (12 * x u - S) =
        144 * (x u * x u) - (24 * S) * x u + S * S := fun u _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul,
      show ∑ u ∈ X, (144 : ℤ) * (x u * x u) = 144 * ∑ u ∈ X, x u * x u from (Finset.mul_sum ..).symm,
      show ∑ u ∈ X, (24 * S) * x u = (24 * S) * ∑ u ∈ X, x u from (Finset.mul_sum ..).symm]
  rw [hexp, hX]; norm_num; ring

private lemma sum_arm_cross_scale (X Y : Finset V) (hX : X.card = 12)
    (hdegXY : ∀ u ∈ X, (G.neighborFinset u ∩ Y).card = 1)
    (hdegYX : ∀ v ∈ Y, (G.neighborFinset v ∩ X).card = 1)
    (x : V → ℤ) :
    let SX := ∑ u ∈ X, x u
    let SY := ∑ v ∈ Y, x v
    144 * (∑ u ∈ X, ∑ v ∈ G.neighborFinset u ∩ Y, x u * x v) =
      12 * (SX * SY) +
      ∑ u ∈ X, ∑ v ∈ G.neighborFinset u ∩ Y, (12 * x u - SX) * (12 * x v - SY) := by
  intro SX SY
  have h1 : ∑ u ∈ X, ∑ v ∈ G.neighborFinset u ∩ Y, (12 * x u - SX) * (12 * x v - SY) =
      144 * (∑ u ∈ X, ∑ v ∈ G.neighborFinset u ∩ Y, x u * x v) -
      12 * SY * (∑ u ∈ X, ∑ _v ∈ G.neighborFinset u ∩ Y, x u) -
      12 * SX * (∑ u ∈ X, ∑ v ∈ G.neighborFinset u ∩ Y, x v) +
      (SX * SY) * (∑ u ∈ X, ∑ _v ∈ G.neighborFinset u ∩ Y, (1 : ℤ)) := by
    have hpt : ∀ u ∈ X, ∑ v ∈ G.neighborFinset u ∩ Y, (12 * x u - SX) * (12 * x v - SY) =
        144 * (∑ v ∈ G.neighborFinset u ∩ Y, x u * x v) -
        (12 * SY) * (∑ _v ∈ G.neighborFinset u ∩ Y, x u) -
        (12 * SX) * (∑ v ∈ G.neighborFinset u ∩ Y, x v) +
        (SX * SY) * (∑ _v ∈ G.neighborFinset u ∩ Y, (1 : ℤ)) := by
      intro u _
      have hin : ∀ v ∈ G.neighborFinset u ∩ Y, (12 * x u - SX) * (12 * x v - SY) =
          144 * (x u * x v) - (12 * SY) * x u - (12 * SX) * x v + (SX * SY) * 1 :=
        fun v _ => by ring
      rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib]
      have ha : ∑ v ∈ G.neighborFinset u ∩ Y, (144 : ℤ) * (x u * x v) =
          144 * ∑ v ∈ G.neighborFinset u ∩ Y, x u * x v := (Finset.mul_sum ..).symm
      have hb : ∑ _v ∈ G.neighborFinset u ∩ Y, (12 * SY) * x u =
          (12 * SY) * ∑ _v ∈ G.neighborFinset u ∩ Y, x u := (Finset.mul_sum ..).symm
      have hc : ∑ v ∈ G.neighborFinset u ∩ Y, (12 * SX) * x v =
          (12 * SX) * ∑ v ∈ G.neighborFinset u ∩ Y, x v := (Finset.mul_sum ..).symm
      have hd : ∑ _v ∈ G.neighborFinset u ∩ Y, (SX * SY) * (1 : ℤ) =
          (SX * SY) * ∑ _v ∈ G.neighborFinset u ∩ Y, (1 : ℤ) := (Finset.mul_sum ..).symm
      rw [ha, hb, hc, hd]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
    have ha : ∑ u ∈ X, (144 : ℤ) * (∑ v ∈ G.neighborFinset u ∩ Y, x u * x v) =
        144 * ∑ u ∈ X, ∑ v ∈ G.neighborFinset u ∩ Y, x u * x v := (Finset.mul_sum ..).symm
    have hb : ∑ u ∈ X, (12 * SY) * (∑ _v ∈ G.neighborFinset u ∩ Y, x u) =
        (12 * SY) * ∑ u ∈ X, ∑ _v ∈ G.neighborFinset u ∩ Y, x u := (Finset.mul_sum ..).symm
    have hc : ∑ u ∈ X, (12 * SX) * (∑ v ∈ G.neighborFinset u ∩ Y, x v) =
        (12 * SX) * ∑ u ∈ X, ∑ v ∈ G.neighborFinset u ∩ Y, x v := (Finset.mul_sum ..).symm
    have hd : ∑ u ∈ X, (SX * SY) * (∑ _v ∈ G.neighborFinset u ∩ Y, (1 : ℤ)) =
        (SX * SY) * ∑ u ∈ X, ∑ _v ∈ G.neighborFinset u ∩ Y, (1 : ℤ) := (Finset.mul_sum ..).symm
    rw [ha, hb, hc, hd]
  have hsumX : ∑ u ∈ X, ∑ _v ∈ G.neighborFinset u ∩ Y, x u = SX := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_const, hdegXY u hu, one_smul]
  have hsum1 : ∑ u ∈ X, ∑ _v ∈ G.neighborFinset u ∩ Y, (1 : ℤ) = 12 := by
    have hpt : ∀ u ∈ X, ∑ _v ∈ G.neighborFinset u ∩ Y, (1 : ℤ) = 1 := fun u hu => by
      rw [Finset.sum_const, hdegXY u hu]; simp
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, hX]; norm_num
  have hsumY : ∑ u ∈ X, ∑ v ∈ G.neighborFinset u ∩ Y, x v = SY := by
    have hswap : ∑ u ∈ X, ∑ v ∈ G.neighborFinset u ∩ Y, x v =
        ∑ v ∈ Y, ∑ u ∈ G.neighborFinset v ∩ X, x v := by
      trans ∑ u ∈ X, ∑ v ∈ Y, if G.Adj u v then x v else 0
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter]; congr 1; ext v
        simp [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_filter]; congr 1; ext u
        simp [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset, G.adj_comm,
          and_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.sum_const, hdegYX v hv, one_smul]
  rw [h1, hsumX, hsumY, hsum1]
  ring

private lemma adj_symm_sum (S : Finset V) (g : V → V → ℤ) :
    ∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, g u v =
    ∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, g v u := by
  trans ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then g u v else 0
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]; congr 1; ext v
    simp [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]; congr 1; ext v
    simp [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset, G.adj_comm,
      and_comm]

private lemma laplacian_3reg_identities (S : Finset V)
    (h3 : ∀ u ∈ S, (G.neighborFinset u ∩ S).card = 3) (z : V → ℤ) :
    (∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, (z u - z v) ^ 2 =
      2 * (3 * (∑ u ∈ S, z u * z u) - ∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, z u * z v)) ∧
    (∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, (z u + z v) ^ 2 =
      2 * (3 * (∑ u ∈ S, z u * z u) + ∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, z u * z v)) := by
  have hzu2 : ∑ u ∈ S, ∑ _v ∈ G.neighborFinset u ∩ S, z u * z u = 3 * ∑ u ∈ S, z u * z u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_const, h3 u hu, nsmul_eq_mul]; norm_num
  have hzv2 : ∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, z v * z v = 3 * ∑ u ∈ S, z u * z u := by
    rw [adj_symm_sum (G := G) S (fun _ v => z v * z v), hzu2]
  have hminus : ∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, (z u - z v) ^ 2 =
      (∑ u ∈ S, ∑ _v ∈ G.neighborFinset u ∩ S, z u * z u) -
      2 * (∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, z u * z v) +
      (∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, z v * z v) := by
    have hpt : ∀ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, (z u - z v) ^ 2 =
        (∑ _v ∈ G.neighborFinset u ∩ S, z u * z u) -
        2 * (∑ v ∈ G.neighborFinset u ∩ S, z u * z v) +
        (∑ v ∈ G.neighborFinset u ∩ S, z v * z v) := by
      intro u _
      have hin : ∀ v ∈ G.neighborFinset u ∩ S, (z u - z v) ^ 2 =
          z u * z u - 2 * (z u * z v) + z v * z v := fun v _ => by ring
      rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        show ∑ v ∈ G.neighborFinset u ∩ S, (2 : ℤ) * (z u * z v) =
          2 * ∑ v ∈ G.neighborFinset u ∩ S, z u * z v from (Finset.mul_sum ..).symm]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      show ∑ u ∈ S, (2 : ℤ) * (∑ v ∈ G.neighborFinset u ∩ S, z u * z v) =
        2 * ∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, z u * z v from (Finset.mul_sum ..).symm]
  have hplus : ∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, (z u + z v) ^ 2 =
      (∑ u ∈ S, ∑ _v ∈ G.neighborFinset u ∩ S, z u * z u) +
      2 * (∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, z u * z v) +
      (∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, z v * z v) := by
    have hpt : ∀ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, (z u + z v) ^ 2 =
        (∑ _v ∈ G.neighborFinset u ∩ S, z u * z u) +
        2 * (∑ v ∈ G.neighborFinset u ∩ S, z u * z v) +
        (∑ v ∈ G.neighborFinset u ∩ S, z v * z v) := by
      intro u _
      have hin : ∀ v ∈ G.neighborFinset u ∩ S, (z u + z v) ^ 2 =
          z u * z u + 2 * (z u * z v) + z v * z v := fun v _ => by ring
      rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, Finset.sum_add_distrib,
        show ∑ v ∈ G.neighborFinset u ∩ S, (2 : ℤ) * (z u * z v) =
          2 * ∑ v ∈ G.neighborFinset u ∩ S, z u * z v from (Finset.mul_sum ..).symm]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      show ∑ u ∈ S, (2 : ℤ) * (∑ v ∈ G.neighborFinset u ∩ S, z u * z v) =
        2 * ∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, z u * z v from (Finset.mul_sum ..).symm]
  rw [hminus, hplus, hzu2, hzv2]
  constructor <;> ring

/-- **Theorem 2 (`conway99_tshell_mminus_mplus_sos_psd`):**
Exact pure-`ℤ` `W₆ ⊕ W₃₃` sum-of-squares decomposition and universal `M₋|_{39} ⪰ 0`, `M₊|_{39} ⪰ 0`
inequalities on ANY triangle closed neighborhood `N[T]` in ANY Conway-99 graph `G`. -/
theorem conway99_tshell_mminus_mplus_sos_psd (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) (x : V → ℤ) :
    let A := triShellArm G a b c
    let B := triShellArm G b c a
    let C := triShellArm G c a b
    let S36 := triShell36 G a b c
    let NT := triShellClosed G a b c
    let SA : ℤ := ∑ u ∈ A, x u
    let SB : ℤ := ∑ u ∈ B, x u
    let SC : ℤ := ∑ u ∈ C, x u
    let U : ℤ := x a + x b + x c
    let Vsum : ℤ := SA + SB + SC
    let S : ℤ := ∑ u ∈ NT, x u
    let z : V → ℤ := fun u =>
      if u ∈ A then 12 * x u - SA
      else if u ∈ B then 12 * x u - SB
      else if u ∈ C then 12 * x u - SC
      else 0
    S = U + Vsum ∧
    (288 * (9 * (3 * (∑ u ∈ NT, x u * x u) -
        ∑ u ∈ NT, ∑ v ∈ G.neighborFinset u ∩ NT, x u * x v) + S * S) =
      288 * (2 * U - Vsum) ^ 2 +
      216 * ((4 * (x a - x b) - (SA - SB)) ^ 2 +
             (4 * (x b - x c) - (SB - SC)) ^ 2 +
             (4 * (x c - x a) - (SC - SA)) ^ 2) +
      9 * ∑ u ∈ S36, ∑ v ∈ G.neighborFinset u ∩ S36, (z u - z v) ^ 2) ∧
    (288 * (11 * (4 * (∑ u ∈ NT, x u * x u) +
        ∑ u ∈ NT, ∑ v ∈ G.neighborFinset u ∩ NT, x u * x v) - 2 * (S * S)) =
      40 * (12 * U + Vsum) ^ 2 +
      352 * ((3 * (x a - x b) + (SA - SB)) ^ 2 +
             (3 * (x b - x c) + (SB - SC)) ^ 2 +
             (3 * (x c - x a) + (SC - SA)) ^ 2) +
      22 * (∑ u ∈ S36, z u * z u) +
      11 * ∑ u ∈ S36, ∑ v ∈ G.neighborFinset u ∩ S36, (z u + z v) ^ 2) ∧
    0 ≤ 9 * (3 * (∑ u ∈ NT, x u * x u) -
        ∑ u ∈ NT, ∑ v ∈ G.neighborFinset u ∩ NT, x u * x v) + S * S ∧
    0 ≤ 11 * (4 * (∑ u ∈ NT, x u * x u) +
        ∑ u ∈ NT, ∑ v ∈ G.neighborFinset u ∩ NT, x u * x v) - 2 * (S * S) := by
  intro A B C S36 NT SA SB SC U Vsum S z
  have hA12 := triShellArm_card hG hab hbc hca
  have hB12 := triShellArm_card hG hbc hca hab
  have hC12 := triShellArm_card hG hca hab hbc
  have hdAB := triShellArm_disjoint hG hab hbc hca
  have hdBC := triShellArm_disjoint hG hbc hca hab
  have hdCA := triShellArm_disjoint hG hca hab hbc
  have hdT := tri_disjoint_triShell36 hG hab hbc hca
  have hreg := fun u (hu : u ∈ S36) => triShellArm_inter_card_one hG hab hbc hca hu
  have hsplit36 : ∀ f : V → ℤ,
      ∑ u ∈ S36, f u = (∑ u ∈ A, f u) + (∑ u ∈ B, f u) + (∑ u ∈ C, f u) := by
    intro f
    unfold S36 triShell36
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdCA.symm, hdBC⟩),
      Finset.sum_union hdAB]
  have hsumT : ∀ f : V → ℤ, ∑ u ∈ ({a, b, c} : Finset V), f u = f a + f b + f c := by
    intro f
    rw [Finset.sum_insert, Finset.sum_pair hbc.ne]
    · ring
    · simp [hab.ne, hca.ne.symm]
  have hsplitNT : ∀ f : V → ℤ,
      ∑ u ∈ NT, f u = (f a + f b + f c) + (∑ u ∈ S36, f u) := by
    intro f
    unfold NT triShellClosed
    rw [Finset.sum_union hdT, hsumT]
  have hS_eq : S = U + Vsum := by
    dsimp only [S, U, Vsum, SA, SB, SC]
    rw [hsplitNT x, hsplit36 x]
  have hzA : ∀ u ∈ A, z u = 12 * x u - SA := fun u hu => by dsimp only [z]; simp [hu]
  have hzB : ∀ u ∈ B, z u = 12 * x u - SB := fun u hu => by
    have hnotA : u ∉ A := Finset.disjoint_right.mp hdAB hu
    dsimp only [z]; simp [hnotA, hu]
  have hzC : ∀ u ∈ C, z u = 12 * x u - SC := fun u hu => by
    have hnotA : u ∉ A := Finset.disjoint_left.mp hdCA hu
    have hnotB : u ∉ B := Finset.disjoint_right.mp hdBC hu
    dsimp only [z]; simp [hnotA, hnotB, hu]
  have hnorm : 144 * (∑ u ∈ NT, x u * x u) =
      144 * (x a * x a + x b * x b + x c * x c) +
      12 * (SA * SA + SB * SB + SC * SC) +
      ∑ u ∈ S36, z u * z u := by
    rw [hsplitNT, hsplit36, hsplit36 (fun u => z u * z u)]
    have hAz : ∑ u ∈ A, z u * z u = ∑ u ∈ A, (12 * x u - SA) * (12 * x u - SA) :=
      Finset.sum_congr rfl fun u hu => by rw [hzA u hu]
    have hBz : ∑ u ∈ B, z u * z u = ∑ u ∈ B, (12 * x u - SB) * (12 * x u - SB) :=
      Finset.sum_congr rfl fun u hu => by rw [hzB u hu]
    have hCz : ∑ u ∈ C, z u * z u = ∑ u ∈ C, (12 * x u - SC) * (12 * x u - SC) :=
      Finset.sum_congr rfl fun u hu => by rw [hzC u hu]
    have hqA := sum_arm_scale_sq A hA12 x
    have hqB := sum_arm_scale_sq B hB12 x
    have hqC := sum_arm_scale_sq C hC12 x
    rw [hAz, hBz, hCz]
    linarith only [hqA, hqB, hqC]
  have hNa_NT : G.neighborFinset a ∩ NT = {b, c} ∪ A := by
    ext u
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, NT, triShellClosed, triShell36]
    constructor
    · rintro ⟨hau, huT | ((huA | huB) | huC)⟩
      · rcases huT with rfl | rfl | rfl
        · exact absurd hau (G.loopless.irrefl u)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
      · exact Or.inr huA
      · exact absurd hau.symm (triShellArm_not_adj_other hG hbc hca hab huB).2.1
      · exact absurd hau.symm (triShellArm_not_adj_other hG hca hab hbc huC).1
    · rintro ((rfl | rfl) | huA)
      · exact ⟨hab, Or.inl (Or.inr (Or.inl rfl))⟩
      · exact ⟨hca.symm, Or.inl (Or.inr (Or.inr rfl))⟩
      · exact ⟨(SimpleGraph.mem_neighborFinset G _ _).mp
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huA)),
          Or.inr (Or.inl (Or.inl huA))⟩
  have hNb_NT : G.neighborFinset b ∩ NT = {c, a} ∪ B := by
    ext u
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, NT, triShellClosed, triShell36]
    constructor
    · rintro ⟨hbu, huT | ((huA | huB) | huC)⟩
      · rcases huT with rfl | rfl | rfl
        · exact Or.inl (Or.inr rfl)
        · exact absurd hbu (G.loopless.irrefl u)
        · exact Or.inl (Or.inl rfl)
      · exact absurd hbu.symm (triShellArm_not_adj_other hG hab hbc hca huA).1
      · exact Or.inr huB
      · exact absurd hbu.symm (triShellArm_not_adj_other hG hca hab hbc huC).2.1
    · rintro ((rfl | rfl) | huB)
      · exact ⟨hbc, Or.inl (Or.inr (Or.inr rfl))⟩
      · exact ⟨hab.symm, Or.inl (Or.inl rfl)⟩
      · exact ⟨(SimpleGraph.mem_neighborFinset G _ _).mp
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huB)),
          Or.inr (Or.inl (Or.inr huB))⟩
  have hNc_NT : G.neighborFinset c ∩ NT = {a, b} ∪ C := by
    ext u
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, NT, triShellClosed, triShell36]
    constructor
    · rintro ⟨hcu, huT | ((huA | huB) | huC)⟩
      · rcases huT with rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact absurd hcu (G.loopless.irrefl u)
      · exact absurd hcu.symm (triShellArm_not_adj_other hG hab hbc hca huA).2.1
      · exact absurd hcu.symm (triShellArm_not_adj_other hG hbc hca hab huB).1
      · exact Or.inr huC
    · rintro ((rfl | rfl) | huC)
      · exact ⟨hca, Or.inl (Or.inl rfl)⟩
      · exact ⟨hbc.symm, Or.inl (Or.inr (Or.inl rfl))⟩
      · exact ⟨(SimpleGraph.mem_neighborFinset G _ _).mp
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huC)),
          Or.inr (Or.inr huC)⟩
  have hNa_sum : ∑ v ∈ G.neighborFinset a ∩ NT, x a * x v =
      x a * x b + x a * x c + x a * SA := by
    have hd : Disjoint ({b, c} : Finset V) A :=
      (tri_disjoint_triShellArm hG hab hbc hca).mono_left (by intro u hu; simp at hu ⊢; tauto)
    rw [hNa_NT, Finset.sum_union hd, Finset.sum_pair hbc.ne, ← Finset.mul_sum]
  have hNb_sum : ∑ v ∈ G.neighborFinset b ∩ NT, x b * x v =
      x b * x c + x b * x a + x b * SB := by
    have hd : Disjoint ({c, a} : Finset V) B :=
      (tri_disjoint_triShellArm hG hbc hca hab).mono_left (by intro u hu; simp at hu ⊢; tauto)
    rw [hNb_NT, Finset.sum_union hd, Finset.sum_pair hca.ne, ← Finset.mul_sum]
  have hNc_sum : ∑ v ∈ G.neighborFinset c ∩ NT, x c * x v =
      x c * x a + x c * x b + x c * SC := by
    have hd : Disjoint ({a, b} : Finset V) C :=
      (tri_disjoint_triShellArm hG hca hab hbc).mono_left (by intro u hu; simp at hu ⊢; tauto)
    rw [hNc_NT, Finset.sum_union hd, Finset.sum_pair hab.ne, ← Finset.mul_sum]
  have hS36_NT_sum : ∑ u ∈ S36, ∑ v ∈ G.neighborFinset u ∩ NT, x u * x v =
      (x a * SA + x b * SB + x c * SC) +
      ∑ u ∈ S36, ∑ v ∈ G.neighborFinset u ∩ S36, x u * x v := by
    have hpt : ∀ u ∈ S36, ∑ v ∈ G.neighborFinset u ∩ NT, x u * x v =
        (∑ v ∈ G.neighborFinset u ∩ ({a, b, c} : Finset V), x u * x v) +
        (∑ v ∈ G.neighborFinset u ∩ S36, x u * x v) := by
      intro u _
      unfold NT triShellClosed
      rw [Finset.inter_union_distrib_left,
        Finset.sum_union (hdT.mono Finset.inter_subset_right Finset.inter_subset_right)]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    rw [hsplit36]
    have hAu : ∑ u ∈ A, ∑ v ∈ G.neighborFinset u ∩ ({a, b, c} : Finset V), x u * x v = x a * SA := by
      have h1 : ∀ u ∈ A, G.neighborFinset u ∩ ({a, b, c} : Finset V) = {a} := by
        intro u hu
        have ⟨hnb, hnc, _, _, _⟩ := triShellArm_not_adj_other hG hab hbc hca hu
        have hau : G.Adj u a := ((SimpleGraph.mem_neighborFinset G _ _).mp
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))).symm
        ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨huv, rfl | rfl | rfl⟩
          · rfl
          · exact absurd huv hnb
          · exact absurd huv hnc
        · intro h; subst h; exact ⟨hau, Or.inl rfl⟩
      calc ∑ u ∈ A, ∑ v ∈ G.neighborFinset u ∩ ({a, b, c} : Finset V), x u * x v
          = ∑ u ∈ A, x u * x a := Finset.sum_congr rfl fun u hu => by rw [h1 u hu, Finset.sum_singleton]
        _ = x a * SA := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => mul_comm _ _
    have hBu : ∑ u ∈ B, ∑ v ∈ G.neighborFinset u ∩ ({a, b, c} : Finset V), x u * x v = x b * SB := by
      have h1 : ∀ u ∈ B, G.neighborFinset u ∩ ({a, b, c} : Finset V) = {b} := by
        intro u hu
        have ⟨hnc, hna, _, _, _⟩ := triShellArm_not_adj_other hG hbc hca hab hu
        have hbu : G.Adj u b := ((SimpleGraph.mem_neighborFinset G _ _).mp
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))).symm
        ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨huv, rfl | rfl | rfl⟩
          · exact absurd huv hna
          · rfl
          · exact absurd huv hnc
        · intro h; subst h; exact ⟨hbu, Or.inr (Or.inl rfl)⟩
      calc ∑ u ∈ B, ∑ v ∈ G.neighborFinset u ∩ ({a, b, c} : Finset V), x u * x v
          = ∑ u ∈ B, x u * x b := Finset.sum_congr rfl fun u hu => by rw [h1 u hu, Finset.sum_singleton]
        _ = x b * SB := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => mul_comm _ _
    have hCu : ∑ u ∈ C, ∑ v ∈ G.neighborFinset u ∩ ({a, b, c} : Finset V), x u * x v = x c * SC := by
      have h1 : ∀ u ∈ C, G.neighborFinset u ∩ ({a, b, c} : Finset V) = {c} := by
        intro u hu
        have ⟨hna, hnb, _, _, _⟩ := triShellArm_not_adj_other hG hca hab hbc hu
        have hcu : G.Adj u c := ((SimpleGraph.mem_neighborFinset G _ _).mp
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))).symm
        ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨huv, rfl | rfl | rfl⟩
          · exact absurd huv hna
          · exact absurd huv hnb
          · rfl
        · intro h; subst h; exact ⟨hcu, Or.inr (Or.inr rfl)⟩
      calc ∑ u ∈ C, ∑ v ∈ G.neighborFinset u ∩ ({a, b, c} : Finset V), x u * x v
          = ∑ u ∈ C, x u * x c := Finset.sum_congr rfl fun u hu => by rw [h1 u hu, Finset.sum_singleton]
        _ = x c * SC := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => mul_comm _ _
    rw [hAu, hBu, hCu]
  have hS36_scale : 144 * (∑ u ∈ S36, ∑ v ∈ G.neighborFinset u ∩ S36, x u * x v) =
      12 * ((SA + SB + SC) * (SA + SB + SC)) +
      ∑ u ∈ S36, ∑ v ∈ G.neighborFinset u ∩ S36, z u * z v := by
    have hsplit_in : ∀ (f : V → V → ℤ) (u : V),
        ∑ v ∈ G.neighborFinset u ∩ S36, f u v =
        (∑ v ∈ G.neighborFinset u ∩ A, f u v) +
        (∑ v ∈ G.neighborFinset u ∩ B, f u v) +
        (∑ v ∈ G.neighborFinset u ∩ C, f u v) := by
      intro f u
      unfold S36 triShell36
      rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
        Finset.sum_union, Finset.sum_union]
      · exact hdAB.mono Finset.inter_subset_right Finset.inter_subset_right
      · exact Finset.disjoint_union_left.mpr
          ⟨hdCA.symm.mono Finset.inter_subset_right Finset.inter_subset_right,
           hdBC.mono Finset.inter_subset_right Finset.inter_subset_right⟩
    have h9 : ∀ f : V → V → ℤ,
        ∑ u ∈ S36, ∑ v ∈ G.neighborFinset u ∩ S36, f u v =
        (∑ u ∈ A, ∑ v ∈ G.neighborFinset u ∩ A, f u v) +
        (∑ u ∈ A, ∑ v ∈ G.neighborFinset u ∩ B, f u v) +
        (∑ u ∈ A, ∑ v ∈ G.neighborFinset u ∩ C, f u v) +
        (∑ u ∈ B, ∑ v ∈ G.neighborFinset u ∩ A, f u v) +
        (∑ u ∈ B, ∑ v ∈ G.neighborFinset u ∩ B, f u v) +
        (∑ u ∈ B, ∑ v ∈ G.neighborFinset u ∩ C, f u v) +
        (∑ u ∈ C, ∑ v ∈ G.neighborFinset u ∩ A, f u v) +
        (∑ u ∈ C, ∑ v ∈ G.neighborFinset u ∩ B, f u v) +
        (∑ u ∈ C, ∑ v ∈ G.neighborFinset u ∩ C, f u v) := by
      intro f
      simp_rw [hsplit_in f]
      rw [hsplit36, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    have hpair : ∀ (X Y : Finset V) (SX' SY' : ℤ),
        X.card = 12 → SX' = ∑ u ∈ X, x u → SY' = ∑ v ∈ Y, x v →
        (∀ u ∈ X, (G.neighborFinset u ∩ Y).card = 1) →
        (∀ v ∈ Y, (G.neighborFinset v ∩ X).card = 1) →
        (∀ u ∈ X, z u = 12 * x u - SX') →
        (∀ v ∈ Y, z v = 12 * x v - SY') →
        144 * (∑ u ∈ X, ∑ v ∈ G.neighborFinset u ∩ Y, x u * x v) =
          12 * (SX' * SY') + ∑ u ∈ X, ∑ v ∈ G.neighborFinset u ∩ Y, z u * z v := by
      intro X Y SX' SY' hXc hSX hSY hXY hYX hzX hzY
      subst hSX; subst hSY
      have hc := sum_arm_cross_scale (G := G) X Y hXc hXY hYX x
      have hz_eq : ∑ u ∈ X, ∑ v ∈ G.neighborFinset u ∩ Y, z u * z v =
          ∑ u ∈ X, ∑ v ∈ G.neighborFinset u ∩ Y,
            (12 * x u - ∑ w ∈ X, x w) * (12 * x v - ∑ w ∈ Y, x w) :=
        Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
          rw [hzX u hu, hzY v (Finset.mem_inter.mp hv).2]
      rw [hz_eq]; exact hc
    have hmemA : ∀ u ∈ A, u ∈ S36 := fun u hu => Finset.mem_union_left _ (Finset.mem_union_left _ hu)
    have hmemB : ∀ u ∈ B, u ∈ S36 := fun u hu => Finset.mem_union_left _ (Finset.mem_union_right _ hu)
    have hmemC : ∀ u ∈ C, u ∈ S36 := fun u hu => Finset.mem_union_right _ hu
    have hAA := hpair A A SA SA hA12 rfl rfl (fun u hu => (hreg u (hmemA u hu)).1) (fun u hu => (hreg u (hmemA u hu)).1) hzA hzA
    have hAB := hpair A B SA SB hA12 rfl rfl (fun u hu => (hreg u (hmemA u hu)).2.1) (fun u hu => (hreg u (hmemB u hu)).1) hzA hzB
    have hAC := hpair A C SA SC hA12 rfl rfl (fun u hu => (hreg u (hmemA u hu)).2.2.1) (fun u hu => (hreg u (hmemC u hu)).1) hzA hzC
    have hBA := hpair B A SB SA hB12 rfl rfl (fun u hu => (hreg u (hmemB u hu)).1) (fun u hu => (hreg u (hmemA u hu)).2.1) hzB hzA
    have hBB := hpair B B SB SB hB12 rfl rfl (fun u hu => (hreg u (hmemB u hu)).2.1) (fun u hu => (hreg u (hmemB u hu)).2.1) hzB hzB
    have hBC := hpair B C SB SC hB12 rfl rfl (fun u hu => (hreg u (hmemB u hu)).2.2.1) (fun u hu => (hreg u (hmemC u hu)).2.1) hzB hzC
    have hCA := hpair C A SC SA hC12 rfl rfl (fun u hu => (hreg u (hmemC u hu)).1) (fun u hu => (hreg u (hmemA u hu)).2.2.1) hzC hzA
    have hCB := hpair C B SC SB hC12 rfl rfl (fun u hu => (hreg u (hmemC u hu)).2.1) (fun u hu => (hreg u (hmemB u hu)).2.2.1) hzC hzB
    have hCC := hpair C C SC SC hC12 rfl rfl (fun u hu => (hreg u (hmemC u hu)).2.2.1) (fun u hu => (hreg u (hmemC u hu)).2.2.1) hzC hzC
    rw [h9 (fun u v => x u * x v), h9 (fun u v => z u * z v)]
    have hsum9 : 144 * ((∑ u ∈ A, ∑ v ∈ G.neighborFinset u ∩ A, x u * x v) +
        (∑ u ∈ A, ∑ v ∈ G.neighborFinset u ∩ B, x u * x v) +
        (∑ u ∈ A, ∑ v ∈ G.neighborFinset u ∩ C, x u * x v) +
        (∑ u ∈ B, ∑ v ∈ G.neighborFinset u ∩ A, x u * x v) +
        (∑ u ∈ B, ∑ v ∈ G.neighborFinset u ∩ B, x u * x v) +
        (∑ u ∈ B, ∑ v ∈ G.neighborFinset u ∩ C, x u * x v) +
        (∑ u ∈ C, ∑ v ∈ G.neighborFinset u ∩ A, x u * x v) +
        (∑ u ∈ C, ∑ v ∈ G.neighborFinset u ∩ B, x u * x v) +
        (∑ u ∈ C, ∑ v ∈ G.neighborFinset u ∩ C, x u * x v)) =
        144 * (∑ u ∈ A, ∑ v ∈ G.neighborFinset u ∩ A, x u * x v) +
        144 * (∑ u ∈ A, ∑ v ∈ G.neighborFinset u ∩ B, x u * x v) +
        144 * (∑ u ∈ A, ∑ v ∈ G.neighborFinset u ∩ C, x u * x v) +
        144 * (∑ u ∈ B, ∑ v ∈ G.neighborFinset u ∩ A, x u * x v) +
        144 * (∑ u ∈ B, ∑ v ∈ G.neighborFinset u ∩ B, x u * x v) +
        144 * (∑ u ∈ B, ∑ v ∈ G.neighborFinset u ∩ C, x u * x v) +
        144 * (∑ u ∈ C, ∑ v ∈ G.neighborFinset u ∩ A, x u * x v) +
        144 * (∑ u ∈ C, ∑ v ∈ G.neighborFinset u ∩ B, x u * x v) +
        144 * (∑ u ∈ C, ∑ v ∈ G.neighborFinset u ∩ C, x u * x v) := by ring
    rw [hsum9, hAA, hAB, hAC, hBA, hBB, hBC, hCA, hCB, hCC]
    ring
  have hadj : 144 * (∑ u ∈ NT, ∑ v ∈ G.neighborFinset u ∩ NT, x u * x v) =
      144 * (2 * (x a * x b + x b * x c + x c * x a) + 2 * (x a * SA + x b * SB + x c * SC)) +
      12 * ((SA + SB + SC) * (SA + SB + SC)) +
      ∑ u ∈ S36, ∑ v ∈ G.neighborFinset u ∩ S36, z u * z v := by
    rw [hsplitNT (fun u => ∑ v ∈ G.neighborFinset u ∩ NT, x u * x v),
      hNa_sum, hNb_sum, hNc_sum, hS36_NT_sum]
    linarith only [hS36_scale]
  obtain ⟨hlap_m, hlap_p⟩ := laplacian_3reg_identities (G := G) S36 (fun u hu => (hreg u hu).2.2.2) z
  have hQminus : 288 * (9 * (3 * (∑ u ∈ NT, x u * x u) -
        ∑ u ∈ NT, ∑ v ∈ G.neighborFinset u ∩ NT, x u * x v) + S * S) =
      288 * (2 * U - Vsum) ^ 2 +
      216 * ((4 * (x a - x b) - (SA - SB)) ^ 2 +
             (4 * (x b - x c) - (SB - SC)) ^ 2 +
             (4 * (x c - x a) - (SC - SA)) ^ 2) +
      9 * ∑ u ∈ S36, ∑ v ∈ G.neighborFinset u ∩ S36, (z u - z v) ^ 2 := by
    have hW6 : 2 * (9 * (3 * (144 * (x a * x a + x b * x b + x c * x c) +
          12 * (SA * SA + SB * SB + SC * SC)) -
        (144 * (2 * (x a * x b + x b * x c + x c * x a) + 2 * (x a * SA + x b * SB + x c * SC)) +
          12 * ((SA + SB + SC) * (SA + SB + SC)))) +
        144 * ((U + Vsum) * (U + Vsum))) =
      288 * (2 * U - Vsum) ^ 2 +
      216 * ((4 * (x a - x b) - (SA - SB)) ^ 2 +
             (4 * (x b - x c) - (SB - SC)) ^ 2 +
             (4 * (x c - x a) - (SC - SA)) ^ 2) := by
      dsimp only [U, Vsum]; ring
    rw [hS_eq]
    linarith only [hnorm, hadj, hlap_m, hW6]
  have hQplus : 288 * (11 * (4 * (∑ u ∈ NT, x u * x u) +
        ∑ u ∈ NT, ∑ v ∈ G.neighborFinset u ∩ NT, x u * x v) - 2 * (S * S)) =
      40 * (12 * U + Vsum) ^ 2 +
      352 * ((3 * (x a - x b) + (SA - SB)) ^ 2 +
             (3 * (x b - x c) + (SB - SC)) ^ 2 +
             (3 * (x c - x a) + (SC - SA)) ^ 2) +
      22 * (∑ u ∈ S36, z u * z u) +
      11 * ∑ u ∈ S36, ∑ v ∈ G.neighborFinset u ∩ S36, (z u + z v) ^ 2 := by
    have hW6 : 2 * (11 * (4 * (144 * (x a * x a + x b * x b + x c * x c) +
          12 * (SA * SA + SB * SB + SC * SC)) +
        (144 * (2 * (x a * x b + x b * x c + x c * x a) + 2 * (x a * SA + x b * SB + x c * SC)) +
          12 * ((SA + SB + SC) * (SA + SB + SC)))) -
        2 * (144 * ((U + Vsum) * (U + Vsum)))) =
      40 * (12 * U + Vsum) ^ 2 +
      352 * ((3 * (x a - x b) + (SA - SB)) ^ 2 +
             (3 * (x b - x c) + (SB - SC)) ^ 2 +
             (3 * (x c - x a) + (SC - SA)) ^ 2) := by
      dsimp only [U, Vsum]; ring
    rw [hS_eq]
    linarith only [hnorm, hadj, hlap_p, hW6]
  have hnn_m : 0 ≤ 288 * (9 * (3 * (∑ u ∈ NT, x u * x u) -
        ∑ u ∈ NT, ∑ v ∈ G.neighborFinset u ∩ NT, x u * x v) + S * S) := by
    rw [hQminus]
    have h1 : 0 ≤ (2 * U - Vsum) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (4 * (x a - x b) - (SA - SB)) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (4 * (x b - x c) - (SB - SC)) ^ 2 := sq_nonneg _
    have h4 : 0 ≤ (4 * (x c - x a) - (SC - SA)) ^ 2 := sq_nonneg _
    have h5 : 0 ≤ ∑ u ∈ S36, ∑ v ∈ G.neighborFinset u ∩ S36, (z u - z v) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
    linarith only [h1, h2, h3, h4, h5]
  have hnn_p : 0 ≤ 288 * (11 * (4 * (∑ u ∈ NT, x u * x u) +
        ∑ u ∈ NT, ∑ v ∈ G.neighborFinset u ∩ NT, x u * x v) - 2 * (S * S)) := by
    rw [hQplus]
    have h1 : 0 ≤ (12 * U + Vsum) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (3 * (x a - x b) + (SA - SB)) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (3 * (x b - x c) + (SB - SC)) ^ 2 := sq_nonneg _
    have h4 : 0 ≤ (3 * (x c - x a) + (SC - SA)) ^ 2 := sq_nonneg _
    have h5 : 0 ≤ ∑ u ∈ S36, z u * z u := Finset.sum_nonneg fun u _ => mul_self_nonneg _
    have h6 : 0 ≤ ∑ u ∈ S36, ∑ v ∈ G.neighborFinset u ∩ S36, (z u + z v) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
    linarith only [h1, h2, h3, h4, h5, h6]
  exact ⟨hS_eq, hQminus, hQplus, by linarith only [hnn_m], by linarith only [hnn_p]⟩

end LocalSoS

/-! ### Section 3: Global Kernel Lifts, Outside Arm Balance, & Component Balance (`V5-9`) -/

section GlobalKernelAndComponentBalance

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma global_sums_of_support {NT : Finset V} {f : V → ℤ}
    (hsupp : ∀ v : V, v ∉ NT → f v = 0) :
    (∑ v : V, f v = ∑ v ∈ NT, f v) ∧
    (∑ v : V, f v * f v = ∑ v ∈ NT, f v * f v) ∧
    (∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u =
      ∑ v ∈ NT, ∑ u ∈ G.neighborFinset v ∩ NT, f v * f u) := by
  have h1 : ∑ v : V, f v = ∑ v ∈ NT, f v := by
    symm; exact Finset.sum_subset (Finset.subset_univ NT) fun v _ hv => hsupp v hv
  have h2 : ∑ v : V, f v * f v = ∑ v ∈ NT, f v * f v := by
    symm
    exact Finset.sum_subset (Finset.subset_univ NT) fun v _ hv => by rw [hsupp v hv, zero_mul]
  have h3 : ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u =
      ∑ v ∈ NT, ∑ u ∈ G.neighborFinset v ∩ NT, f v * f u := by
    have houter : ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u =
        ∑ v ∈ NT, ∑ u ∈ G.neighborFinset v, f v * f u := by
      symm
      exact Finset.sum_subset (Finset.subset_univ NT) fun v _ hv =>
        Finset.sum_eq_zero fun u _ => by rw [hsupp v hv, zero_mul]
    rw [houter]
    refine Finset.sum_congr rfl fun v _ => ?_
    symm
    exact Finset.sum_subset Finset.inter_subset_left fun u hu hun => by
      have huNT : u ∉ NT := fun h => hun (Finset.mem_inter.mpr ⟨hu, h⟩)
      rw [hsupp u huNT, mul_zero]
  exact ⟨h1, h2, h3⟩

/-- Generic pure-`ℤ` `M₋` kernel lift for any vector supported on `N[T]` whose `W₆` squares and
`W₃₃` edge differences all vanish. -/
private lemma tshell_mminus_lift (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (f : V → ℤ) (hsupp : ∀ v : V, v ∉ triShellClosed G a b c → f v = 0)
    (hUV : 2 * (f a + f b + f c) =
      (∑ u ∈ triShellArm G a b c, f u) + (∑ u ∈ triShellArm G b c a, f u) +
      (∑ u ∈ triShellArm G c a b, f u))
    (hdAB : 4 * (f a - f b) =
      (∑ u ∈ triShellArm G a b c, f u) - (∑ u ∈ triShellArm G b c a, f u))
    (hdBC : 4 * (f b - f c) =
      (∑ u ∈ triShellArm G b c a, f u) - (∑ u ∈ triShellArm G c a b, f u))
    (hdCA : 4 * (f c - f a) =
      (∑ u ∈ triShellArm G c a b, f u) - (∑ u ∈ triShellArm G a b c, f u))
    (hconst : ∀ u ∈ triShell36 G a b c, ∀ v ∈ G.neighborFinset u ∩ triShell36 G a b c,
      (if u ∈ triShellArm G a b c then 12 * f u - ∑ w ∈ triShellArm G a b c, f w
       else if u ∈ triShellArm G b c a then 12 * f u - ∑ w ∈ triShellArm G b c a, f w
       else if u ∈ triShellArm G c a b then 12 * f u - ∑ w ∈ triShellArm G c a b, f w else 0) =
      (if v ∈ triShellArm G a b c then 12 * f v - ∑ w ∈ triShellArm G a b c, f w
       else if v ∈ triShellArm G b c a then 12 * f v - ∑ w ∈ triShellArm G b c a, f w
       else if v ∈ triShellArm G c a b then 12 * f v - ∑ w ∈ triShellArm G c a b, f w else 0)) :
    ∀ v : V, 9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + (∑ w : V, f w) = 0 := by
  obtain ⟨_, hQm, _, _, _⟩ := conway99_tshell_mminus_mplus_sos_psd hG hab hbc hca f
  dsimp only at hQm
  obtain ⟨hg1, hg2, hg3⟩ := global_sums_of_support (G := G) hsupp
  have hlap0 : ∑ u ∈ triShell36 G a b c, ∑ v ∈ G.neighborFinset u ∩ triShell36 G a b c,
      ((if u ∈ triShellArm G a b c then 12 * f u - ∑ w ∈ triShellArm G a b c, f w
        else if u ∈ triShellArm G b c a then 12 * f u - ∑ w ∈ triShellArm G b c a, f w
        else if u ∈ triShellArm G c a b then 12 * f u - ∑ w ∈ triShellArm G c a b, f w else 0) -
       (if v ∈ triShellArm G a b c then 12 * f v - ∑ w ∈ triShellArm G a b c, f w
        else if v ∈ triShellArm G b c a then 12 * f v - ∑ w ∈ triShellArm G b c a, f w
        else if v ∈ triShellArm G c a b then 12 * f v - ∑ w ∈ triShellArm G c a b, f w else 0)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
      rw [hconst u hu v hv]; norm_num
  have hquad0 : 9 * (3 * (∑ v : V, f v * f v) -
      ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u) + (∑ w : V, f w) * (∑ w : V, f w) = 0 := by
    rw [hg1, hg2, hg3]
    have h1 : 2 * (f a + f b + f c) - ((∑ u ∈ triShellArm G a b c, f u) +
        (∑ u ∈ triShellArm G b c a, f u) + (∑ u ∈ triShellArm G c a b, f u)) = 0 := by
      linarith only [hUV]
    have h2 : 4 * (f a - f b) -
        ((∑ u ∈ triShellArm G a b c, f u) - (∑ u ∈ triShellArm G b c a, f u)) = 0 := by
      linarith only [hdAB]
    have h3 : 4 * (f b - f c) -
        ((∑ u ∈ triShellArm G b c a, f u) - (∑ u ∈ triShellArm G c a b, f u)) = 0 := by
      linarith only [hdBC]
    have h4 : 4 * (f c - f a) -
        ((∑ u ∈ triShellArm G c a b, f u) - (∑ u ∈ triShellArm G a b c, f u)) = 0 := by
      linarith only [hdCA]
    rw [h1, h2, h3, h4, hlap0] at hQm
    linarith only [hQm]
  exact (conway99_mminus_psd_and_kernel_lift_int hG f).2.1.mp hquad0

/-- Generic pure-`ℤ` `M₊` kernel lift for any arm-constant vector supported on `N[T]`. -/
private lemma tshell_mplus_lift (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (f : V → ℤ) (hsupp : ∀ v : V, v ∉ triShellClosed G a b c → f v = 0)
    (hUV : 12 * (f a + f b + f c) +
      ((∑ u ∈ triShellArm G a b c, f u) + (∑ u ∈ triShellArm G b c a, f u) +
       (∑ u ∈ triShellArm G c a b, f u)) = 0)
    (hdAB : 3 * (f a - f b) +
      ((∑ u ∈ triShellArm G a b c, f u) - (∑ u ∈ triShellArm G b c a, f u)) = 0)
    (hdBC : 3 * (f b - f c) +
      ((∑ u ∈ triShellArm G b c a, f u) - (∑ u ∈ triShellArm G c a b, f u)) = 0)
    (hdCA : 3 * (f c - f a) +
      ((∑ u ∈ triShellArm G c a b, f u) - (∑ u ∈ triShellArm G a b c, f u)) = 0)
    (hz0 : ∀ u ∈ triShell36 G a b c,
      (if u ∈ triShellArm G a b c then 12 * f u - ∑ w ∈ triShellArm G a b c, f w
       else if u ∈ triShellArm G b c a then 12 * f u - ∑ w ∈ triShellArm G b c a, f w
       else if u ∈ triShellArm G c a b then 12 * f u - ∑ w ∈ triShellArm G c a b, f w else 0) = 0) :
    ∀ v : V, 11 * (4 * f v + ∑ u ∈ G.neighborFinset v, f u) = 2 * (∑ w : V, f w) := by
  obtain ⟨_, _, hQp, _, _⟩ := conway99_tshell_mminus_mplus_sos_psd hG hab hbc hca f
  dsimp only at hQp
  obtain ⟨hg1, hg2, hg3⟩ := global_sums_of_support (G := G) hsupp
  have hsq0 : ∑ u ∈ triShell36 G a b c,
      (if u ∈ triShellArm G a b c then 12 * f u - ∑ w ∈ triShellArm G a b c, f w
       else if u ∈ triShellArm G b c a then 12 * f u - ∑ w ∈ triShellArm G b c a, f w
       else if u ∈ triShellArm G c a b then 12 * f u - ∑ w ∈ triShellArm G c a b, f w else 0) *
      (if u ∈ triShellArm G a b c then 12 * f u - ∑ w ∈ triShellArm G a b c, f w
       else if u ∈ triShellArm G b c a then 12 * f u - ∑ w ∈ triShellArm G b c a, f w
       else if u ∈ triShellArm G c a b then 12 * f u - ∑ w ∈ triShellArm G c a b, f w else 0) = 0 :=
    Finset.sum_eq_zero fun u hu => by rw [hz0 u hu, mul_zero]
  have hlap0 : ∑ u ∈ triShell36 G a b c, ∑ v ∈ G.neighborFinset u ∩ triShell36 G a b c,
      ((if u ∈ triShellArm G a b c then 12 * f u - ∑ w ∈ triShellArm G a b c, f w
        else if u ∈ triShellArm G b c a then 12 * f u - ∑ w ∈ triShellArm G b c a, f w
        else if u ∈ triShellArm G c a b then 12 * f u - ∑ w ∈ triShellArm G c a b, f w else 0) +
       (if v ∈ triShellArm G a b c then 12 * f v - ∑ w ∈ triShellArm G a b c, f w
        else if v ∈ triShellArm G b c a then 12 * f v - ∑ w ∈ triShellArm G b c a, f w
        else if v ∈ triShellArm G c a b then 12 * f v - ∑ w ∈ triShellArm G c a b, f w else 0)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
      rw [hz0 u hu, hz0 v (Finset.mem_inter.mp hv).2]; norm_num
  have hquad0 : 11 * (4 * (∑ v : V, f v * f v) +
      ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u) - 2 * ((∑ w : V, f w) * (∑ w : V, f w)) = 0 := by
    rw [hg1, hg2, hg3]
    rw [hUV, hdAB, hdBC, hdCA, hsq0, hlap0] at hQp
    linarith only [hQp]
  exact (conway99_mplus_psd_and_kernel_lift_int hG f).2.mp hquad0

/-- **Theorem 3 (`conway99_tshell_nullvectors_and_arm_balance`):**
The pure-`ℤ` triangle-shell vectors `v_{a,b}`, `v_{a,c}`, `u_T = 6 · 1_T + 1_{S₃₆}`, and
`p_A = -3 e_a + e_b + e_c + 1_A` lift globally to exact `M₋` / `M₊` nullvectors on ALL `99`
vertices of `G`, forcing **`|N(v) ∩ A| = |N(v) ∩ B| = |N(v) ∩ C| = 2`** and
**`|N(v) ∩ S₃₆| = 6`** for every outside vertex `v ∉ N[T]`. -/
theorem conway99_tshell_nullvectors_and_arm_balance (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    let A := triShellArm G a b c
    let B := triShellArm G b c a
    let C := triShellArm G c a b
    let S36 := triShell36 G a b c
    let NT := triShellClosed G a b c
    let vab := tshellArmDiffVec G a b c
    let vac := tshellArmDiffVec G a c b
    let uT := tshellSumVec G a b c
    let pA := tshellMPlusArmVec G a b c
    ((∑ w : V, vab w = 0) ∧ ∀ v : V, 3 * vab v = ∑ u ∈ G.neighborFinset v, vab u) ∧
    ((∑ w : V, vac w = 0) ∧ ∀ v : V, 3 * vac v = ∑ u ∈ G.neighborFinset v, vac u) ∧
    ((∑ w : V, uT w = 54) ∧ ∀ v : V, 9 * (3 * uT v - ∑ u ∈ G.neighborFinset v, uT u) + 54 = 0) ∧
    ((∑ w : V, pA w = 11) ∧ ∀ v : V, 11 * (4 * pA v + ∑ u ∈ G.neighborFinset v, pA u) = 22) ∧
    (∀ v : V, v ∉ NT →
      (G.neighborFinset v ∩ A).card = 2 ∧
      (G.neighborFinset v ∩ B).card = 2 ∧
      (G.neighborFinset v ∩ C).card = 2 ∧
      (G.neighborFinset v ∩ S36).card = 6) := by
  intro A B C S36 NT vab vac uT pA
  have hA12 := triShellArm_card hG hab hbc hca
  have hB12 := triShellArm_card hG hbc hca hab
  have hC12 := triShellArm_card hG hca hab hbc
  have hdAB := triShellArm_disjoint hG hab hbc hca
  have hdBC := triShellArm_disjoint hG hbc hca hab
  have hdCA := triShellArm_disjoint hG hca hab hbc
  have hdT := tri_disjoint_triShell36 hG hab hbc hca
  -- Helper: lift `tshellArmDiffVec` for any oriented triangle `(x, y, z)`
  have hv_lift : ∀ {x y z : V}, G.Adj x y → G.Adj y z → G.Adj z x →
      (∑ w : V, tshellArmDiffVec G x y z w = 0) ∧
      ∀ v : V, 3 * tshellArmDiffVec G x y z v =
        ∑ u ∈ G.neighborFinset v, tshellArmDiffVec G x y z u := by
    intro x y z hxy hyz hzx
    have hX12 := triShellArm_card hG hxy hyz hzx
    have hY12 := triShellArm_card hG hyz hzx hxy
    have hdXY := triShellArm_disjoint hG hxy hyz hzx
    have hdYZ := triShellArm_disjoint hG hyz hzx hxy
    have hdZX := triShellArm_disjoint hG hzx hxy hyz
    have hdTX := tri_disjoint_triShellArm hG hxy hyz hzx
    have hdTY := tri_disjoint_triShellArm hG hyz hzx hxy
    have hsupp : ∀ v : V, v ∉ triShellClosed G x y z → tshellArmDiffVec G x y z v = 0 := by
      intro v hv
      have h1 : v ≠ x := fun h => hv (Finset.mem_union_left _ (by simp [h]))
      have h2 : v ≠ y := fun h => hv (Finset.mem_union_left _ (by simp [h]))
      have h3 : v ∉ triShellArm G x y z := fun h => hv (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have h4 : v ∉ triShellArm G y z x := fun h => hv (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      unfold tshellArmDiffVec; simp [h1, h2, h3, h4]
    have hfx : tshellArmDiffVec G x y z x = 3 := by
      have h1 : x ∉ triShellArm G x y z := fun h => Finset.disjoint_left.mp hdTX (by simp) h
      have h2 : x ∉ triShellArm G y z x := fun h => Finset.disjoint_left.mp hdTY (by simp) h
      unfold tshellArmDiffVec; simp [hxy.ne, h1, h2]
    have hfy : tshellArmDiffVec G x y z y = -3 := by
      have h1 : y ∉ triShellArm G x y z := fun h => Finset.disjoint_left.mp hdTX (by simp) h
      have h2 : y ∉ triShellArm G y z x := fun h => Finset.disjoint_left.mp hdTY (by simp) h
      unfold tshellArmDiffVec; simp [hxy.ne.symm, h1, h2]
    have hfz : tshellArmDiffVec G x y z z = 0 := by
      have h1 : z ∉ triShellArm G x y z := fun h => Finset.disjoint_left.mp hdTX (by simp) h
      have h2 : z ∉ triShellArm G y z x := fun h => Finset.disjoint_left.mp hdTY (by simp) h
      unfold tshellArmDiffVec; simp [hzx.ne, hyz.ne.symm, h1, h2]
    have hfX : ∀ u ∈ triShellArm G x y z, tshellArmDiffVec G x y z u = 1 := by
      intro u hu
      have ⟨_, _, hux, huy, _⟩ := triShellArm_not_adj_other hG hxy hyz hzx hu
      have huY : u ∉ triShellArm G y z x := Finset.disjoint_left.mp hdXY hu
      unfold tshellArmDiffVec; simp [hux, huy, hu, huY]
    have hfY : ∀ u ∈ triShellArm G y z x, tshellArmDiffVec G x y z u = -1 := by
      intro u hu
      have ⟨_, _, huy, _, hux⟩ := triShellArm_not_adj_other hG hyz hzx hxy hu
      have huX : u ∉ triShellArm G x y z := Finset.disjoint_right.mp hdXY hu
      unfold tshellArmDiffVec; simp [hux, huy, huX, hu]
    have hfZ : ∀ u ∈ triShellArm G z x y, tshellArmDiffVec G x y z u = 0 := by
      intro u hu
      have ⟨_, _, _, hux, huy⟩ := triShellArm_not_adj_other hG hzx hxy hyz hu
      have huX : u ∉ triShellArm G x y z := Finset.disjoint_left.mp hdZX hu
      have huY : u ∉ triShellArm G y z x := Finset.disjoint_right.mp hdYZ hu
      unfold tshellArmDiffVec; simp [hux, huy, huX, huY]
    have hSX : ∑ u ∈ triShellArm G x y z, tshellArmDiffVec G x y z u = 12 := by
      rw [Finset.sum_congr rfl hfX, Finset.sum_const, hX12]; norm_num
    have hSY : ∑ u ∈ triShellArm G y z x, tshellArmDiffVec G x y z u = -12 := by
      rw [Finset.sum_congr rfl hfY, Finset.sum_const, hY12]; norm_num
    have hSZ : ∑ u ∈ triShellArm G z x y, tshellArmDiffVec G x y z u = 0 := by
      rw [Finset.sum_congr rfl hfZ, Finset.sum_const_zero]
    have hS_eq := (conway99_tshell_mminus_mplus_sos_psd hG hxy hyz hzx (tshellArmDiffVec G x y z)).1
    have hg1 := (global_sums_of_support (G := G) hsupp).1
    have hsum0 : ∑ w : V, tshellArmDiffVec G x y z w = 0 := by
      rw [hg1, hS_eq, hfx, hfy, hfz, hSX, hSY, hSZ]; norm_num
    have hz0 : ∀ u ∈ triShell36 G x y z,
        (if u ∈ triShellArm G x y z then 12 * tshellArmDiffVec G x y z u - ∑ w ∈ triShellArm G x y z, tshellArmDiffVec G x y z w
         else if u ∈ triShellArm G y z x then 12 * tshellArmDiffVec G x y z u - ∑ w ∈ triShellArm G y z x, tshellArmDiffVec G x y z w
         else if u ∈ triShellArm G z x y then 12 * tshellArmDiffVec G x y z u - ∑ w ∈ triShellArm G z x y, tshellArmDiffVec G x y z w
         else 0) = 0 := by
      intro u hu
      simp only [triShell36, Finset.mem_union] at hu
      rcases hu with (huX | huY) | huZ
      · rw [ite_eq_left huX, hfX u huX, hSX]; ring
      · have hnotX : u ∉ triShellArm G x y z := Finset.disjoint_right.mp hdXY huY
        rw [ite_eq_right hnotX, ite_eq_left huY, hfY u huY, hSY]; ring
      · have hnotX : u ∉ triShellArm G x y z := Finset.disjoint_left.mp hdZX huZ
        have hnotY : u ∉ triShellArm G y z x := Finset.disjoint_right.mp hdYZ huZ
        rw [ite_eq_right hnotX, ite_eq_right hnotY, ite_eq_left huZ, hfZ u huZ, hSZ]; ring
    have hkern := tshell_mminus_lift hG hxy hyz hzx (tshellArmDiffVec G x y z) hsupp
      (by rw [hfx, hfy, hfz, hSX, hSY, hSZ]; norm_num)
      (by rw [hfx, hfy, hSX, hSY]; norm_num)
      (by rw [hfy, hfz, hSY, hSZ]; norm_num)
      (by rw [hfz, hfx, hSZ, hSX]; norm_num)
      (fun u hu v hv => by rw [hz0 u hu, hz0 v (Finset.mem_inter.mp hv).2])
    exact ⟨hsum0, fun v => by have hv := hkern v; rw [hsum0] at hv; linarith only [hv]⟩
  -- Lift `uT = 6 · 1_T + 1_{S36}`
  have huT_lift : (∑ w : V, tshellSumVec G a b c w = 54) ∧
      ∀ v : V, 9 * (3 * tshellSumVec G a b c v -
        ∑ u ∈ G.neighborFinset v, tshellSumVec G a b c u) + 54 = 0 := by
    have hsupp : ∀ v : V, v ∉ triShellClosed G a b c → tshellSumVec G a b c v = 0 := by
      intro v hv
      have h1 : v ∉ ({a, b, c} : Finset V) := fun h => hv (Finset.mem_union_left _ h)
      have h2 : v ∉ triShell36 G a b c := fun h => hv (Finset.mem_union_right _ h)
      unfold tshellSumVec; simp [h1, h2]
    have hua : tshellSumVec G a b c a = 6 := by
      have h2 : a ∉ triShell36 G a b c := fun h => Finset.disjoint_left.mp hdT (by simp) h
      unfold tshellSumVec; simp [h2]
    have hub : tshellSumVec G a b c b = 6 := by
      have h2 : b ∉ triShell36 G a b c := fun h => Finset.disjoint_left.mp hdT (by simp) h
      unfold tshellSumVec; simp [h2]
    have huc : tshellSumVec G a b c c = 6 := by
      have h2 : c ∉ triShell36 G a b c := fun h => Finset.disjoint_left.mp hdT (by simp) h
      unfold tshellSumVec; simp [h2]
    have hu36 : ∀ u ∈ triShell36 G a b c, tshellSumVec G a b c u = 1 := by
      intro u hu
      have h1 : u ∉ ({a, b, c} : Finset V) := Finset.disjoint_right.mp hdT hu
      unfold tshellSumVec; simp [h1, hu]
    have hSA : ∑ u ∈ triShellArm G a b c, tshellSumVec G a b c u = 12 := by
      rw [Finset.sum_congr rfl fun u hu => hu36 u (Finset.mem_union_left _ (Finset.mem_union_left _ hu)),
        Finset.sum_const, hA12]; norm_num
    have hSB : ∑ u ∈ triShellArm G b c a, tshellSumVec G a b c u = 12 := by
      rw [Finset.sum_congr rfl fun u hu => hu36 u (Finset.mem_union_left _ (Finset.mem_union_right _ hu)),
        Finset.sum_const, hB12]; norm_num
    have hSC : ∑ u ∈ triShellArm G c a b, tshellSumVec G a b c u = 12 := by
      rw [Finset.sum_congr rfl fun u hu => hu36 u (Finset.mem_union_right _ hu),
        Finset.sum_const, hC12]; norm_num
    have hS_eq := (conway99_tshell_mminus_mplus_sos_psd hG hab hbc hca (tshellSumVec G a b c)).1
    have hg1 := (global_sums_of_support (G := G) hsupp).1
    have hsum54 : ∑ w : V, tshellSumVec G a b c w = 54 := by
      rw [hg1, hS_eq, hua, hub, huc, hSA, hSB, hSC]; norm_num
    have hz0 : ∀ u ∈ triShell36 G a b c,
        (if u ∈ triShellArm G a b c then 12 * tshellSumVec G a b c u - ∑ w ∈ triShellArm G a b c, tshellSumVec G a b c w
         else if u ∈ triShellArm G b c a then 12 * tshellSumVec G a b c u - ∑ w ∈ triShellArm G b c a, tshellSumVec G a b c w
         else if u ∈ triShellArm G c a b then 12 * tshellSumVec G a b c u - ∑ w ∈ triShellArm G c a b, tshellSumVec G a b c w
         else 0) = 0 := by
      intro u hu
      have hu1 := hu36 u hu
      simp only [triShell36, Finset.mem_union] at hu
      rcases hu with (huA | huB) | huC
      · rw [ite_eq_left huA, hu1, hSA]; ring
      · have hnotA : u ∉ triShellArm G a b c := Finset.disjoint_right.mp hdAB huB
        rw [ite_eq_right hnotA, ite_eq_left huB, hu1, hSB]; ring
      · have hnotA : u ∉ triShellArm G a b c := Finset.disjoint_left.mp hdCA huC
        have hnotB : u ∉ triShellArm G b c a := Finset.disjoint_right.mp hdBC huC
        rw [ite_eq_right hnotA, ite_eq_right hnotB, ite_eq_left huC, hu1, hSC]; ring
    have hkern := tshell_mminus_lift hG hab hbc hca (tshellSumVec G a b c) hsupp
      (by rw [hua, hub, huc, hSA, hSB, hSC]; norm_num)
      (by rw [hua, hub, hSA, hSB]; norm_num)
      (by rw [hub, huc, hSB, hSC]; norm_num)
      (by rw [huc, hua, hSC, hSA]; norm_num)
      (fun u hu v hv => by rw [hz0 u hu, hz0 v (Finset.mem_inter.mp hv).2])
    exact ⟨hsum54, fun v => by have hv := hkern v; rw [hsum54] at hv; exact hv⟩
  -- Lift `pA = -3 e_a + e_b + e_c + 1_A` via `M₊`
  have hpA_lift : (∑ w : V, tshellMPlusArmVec G a b c w = 11) ∧
      ∀ v : V, 11 * (4 * tshellMPlusArmVec G a b c v +
        ∑ u ∈ G.neighborFinset v, tshellMPlusArmVec G a b c u) = 22 := by
    have hsupp : ∀ v : V, v ∉ triShellClosed G a b c → tshellMPlusArmVec G a b c v = 0 := by
      intro v hv
      have h1 : v ≠ a := fun h => hv (Finset.mem_union_left _ (by simp [h]))
      have h2 : v ≠ b := fun h => hv (Finset.mem_union_left _ (by simp [h]))
      have h3 : v ≠ c := fun h => hv (Finset.mem_union_left _ (by simp [h]))
      have h4 : v ∉ triShellArm G a b c := fun h => hv (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      unfold tshellMPlusArmVec; simp [h1, h2, h3, h4]
    have hdTA := tri_disjoint_triShellArm hG hab hbc hca
    have hpa : tshellMPlusArmVec G a b c a = -3 := by
      have h4 : a ∉ triShellArm G a b c := fun h => Finset.disjoint_left.mp hdTA (by simp) h
      unfold tshellMPlusArmVec; simp [hab.ne, hca.ne.symm, h4]
    have hpb : tshellMPlusArmVec G a b c b = 1 := by
      have h4 : b ∉ triShellArm G a b c := fun h => Finset.disjoint_left.mp hdTA (by simp) h
      unfold tshellMPlusArmVec; simp [hab.ne.symm, hbc.ne, h4]
    have hpc : tshellMPlusArmVec G a b c c = 1 := by
      have h4 : c ∉ triShellArm G a b c := fun h => Finset.disjoint_left.mp hdTA (by simp) h
      unfold tshellMPlusArmVec; simp [hca.ne, hbc.ne.symm, h4]
    have hpA_on : ∀ u ∈ triShellArm G a b c, tshellMPlusArmVec G a b c u = 1 := by
      intro u hu
      have ⟨_, _, hua, hub, huc⟩ := triShellArm_not_adj_other hG hab hbc hca hu
      unfold tshellMPlusArmVec; simp [hua, hub, huc, hu]
    have hpB_on : ∀ u ∈ triShellArm G b c a, tshellMPlusArmVec G a b c u = 0 := by
      intro u hu
      have ⟨_, _, hub, huc, hua⟩ := triShellArm_not_adj_other hG hbc hca hab hu
      have huA : u ∉ triShellArm G a b c := Finset.disjoint_right.mp hdAB hu
      unfold tshellMPlusArmVec; simp [hua, hub, huc, huA]
    have hpC_on : ∀ u ∈ triShellArm G c a b, tshellMPlusArmVec G a b c u = 0 := by
      intro u hu
      have ⟨_, _, huc, hua, hub⟩ := triShellArm_not_adj_other hG hca hab hbc hu
      have huA : u ∉ triShellArm G a b c := Finset.disjoint_left.mp hdCA hu
      unfold tshellMPlusArmVec; simp [hua, hub, huc, huA]
    have hSA : ∑ u ∈ triShellArm G a b c, tshellMPlusArmVec G a b c u = 12 := by
      rw [Finset.sum_congr rfl hpA_on, Finset.sum_const, hA12]; norm_num
    have hSB : ∑ u ∈ triShellArm G b c a, tshellMPlusArmVec G a b c u = 0 := by
      rw [Finset.sum_congr rfl hpB_on, Finset.sum_const_zero]
    have hSC : ∑ u ∈ triShellArm G c a b, tshellMPlusArmVec G a b c u = 0 := by
      rw [Finset.sum_congr rfl hpC_on, Finset.sum_const_zero]
    have hS_eq := (conway99_tshell_mminus_mplus_sos_psd hG hab hbc hca (tshellMPlusArmVec G a b c)).1
    have hg1 := (global_sums_of_support (G := G) hsupp).1
    have hsum11 : ∑ w : V, tshellMPlusArmVec G a b c w = 11 := by
      rw [hg1, hS_eq, hpa, hpb, hpc, hSA, hSB, hSC]; norm_num
    have hz0 : ∀ u ∈ triShell36 G a b c,
        (if u ∈ triShellArm G a b c then 12 * tshellMPlusArmVec G a b c u - ∑ w ∈ triShellArm G a b c, tshellMPlusArmVec G a b c w
         else if u ∈ triShellArm G b c a then 12 * tshellMPlusArmVec G a b c u - ∑ w ∈ triShellArm G b c a, tshellMPlusArmVec G a b c w
         else if u ∈ triShellArm G c a b then 12 * tshellMPlusArmVec G a b c u - ∑ w ∈ triShellArm G c a b, tshellMPlusArmVec G a b c w
         else 0) = 0 := by
      intro u hu
      simp only [triShell36, Finset.mem_union] at hu
      rcases hu with (huA | huB) | huC
      · rw [ite_eq_left huA, hpA_on u huA, hSA]; ring
      · have hnotA : u ∉ triShellArm G a b c := Finset.disjoint_right.mp hdAB huB
        rw [ite_eq_right hnotA, ite_eq_left huB, hpB_on u huB, hSB]; ring
      · have hnotA : u ∉ triShellArm G a b c := Finset.disjoint_left.mp hdCA huC
        have hnotB : u ∉ triShellArm G b c a := Finset.disjoint_right.mp hdBC huC
        rw [ite_eq_right hnotA, ite_eq_right hnotB, ite_eq_left huC, hpC_on u huC, hSC]; ring
    have hkern := tshell_mplus_lift hG hab hbc hca (tshellMPlusArmVec G a b c) hsupp
      (by rw [hpa, hpb, hpc, hSA, hSB, hSC]; norm_num)
      (by rw [hpa, hpb, hSA, hSB]; norm_num)
      (by rw [hpb, hpc, hSB, hSC]; norm_num)
      (by rw [hpc, hpa, hSC, hSA]; norm_num) hz0
    exact ⟨hsum11, fun v => by have hv := hkern v; rw [hsum11] at hv; linarith only [hv]⟩
  have hvab := hv_lift hab hbc hca
  have hvac := hv_lift hca.symm hbc.symm hab.symm
  -- Outside arm balance `|N(v) ∩ A| = |N(v) ∩ B| = |N(v) ∩ C| = 2`, `|N(v) ∩ S36| = 6`
  have hout : ∀ v : V, v ∉ NT →
      (G.neighborFinset v ∩ A).card = 2 ∧
      (G.neighborFinset v ∩ B).card = 2 ∧
      (G.neighborFinset v ∩ C).card = 2 ∧
      (G.neighborFinset v ∩ S36).card = 6 := by
    intro v hvNT
    have hna : ¬ G.Adj v a := fun h => hvNT (by
      by_cases hvb : v = b
      · exact Finset.mem_union_left _ (by simp [hvb])
      · by_cases hvc : v = c
        · exact Finset.mem_union_left _ (by simp [hvc])
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨hvc, Finset.mem_erase.mpr ⟨hvb,
              (SimpleGraph.mem_neighborFinset G _ _).mpr h.symm⟩⟩))))
    have hnb : ¬ G.Adj v b := fun h => hvNT (by
      by_cases hvc : v = c
      · exact Finset.mem_union_left _ (by simp [hvc])
      · by_cases hva : v = a
        · exact Finset.mem_union_left _ (by simp [hva])
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨hva, Finset.mem_erase.mpr ⟨hvc,
              (SimpleGraph.mem_neighborFinset G _ _).mpr h.symm⟩⟩))))
    have hnc : ¬ G.Adj v c := fun h => hvNT (by
      by_cases hva : v = a
      · exact Finset.mem_union_left _ (by simp [hva])
      · by_cases hvb : v = b
        · exact Finset.mem_union_left _ (by simp [hvb])
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva,
              (SimpleGraph.mem_neighborFinset G _ _).mpr h.symm⟩⟩)))
    have hNv_noT : ∀ u ∈ G.neighborFinset v, u ≠ a ∧ u ≠ b ∧ u ≠ c := by
      intro u hu
      have huv := (SimpleGraph.mem_neighborFinset G _ _).mp hu
      exact ⟨fun h => hna (h ▸ huv), fun h => hnb (h ▸ huv), fun h => hnc (h ▸ huv)⟩
    have hpAv : tshellMPlusArmVec G a b c v = 0 := by
      have h1 : v ≠ a := fun h => hvNT (Finset.mem_union_left _ (by simp [h]))
      have h2 : v ≠ b := fun h => hvNT (Finset.mem_union_left _ (by simp [h]))
      have h3 : v ≠ c := fun h => hvNT (Finset.mem_union_left _ (by simp [h]))
      have h4 : v ∉ triShellArm G a b c := fun h => hvNT (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      unfold tshellMPlusArmVec; simp [h1, h2, h3, h4]
    have hsum_pA : ∑ u ∈ G.neighborFinset v, tshellMPlusArmVec G a b c u =
        ((G.neighborFinset v ∩ A).card : ℤ) := by
      have hpt : ∀ u ∈ G.neighborFinset v,
          tshellMPlusArmVec G a b c u = if u ∈ triShellArm G a b c then 1 else 0 := by
        intro u hu
        obtain ⟨h1, h2, h3⟩ := hNv_noT u hu
        unfold tshellMPlusArmVec; simp [h1, h2, h3]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hflt : (G.neighborFinset v).filter (fun u => u ∈ triShellArm G a b c) =
          G.neighborFinset v ∩ A := by
        ext u; simp [Finset.mem_filter, Finset.mem_inter, A]
      rw [hflt]
    have hA2 : (G.neighborFinset v ∩ A).card = 2 := by
      have h := hpA_lift.2 v
      rw [hpAv, hsum_pA] at h
      omega
    have hvabv : tshellArmDiffVec G a b c v = 0 := by
      have h1 : v ≠ a := fun h => hvNT (Finset.mem_union_left _ (by simp [h]))
      have h2 : v ≠ b := fun h => hvNT (Finset.mem_union_left _ (by simp [h]))
      have h3 : v ∉ triShellArm G a b c := fun h => hvNT (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have h4 : v ∉ triShellArm G b c a := fun h => hvNT (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      unfold tshellArmDiffVec; simp [h1, h2, h3, h4]
    have hsum_vab : ∑ u ∈ G.neighborFinset v, tshellArmDiffVec G a b c u =
        ((G.neighborFinset v ∩ A).card : ℤ) - ((G.neighborFinset v ∩ B).card : ℤ) := by
      have hpt : ∀ u ∈ G.neighborFinset v,
          tshellArmDiffVec G a b c u =
          (if u ∈ triShellArm G a b c then 1 else 0) -
          (if u ∈ triShellArm G b c a then 1 else 0) := by
        intro u hu
        obtain ⟨h1, h2, _⟩ := hNv_noT u hu
        unfold tshellArmDiffVec; simp [h1, h2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        mul_one, mul_one]
      have h1 : (G.neighborFinset v).filter (fun u => u ∈ triShellArm G a b c) =
          G.neighborFinset v ∩ A := by
        ext u; simp [Finset.mem_filter, Finset.mem_inter, A]
      have h2 : (G.neighborFinset v).filter (fun u => u ∈ triShellArm G b c a) =
          G.neighborFinset v ∩ B := by
        ext u; simp [Finset.mem_filter, Finset.mem_inter, B]
      rw [h1, h2]
    have hB2 : (G.neighborFinset v ∩ B).card = 2 := by
      have h := hvab.2 v
      rw [hvabv, hsum_vab] at h
      omega
    have huTv : tshellSumVec G a b c v = 0 := by
      have h1 : v ∉ ({a, b, c} : Finset V) := fun h => hvNT (Finset.mem_union_left _ h)
      have h2 : v ∉ triShell36 G a b c := fun h => hvNT (Finset.mem_union_right _ h)
      unfold tshellSumVec; simp [h1, h2]
    have hsum_uT : ∑ u ∈ G.neighborFinset v, tshellSumVec G a b c u =
        ((G.neighborFinset v ∩ S36).card : ℤ) := by
      have hpt : ∀ u ∈ G.neighborFinset v,
          tshellSumVec G a b c u = if u ∈ triShell36 G a b c then 1 else 0 := by
        intro u hu
        obtain ⟨h1, h2, h3⟩ := hNv_noT u hu
        unfold tshellSumVec; simp [h1, h2, h3]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hflt : (G.neighborFinset v).filter (fun u => u ∈ triShell36 G a b c) =
          G.neighborFinset v ∩ S36 := by
        ext u; simp [Finset.mem_filter, Finset.mem_inter, S36]
      rw [hflt]
    have hS6 : (G.neighborFinset v ∩ S36).card = 6 := by
      have h := huT_lift.2 v
      rw [huTv, hsum_uT] at h
      omega
    have hsplit_v : (G.neighborFinset v ∩ S36).card =
        (G.neighborFinset v ∩ A).card + (G.neighborFinset v ∩ B).card + (G.neighborFinset v ∩ C).card := by
      unfold S36 triShell36
      rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
        Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · exact hdAB.mono Finset.inter_subset_right Finset.inter_subset_right
      · exact Finset.disjoint_union_left.mpr
          ⟨hdCA.symm.mono Finset.inter_subset_right Finset.inter_subset_right,
           hdBC.mono Finset.inter_subset_right Finset.inter_subset_right⟩
    exact ⟨hA2, hB2, by omega, hS6⟩
  exact ⟨hvab, hvac, huT_lift, hpA_lift, hout⟩

/-- **Theorem 4 (`conway99_tshell_component_balance`, Headline `V5-9`):**
In **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)` (zero symmetry, zero `#L₂(3) = 0`), for
**ANY** triangle `T = {a, b, c}` and **ANY** `A₃₆`-closed subset `K ⊆ N(T) \ T`:
1. `w_K = s_K · 1_{S₃₆} - 12 · 1_K` has zero sum and is a global `λ = 3` eigenvector on ALL `99`
   vertices of `G`;
2. Every outside vertex `v ∈ V \ N[T]` satisfies **`2 * |N(v) ∩ K| = |K ∩ A|`** and
   **`6 * |N(v) ∩ K| = |K|`**! -/
theorem conway99_tshell_component_balance (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    {K : Finset V} (hK : IsShellClosed G a b c K) :
    let A := triShellArm G a b c
    let wK := tshellCompVec G a b c K
    (∑ x : V, wK x = 0) ∧
    (∀ v : V, 3 * wK v = ∑ u ∈ G.neighborFinset v, wK u) ∧
    (∀ v : V, v ∉ triShellClosed G a b c →
      2 * (G.neighborFinset v ∩ K).card = (K ∩ A).card ∧
      6 * (G.neighborFinset v ∩ K).card = K.card) := by
  intro A wK
  set sK : ℕ := (K ∩ triShellArm G a b c).card
  have hA12 := triShellArm_card hG hab hbc hca
  have hB12 := triShellArm_card hG hbc hca hab
  have hC12 := triShellArm_card hG hca hab hbc
  have hdAB := triShellArm_disjoint hG hab hbc hca
  have hdBC := triShellArm_disjoint hG hbc hca hab
  have hdCA := triShellArm_disjoint hG hca hab hbc
  have hdT := tri_disjoint_triShell36 hG hab hbc hca
  obtain ⟨eAB, eBC, hK3, _⟩ :=
    (conway99_tshell_3reg_and_component_arms hG hab hbc hca).2.2.2.2.2.2.1 K hK
  have hsupp : ∀ v : V, v ∉ triShellClosed G a b c → tshellCompVec G a b c K v = 0 := by
    intro v hv
    have h36 : v ∉ triShell36 G a b c := fun h => hv (Finset.mem_union_right _ h)
    have hvK : v ∉ K := fun h => h36 (hK.1 h)
    unfold tshellCompVec; simp [h36, hvK]
  have hwa : tshellCompVec G a b c K a = 0 := by
    have h36 : a ∉ triShell36 G a b c := fun h => Finset.disjoint_left.mp hdT (by simp) h
    have hvK : a ∉ K := fun h => h36 (hK.1 h)
    unfold tshellCompVec; simp [h36, hvK]
  have hwb : tshellCompVec G a b c K b = 0 := by
    have h36 : b ∉ triShell36 G a b c := fun h => Finset.disjoint_left.mp hdT (by simp) h
    have hvK : b ∉ K := fun h => h36 (hK.1 h)
    unfold tshellCompVec; simp [h36, hvK]
  have hwc : tshellCompVec G a b c K c = 0 := by
    have h36 : c ∉ triShell36 G a b c := fun h => Finset.disjoint_left.mp hdT (by simp) h
    have hvK : c ∉ K := fun h => h36 (hK.1 h)
    unfold tshellCompVec; simp [h36, hvK]
  have harm_sum : ∀ (X : Finset V), X ⊆ triShell36 G a b c → X.card = 12 → (K ∩ X).card = sK →
      ∑ u ∈ X, tshellCompVec G a b c K u = 0 := by
    intro X hXsub hX12 hKX
    have hpt : ∀ u ∈ X, tshellCompVec G a b c K u = (sK : ℤ) - (if u ∈ K then 12 else 0) :=
      fun u hu => by unfold tshellCompVec; rw [ite_eq_left (hXsub hu)]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hX12,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hflt : X.filter (fun u => u ∈ K) = K ∩ X := by
      ext u; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
    rw [hflt, hKX]; push_cast; ring
  have hSA : ∑ u ∈ triShellArm G a b c, tshellCompVec G a b c K u = 0 :=
    harm_sum (triShellArm G a b c)
      (fun u hu => Finset.mem_union_left _ (Finset.mem_union_left _ hu)) hA12 rfl
  have hSB : ∑ u ∈ triShellArm G b c a, tshellCompVec G a b c K u = 0 :=
    harm_sum (triShellArm G b c a)
      (fun u hu => Finset.mem_union_left _ (Finset.mem_union_right _ hu)) hB12 eAB.symm
  have hSC : ∑ u ∈ triShellArm G c a b, tshellCompVec G a b c K u = 0 :=
    harm_sum (triShellArm G c a b)
      (fun u hu => Finset.mem_union_right _ hu) hC12 (eBC.symm.trans eAB.symm)
  have hS_eq := (conway99_tshell_mminus_mplus_sos_psd hG hab hbc hca (tshellCompVec G a b c K)).1
  have hg1 := (global_sums_of_support (G := G) hsupp).1
  have hsum0 : ∑ x : V, tshellCompVec G a b c K x = 0 := by
    rw [hg1, hS_eq, hwa, hwb, hwc, hSA, hSB, hSC]; norm_num
  have hz_eq : ∀ u ∈ triShell36 G a b c,
      (if u ∈ triShellArm G a b c then 12 * tshellCompVec G a b c K u - ∑ w ∈ triShellArm G a b c, tshellCompVec G a b c K w
       else if u ∈ triShellArm G b c a then 12 * tshellCompVec G a b c K u - ∑ w ∈ triShellArm G b c a, tshellCompVec G a b c K w
       else if u ∈ triShellArm G c a b then 12 * tshellCompVec G a b c K u - ∑ w ∈ triShellArm G c a b, tshellCompVec G a b c K w
       else 0) = 12 * tshellCompVec G a b c K u := by
    intro u hu
    simp only [triShell36, Finset.mem_union] at hu
    rcases hu with (huA | huB) | huC
    · rw [ite_eq_left huA, hSA, sub_zero]
    · have hnotA : u ∉ triShellArm G a b c := Finset.disjoint_right.mp hdAB huB
      rw [ite_eq_right hnotA, ite_eq_left huB, hSB, sub_zero]
    · have hnotA : u ∉ triShellArm G a b c := Finset.disjoint_left.mp hdCA huC
      have hnotB : u ∉ triShellArm G b c a := Finset.disjoint_right.mp hdBC huC
      rw [ite_eq_right hnotA, ite_eq_right hnotB, ite_eq_left huC, hSC, sub_zero]
  have hkern9 := tshell_mminus_lift hG hab hbc hca (tshellCompVec G a b c K) hsupp
    (by rw [hwa, hwb, hwc, hSA, hSB, hSC]; norm_num)
    (by rw [hwa, hwb, hSA, hSB]; norm_num)
    (by rw [hwb, hwc, hSB, hSC]; norm_num)
    (by rw [hwc, hwa, hSC, hSA]; norm_num)
    (fun u hu v hv => by
      obtain ⟨huv, hv36⟩ := Finset.mem_inter.mp hv
      have huv' : G.Adj u v := (SimpleGraph.mem_neighborFinset G _ _).mp huv
      rw [hz_eq u hu, hz_eq v hv36]
      have hiff : u ∈ K ↔ v ∈ K := ⟨fun h => hK.2 u h v hv36 huv', fun h => hK.2 v h u hu huv'.symm⟩
      have hw_eq : tshellCompVec G a b c K u = tshellCompVec G a b c K v := by
        unfold tshellCompVec; rw [ite_eq_left hu, ite_eq_left hv36]
        by_cases h : u ∈ K
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun hv' => h (hiff.mpr hv'))]
      rw [hw_eq])
  have hkern : ∀ v : V, 3 * tshellCompVec G a b c K v =
      ∑ u ∈ G.neighborFinset v, tshellCompVec G a b c K u := fun v => by
    have hv := hkern9 v; rw [hsum0] at hv; linarith only [hv]
  have hout6 := (conway99_tshell_nullvectors_and_arm_balance hG hab hbc hca).2.2.2.2
  refine ⟨hsum0, hkern, fun v hvNT => ?_⟩
  have hwv : tshellCompVec G a b c K v = 0 := hsupp v hvNT
  have hkv := hkern v
  rw [hwv, mul_zero] at hkv
  have hsum_v : ∑ u ∈ G.neighborFinset v, tshellCompVec G a b c K u =
      ((G.neighborFinset v ∩ triShell36 G a b c).card : ℤ) * (sK : ℤ) -
      12 * ((G.neighborFinset v ∩ K).card : ℤ) := by
    unfold tshellCompVec
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 : (G.neighborFinset v).filter (fun u => u ∈ triShell36 G a b c) =
        G.neighborFinset v ∩ triShell36 G a b c := by
      ext u; simp [Finset.mem_filter, Finset.mem_inter]
    have h2 : (G.neighborFinset v).filter (fun u => u ∈ K) = G.neighborFinset v ∩ K := by
      ext u; simp [Finset.mem_filter, Finset.mem_inter]
    rw [h1, h2]; ring
  have h6 := (hout6 v hvNT).2.2.2
  rw [hsum_v, h6] at hkv
  have h2 : 2 * (G.neighborFinset v ∩ K).card = sK := by omega
  exact ⟨h2, by omega⟩

/-- **Corollary (`conway99_tshell_connectedComponent_balance`):**
Specialization of `conway99_tshell_component_balance` to every connected component `comp` of
`A₃₆ = G.induce (N(T) \ T)`: every outside vertex `v ∈ V \ N[T]` has at least `1` neighbor in
`comp` and satisfies `2 * |N(v) ∩ comp| = |comp ∩ A|` and `6 * |N(v) ∩ comp| = |comp|`. -/
theorem conway99_tshell_connectedComponent_balance (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (comp : (G.induce (triShell36 G a b c : Set V)).ConnectedComponent)
    {v : V} (hv : v ∉ triShellClosed G a b c) :
    let K := shellCompVerts G a b c comp
    2 * (G.neighborFinset v ∩ K).card = (K ∩ triShellArm G a b c).card ∧
    6 * (G.neighborFinset v ∩ K).card = K.card ∧
    1 ≤ (G.neighborFinset v ∩ K).card := by
  intro K
  have hcomp := (conway99_tshell_3reg_and_component_arms hG hab hbc hca).2.2.2.2.2.2.2 comp
  have hbal := (conway99_tshell_component_balance hG hab hbc hca hcomp.1).2.2 v hv
  have hge2 : 2 ≤ (K ∩ triShellArm G a b c).card := hcomp.2.1
  have h2 : 2 * (G.neighborFinset v ∩ K).card = (K ∩ triShellArm G a b c).card := hbal.1
  exact ⟨hbal.1, hbal.2, by omega⟩

end GlobalKernelAndComponentBalance

end Graphs.Conway99
