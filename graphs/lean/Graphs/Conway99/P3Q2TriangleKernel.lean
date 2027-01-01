import Graphs.Conway99.Case2Coclique
import Graphs.Conway99.K13MPlusKernel
import Graphs.Conway99.L23Class3B
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Universal `p = 3` `Q = 2` Triangle Kernel, `H#122` `1_T ∈ ker(M₋)`, Case-2 `K₃`-Freeness, and `g8[915]` `u₂₇⁺`

Formalizes the pure-`ℤ`/`ℚ` spectral kernel theorems unifying `p = 3` Case 1, `p = 3` Case 2,
and the `g8[915]` `M₊` dual kernel — **zero floating point, zero `√3`, zero `ℝ`, zero
`native_decide`, zero extra axioms**:

1. **Universal `3`-Orbit `Q = 2` Triangle `M₋` Kernel & `18`-Vertex `5`-Regular Kernel-Lift**
   (`conway99_three_indep_orbits_q2_triangle_kernel`,
   `conway99_subset18_edge_bound_and_kernel_lift`):
   - Any `3` pairwise-disjoint `3`-vertex independent sets `O₀, O₁, O₂` with pairwise cross-degree
     `2` form a `4`-regular `9`-vertex set `H = O₀ ∪ O₁ ∪ O₂`, so `conway99_mminus_indicator_fourReg9`
     immediately gives `1_H ∈ ker(M₋)` globally on all `99` vertices and
     `∀ v ∉ H, |N(v) ∩ O₀| + |N(v) ∩ O₁| + |N(v) ∩ O₂| = 1`.
   - Any `18`-vertex subset `T` of Conway-99 satisfies `∑_{u ∈ T} |N(u) ∩ T| ≤ 90` (`|E(T)| ≤ 45`),
     with equality **iff** `∀ v : V, |N(v) ∩ T| = if v ∈ T then 5 else 2` (`1_T ∈ ker(M₋)` globally).
2. **`p = 3` Case 1 (`P3Case1Frame`) `Q = 2` Triangle Kernel & `H#122` (`K_{3,3}`) `1_T ∈ ker(M₋)`**
   (`p3Case1_q2_triangle_kernel`, `p3Case1_tSet_edge_bound_and_threeReg_kernel`,
   `p3Case1_h122_tSet_kernel_global`):
   - For any `Q = 2` triangle `{u₀, u₁, u₂}` in `F.q2IGraph`, `1_H ∈ ker(M₋)` globally, forcing
     `Q[j, u₀] + Q[j, u₁] + Q[j, u₂] = 1` for every outside `I`-orbit `j` (every `Q = 2` triangle
     is an isolated `K₃` component of `F.q2IGraph`, hence `K₄`-free!) and
     `X[a, u₀] + X[a, u₁] + X[a, u₂] = 1` for every `T`-orbit `a : Fin 6`.
   - In every `P3Case1Frame`, `∑_{a : Fin 6} deg_{H_6}(a) ≤ 18` (`|E(H_6)| ≤ 9`), and whenever
     `H_6` is `3`-regular — instantiated directly to **`H#122 ≅ K_{3,3}`** — `1_{Tset} ∈ ker(M₋)`
     globally on all `99` vertices and every `I`-orbit `u : Fin 27` satisfies `∑_{a : Fin 6} X[a, u] = 2`.
3. **`p = 3` Case 2 (`Case2Frame`) Unconditional `Q = 2` `K₃`-Freeness**
   (`p3Case2_q2_triangle_outer_sum`, `p3Case2_q2_graph_k3_free`):
   - Any `Q = 2` triangle `{a, b, c}` on independent orbits forces `|N(F.fix 0) ∩ H| = 1`,
     contradicting `3 ∣ |N(F.fix 0) ∩ H|`; combined with `Case2Frame.cnSelf` on `T = {12, 13}`,
     the entire `32`-orbit `Q = 2` graph of **every `Case2Frame` is unconditionally `K₃`-free**.
4. **`g8[915]` Dual `M₊` Global Kernel `u₂₇⁺` & `dim ker(M₊|_{39}) ≥ 3`**
   (`conway99_g8915_u27Plus_kernel_global`, `conway99_g8915_mplus_s39_finrank_ge_three`):
   - Under strictly local no-`L₂(3)` on `H ≅ g8[915]`, `u₂₇⁺ = 1_RIM - 1_P + 1_{W₀}` satisfies
     `u₂₇⁻ + u₂₇⁺ = 7 · 1_H`, `∑ u₂₇⁺ = 11`, and **`M₊ u₂₇⁺ = 0` globally on all `99` vertices**
     (`4 u₂₇⁺(v) + (A u₂₇⁺)(v) = 2`).
   - Together with the closed-neighborhood `M₊` nullvectors at the unique `P`-edge `p* ~ q*`,
     proves **`3 ≤ Module.finrank ℚ (LinearMap.ker (g8915MPlusSubMat G S39).mulVecLin)`**.
-/

open scoped BigOperators Matrix
open Matrix SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Universal Pure-`ℤ` Spectral Kernel Lifts (`Q = 2` Triangle & `18`-Vertex `5`-Regular) -/

section UniversalP3Kernels

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Universal `3`-Orbit `Q = 2` Triangle `M₋` Kernel Theorem:**
In **ANY** Conway-99 graph `G`, if `O₀, O₁, O₂ : Finset V` are `3` pairwise-disjoint `3`-vertex
independent sets with pairwise degree `2` between every distinct pair (`|N(x) ∩ O_j| = 2`), then
`H := O₀ ∪ O₁ ∪ O₂` is a `4`-regular `9`-vertex subgraph, so `1_H ∈ ker(M₋)` globally on all `99`
vertices and every external vertex `v ∉ H` satisfies
`|N(v) ∩ O₀| + |N(v) ∩ O₁| + |N(v) ∩ O₂| = 1`. -/
theorem conway99_three_indep_orbits_q2_triangle_kernel (hG : IsConway99 G)
    {O₀ O₁ O₂ : Finset V}
    (hc0 : O₀.card = 3) (hc1 : O₁.card = 3) (hc2 : O₂.card = 3)
    (hd01 : Disjoint O₀ O₁) (hd02 : Disjoint O₀ O₂) (hd12 : Disjoint O₁ O₂)
    (hi0 : ∀ x ∈ O₀, (G.neighborFinset x ∩ O₀).card = 0)
    (hi1 : ∀ x ∈ O₁, (G.neighborFinset x ∩ O₁).card = 0)
    (hi2 : ∀ x ∈ O₂, (G.neighborFinset x ∩ O₂).card = 0)
    (hq01 : ∀ x ∈ O₀, (G.neighborFinset x ∩ O₁).card = 2)
    (hq02 : ∀ x ∈ O₀, (G.neighborFinset x ∩ O₂).card = 2)
    (hq10 : ∀ x ∈ O₁, (G.neighborFinset x ∩ O₀).card = 2)
    (hq12 : ∀ x ∈ O₁, (G.neighborFinset x ∩ O₂).card = 2)
    (hq20 : ∀ x ∈ O₂, (G.neighborFinset x ∩ O₀).card = 2)
    (hq21 : ∀ x ∈ O₂, (G.neighborFinset x ∩ O₁).card = 2) :
    let H : Finset V := O₀ ∪ O₁ ∪ O₂
    let f : V → ℤ := fun v => if v ∈ H then 1 else 0
    H.card = 9 ∧
    (∀ u ∈ H, (G.neighborFinset u ∩ H).card = 4) ∧
    (∑ v : V, f v = 9) ∧
    (∀ v : V, 9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + 9 = 0) ∧
    (∀ v : V, v ∉ H →
      (G.neighborFinset v ∩ O₀).card + (G.neighborFinset v ∩ O₁).card +
        (G.neighborFinset v ∩ O₂).card = 1) := by
  intro H f
  have hd01_2 : Disjoint (O₀ ∪ O₁) O₂ := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hH_card : H.card = 9 := by
    dsimp only [H]
    rw [Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01, hc0, hc1, hc2]
  have hsplit : ∀ v : V,
      (G.neighborFinset v ∩ H).card =
        (G.neighborFinset v ∩ O₀).card + (G.neighborFinset v ∩ O₁).card +
          (G.neighborFinset v ∩ O₂).card := by
    intro v
    dsimp only [H]
    rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr
          ⟨hd02.mono Finset.inter_subset_right Finset.inter_subset_right,
           hd12.mono Finset.inter_subset_right Finset.inter_subset_right⟩),
      Finset.card_union_of_disjoint
        (hd01.mono Finset.inter_subset_right Finset.inter_subset_right)]
  have hH_deg : ∀ u ∈ H, (G.neighborFinset u ∩ H).card = 4 := by
    intro u hu
    rw [hsplit u]
    rcases Finset.mem_union.mp hu with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · rw [hi0 u h0, hq01 u h0, hq02 u h0]
      · rw [hq10 u h1, hi1 u h1, hq12 u h1]
    · rw [hq20 u h2, hq21 u h2, hi2 u h2]
  obtain ⟨hf_sum, hf_ker, hf_ext⟩ := conway99_mminus_indicator_fourReg9 hG hH_card hH_deg
  exact ⟨hH_card, hH_deg, hf_sum, hf_ker, fun v hv => by rw [← hsplit v]; exact hf_ext v hv⟩

/-- **Universal Spectral `18`-Vertex Edge Bound & Tight-Subgraph `M₋` Kernel-Lift:**
For **ANY** Conway-99 graph `G` and **ANY** `18`-vertex subset `T : Finset V`:
1. `∑ u ∈ T, |N(u) ∩ T| ≤ 90` (every `18`-vertex induced subgraph of Conway-99 has `≤ 45` edges);
2. Equality `∑ u ∈ T, |N(u) ∩ T| = 90` holds **if and only if** `T` is `5`-regular AND every
   external vertex `v ∉ T` has **exact degree `2`** into `T`;
3. When equality holds, `1_T ∈ ker(M₋)` globally on all `99` vertices. -/
theorem conway99_subset18_edge_bound_and_kernel_lift (hG : IsConway99 G)
    {T : Finset V} (hT : T.card = 18) :
    let f : V → ℤ := fun v => if v ∈ T then 1 else 0
    (∑ u ∈ T, (G.neighborFinset u ∩ T).card) ≤ 90 ∧
    ((∑ u ∈ T, (G.neighborFinset u ∩ T).card) = 90 ↔
      ∀ v : V, (G.neighborFinset v ∩ T).card = if v ∈ T then 5 else 2) ∧
    ((∑ u ∈ T, (G.neighborFinset u ∩ T).card) = 90 →
      (∑ v : V, f v = 18) ∧
      (∀ v : V, 9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + 18 = 0)) := by
  intro f
  have hf_sum : ∑ v : V, f v = 18 := by
    dsimp only [f]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hflt : Finset.univ.filter (fun v : V => v ∈ T) = T := by ext v; simp
    rw [hflt, hT]; norm_num
  have hf_sq : ∑ v : V, f v * f v = 18 := by
    have hpt : ∀ v : V, f v * f v = f v := fun v => by dsimp only [f]; split_ifs <;> norm_num
    simp_rw [hpt]; exact hf_sum
  have hf_nb : ∀ v : V, ∑ u ∈ G.neighborFinset v, f u = ((G.neighborFinset v ∩ T).card : ℤ) := by
    intro v
    dsimp only [f]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hflt : (G.neighborFinset v).filter (fun u => u ∈ T) = G.neighborFinset v ∩ T := by
      ext u; simp
    rw [hflt]
  have hf_quad : ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u =
      ((∑ u ∈ T, (G.neighborFinset u ∩ T).card : ℕ) : ℤ) := by
    have hrow : ∀ v : V, ∑ u ∈ G.neighborFinset v, f v * f u =
        if v ∈ T then ((G.neighborFinset v ∩ T).card : ℤ) else 0 := by
      intro v
      rw [← Finset.mul_sum, hf_nb v]
      dsimp only [f]
      split_ifs <;> simp
    simp_rw [hrow]
    rw [← Finset.sum_filter]
    have hflt : Finset.univ.filter (fun v : V => v ∈ T) = T := by ext v; simp
    rw [hflt, Nat.cast_sum]
  obtain ⟨hpsd, hiff, _⟩ := conway99_mminus_psd_and_kernel_lift_int hG f
  rw [hf_sum, hf_sq, hf_quad] at hpsd hiff
  refine ⟨?_, ?_, ?_⟩
  · have hle : ((∑ u ∈ T, (G.neighborFinset u ∩ T).card : ℕ) : ℤ) ≤ 90 := by linarith
    exact_mod_cast hle
  · constructor
    · intro heq v
      have h0 : 9 * (3 * (18 : ℤ) - ((∑ u ∈ T, (G.neighborFinset u ∩ T).card : ℕ) : ℤ)) +
          18 * 18 = 0 := by
        rw [heq]; norm_num
      have hrow := hiff.mp h0 v
      rw [hf_nb v] at hrow
      dsimp only [f] at hrow
      by_cases hv : v ∈ T
      · simp only [hv, ↓reduceIte] at hrow ⊢
        have h5 : ((G.neighborFinset v ∩ T).card : ℤ) = 5 := by linarith
        exact_mod_cast h5
      · simp only [hv, ↓reduceIte] at hrow ⊢
        have h2 : ((G.neighborFinset v ∩ T).card : ℤ) = 2 := by linarith
        exact_mod_cast h2
    · intro hall
      have hsum : ∑ u ∈ T, (G.neighborFinset u ∩ T).card = ∑ _u ∈ T, 5 :=
        Finset.sum_congr rfl fun u hu => by simpa [hu] using hall u
      rw [hsum, Finset.sum_const, smul_eq_mul, hT]
  · intro heq
    have h0 : 9 * (3 * (18 : ℤ) - ((∑ u ∈ T, (G.neighborFinset u ∩ T).card : ℕ) : ℤ)) +
        18 * 18 = 0 := by
      rw [heq]; norm_num
    exact ⟨hf_sum, hiff.mp h0⟩

end UniversalP3Kernels

/-! ### Section 2: `p = 3` Case 1 (`P3Case1Frame`) — `Q = 2` Triangle Kernel & `H#122` `1_T ∈ ker(M₋)` -/

section P3Case1Kernels

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {g : G ≃g G}

/-- Quotient adjacency count `Q[u, v] = |N(iVert u 0) ∩ iOrbit v|` between independent orbits
`u, v : Fin 27` in a `P3Case1Frame`. -/
def P3Case1Frame.qII (F : P3Case1Frame G g) (u v : Fin 27) : ℕ :=
  (G.neighborFinset (F.iVert u 0) ∩ F.iOrbit v).card

/-- Cross-block quotient count `X[a, u] = |N(tVert a 0) ∩ iOrbit u|` between triangle orbit
`a : Fin 6` and independent orbit `u : Fin 27` in a `P3Case1Frame`. -/
def P3Case1Frame.qTI (F : P3Case1Frame G g) (a : Fin 6) (u : Fin 27) : ℕ :=
  (G.neighborFinset (F.tVert a 0) ∩ F.iOrbit u).card

/-- The `18`-vertex union `Tset = ⋃_{a : Fin 6} tOrbit a` of all `6` triangle orbits. -/
def P3Case1Frame.tSet (F : P3Case1Frame G g) : Finset V :=
  (Finset.univ : Finset (Fin 6)).biUnion F.tOrbit

instance P3Case1Frame.decidableRelH6Graph (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1) :
    DecidableRel (F.h6Graph hg3).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ ∃ _ : Fin 3, _))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma p3_g_pow_add (hg3 : g ^ 3 = 1) (r s : Fin 3) (v : V) :
    (g ^ r.val) ((g ^ s.val) v) = (g ^ (r + s).val) v := by
  have h : g ^ (r.val + s.val) = g ^ (r + s).val := by
    rw [Fin.val_add, ← Nat.div_add_mod (r.val + s.val) 3, pow_add, pow_mul, hg3, one_pow, one_mul]
    rw [Nat.div_add_mod]
  change (g ^ r.val * g ^ s.val) v = _
  rw [← pow_add, h]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma p3_g_pow_shift_adj (hg3 : g ^ 3 = 1) (r s k : Fin 3) (x y : V) :
    G.Adj ((g ^ r.val) x) ((g ^ s.val) y) ↔
      G.Adj ((g ^ (r + k).val) x) ((g ^ (s + k).val) y) := by
  rw [← (g ^ k.val).map_rel_iff, p3_g_pow_add hg3, p3_g_pow_add hg3, add_comm k r, add_comm k s]

omit [DecidableRel G.Adj] in
private lemma P3Case1Frame.iOrbit_card (F : P3Case1Frame G g) (u : Fin 27) :
    (F.iOrbit u).card = 3 := by
  rw [P3Case1Frame.iOrbit, Finset.card_image_of_injective _ (fun _ _ h => (F.iVert_inj h).2),
    Finset.card_univ, Fintype.card_fin]

omit [DecidableRel G.Adj] in
private lemma P3Case1Frame.tOrbit_card (F : P3Case1Frame G g) (a : Fin 6) :
    (F.tOrbit a).card = 3 := by
  rw [P3Case1Frame.tOrbit, Finset.card_image_of_injective _ (fun _ _ h => (F.tVert_inj h).2),
    Finset.card_univ, Fintype.card_fin]

omit [DecidableRel G.Adj] in
private lemma P3Case1Frame.iOrbit_disjoint (F : P3Case1Frame G g) {u v : Fin 27} (huv : u ≠ v) :
    Disjoint (F.iOrbit u) (F.iOrbit v) := by
  rw [Finset.disjoint_left]; intro w h1 h2
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
  exact huv (F.iVert_inj h).1.symm

omit [DecidableRel G.Adj] in
private lemma P3Case1Frame.tOrbit_disjoint (F : P3Case1Frame G g) {a b : Fin 6} (hab : a ≠ b) :
    Disjoint (F.tOrbit a) (F.tOrbit b) := by
  rw [Finset.disjoint_left]; intro w h1 h2
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
  exact hab (F.tVert_inj h).1.symm

private lemma P3Case1Frame.qII_eq_filter_card (F : P3Case1Frame G g) (u v : Fin 27) :
    F.qII u v = (Finset.univ.filter fun s : Fin 3 => G.Adj (F.iVert u 0) (F.iVert v s)).card := by
  rw [P3Case1Frame.qII]
  refine (Finset.card_bij (fun s _ => F.iVert v s) ?_
    (fun _ _ _ _ h => (F.iVert_inj h).2) ?_).symm
  · intro s hs
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hs).2,
       Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · intro w hw
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
    exact ⟨s, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1⟩,
      rfl⟩

private lemma P3Case1Frame.qII_shift_inv (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    (u v : Fin 27) (r : Fin 3) :
    (G.neighborFinset (F.iVert u r) ∩ F.iOrbit v).card = F.qII u v := by
  rw [F.qII_eq_filter_card]
  refine (Finset.card_bij (fun s _ => F.iVert v (s + r)) ?_
    (fun _ _ _ _ h => add_right_cancel (F.iVert_inj h).2) ?_).symm
  · intro s hs
    have hadj := (p3_g_pow_shift_adj hg3 0 s r (F.iRep u) (F.iRep v)).mp
      (Finset.mem_filter.mp hs).2
    rw [zero_add] at hadj
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj,
       Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · intro w hw
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
    have hadj := (p3_g_pow_shift_adj hg3 r s (-r) (F.iRep u) (F.iRep v)).mp
      ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1)
    rw [add_neg_cancel] at hadj
    refine ⟨s + -r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
    simp [P3Case1Frame.iVert, add_assoc]

private lemma P3Case1Frame.iVert_inter_tOrbit_card (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    (u : Fin 27) (a : Fin 6) :
    (G.neighborFinset (F.iVert u 0) ∩ F.tOrbit a).card = F.qTI a u := by
  rw [P3Case1Frame.qTI]
  refine Finset.card_bij
    (fun w hw => F.iVert u (-(Classical.choose (Finset.mem_image.mp (Finset.mem_inter.mp hw).2))))
    ?_ ?_ ?_
  · intro w hw
    set s := Classical.choose (Finset.mem_image.mp (Finset.mem_inter.mp hw).2)
    have hs : F.tVert a s = w := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp hw).2)).2
    have hadj : G.Adj (F.iVert u 0) (F.tVert a s) :=
      hs.symm ▸ (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1
    have hadj' := (p3_g_pow_shift_adj hg3 0 s (-s) (F.iRep u) (F.tRep a)).mp hadj
    rw [zero_add, add_neg_cancel] at hadj'
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj'.symm,
       Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    have hs1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp hw₁).2)).2
    have hs2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp hw₂).2)).2
    have hneg : -(Classical.choose (Finset.mem_image.mp (Finset.mem_inter.mp hw₁).2)) =
        -(Classical.choose (Finset.mem_image.mp (Finset.mem_inter.mp hw₂).2)) :=
      (F.iVert_inj heq).2
    rw [← hs1, ← hs2, neg_inj.mp hneg]
  · intro y hy
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
    have hadj : G.Adj (F.tVert a 0) (F.iVert u s) :=
      (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hy).1
    have hadj' := (p3_g_pow_shift_adj hg3 0 s (-s) (F.tRep a) (F.iRep u)).mp hadj
    rw [zero_add, add_neg_cancel] at hadj'
    have hmem : F.tVert a (-s) ∈ G.neighborFinset (F.iVert u 0) ∩ F.tOrbit a :=
      Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj'.symm,
         Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    refine ⟨F.tVert a (-s), hmem, ?_⟩
    have hch := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp hmem).2)).2
    have hseq : Classical.choose (Finset.mem_image.mp (Finset.mem_inter.mp hmem).2) = -s :=
      (F.tVert_inj hch).2
    rw [hseq, neg_neg]

/-- **Case-1 `Q = 2` Triangle Global `M₋` Kernel & Isolated-`K₃` (`K₄`-Free) Theorem:**
For **ANY** `Q = 2` triangle `{u₀, u₁, u₂}` in `F.q2IGraph` of a `P3Case1Frame`:
1. `H = F.iOrbit u₀ ∪ F.iOrbit u₁ ∪ F.iOrbit u₂` satisfies `|H| = 9` and `1_H ∈ ker(M₋)` globally
   on all `99` vertices;
2. Every outside independent orbit `j ∉ {u₀, u₁, u₂}` satisfies
   **`F.qII j u₀ + F.qII j u₁ + F.qII j u₂ = 1`**;
3. Consequently, `{u₀, u₁, u₂}` is an **isolated `K₃` component** of `F.q2IGraph` (no `j ∉ {u₀, u₁, u₂}`
   is `Q = 2`-adjacent to any of `u₀, u₁, u₂`; in particular `F.q2IGraph` is `K₄`-free);
4. Every triangle orbit `a : Fin 6` satisfies **`F.qTI a u₀ + F.qTI a u₁ + F.qTI a u₂ = 1`**. -/
theorem p3Case1_q2_triangle_kernel (hG : IsConway99 G) (F : P3Case1Frame G g)
    (hg3 : g ^ 3 = 1) {u₀ u₁ u₂ : Fin 27}
    (ha01 : (F.q2IGraph hg3).Adj u₀ u₁) (ha12 : (F.q2IGraph hg3).Adj u₁ u₂)
    (ha02 : (F.q2IGraph hg3).Adj u₀ u₂) :
    let H : Finset V := F.iOrbit u₀ ∪ F.iOrbit u₁ ∪ F.iOrbit u₂
    let f : V → ℤ := fun v => if v ∈ H then 1 else 0
    H.card = 9 ∧
    (∑ v : V, f v = 9) ∧
    (∀ v : V, 9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + 9 = 0) ∧
    (∀ j : Fin 27, j ≠ u₀ → j ≠ u₁ → j ≠ u₂ → F.qII j u₀ + F.qII j u₁ + F.qII j u₂ = 1) ∧
    (∀ j : Fin 27, j ≠ u₀ → j ≠ u₁ → j ≠ u₂ →
      ¬ (F.q2IGraph hg3).Adj j u₀ ∧ ¬ (F.q2IGraph hg3).Adj j u₁ ∧ ¬ (F.q2IGraph hg3).Adj j u₂) ∧
    (∀ a : Fin 6, F.qTI a u₀ + F.qTI a u₁ + F.qTI a u₂ = 1) := by
  intro H f
  have hi_zero : ∀ u : Fin 27, ∀ x ∈ F.iOrbit u, (G.neighborFinset x ∩ F.iOrbit u).card = 0 := by
    intro u x hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
    exact F.iVert_nadj_self hg3 u r s
      ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hy).1)
  have hq2_deg : ∀ {u v : Fin 27}, (F.q2IGraph hg3).Adj u v →
      ∀ x ∈ F.iOrbit u, (G.neighborFinset x ∩ F.iOrbit v).card = 2 := by
    intro u v huv x hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    rw [F.qII_shift_inv hg3 u v r, F.qII_eq_filter_card]
    exact huv.2
  obtain ⟨hH_card, _, hf_sum, hf_ker, hf_ext⟩ :=
    conway99_three_indep_orbits_q2_triangle_kernel hG
      (F.iOrbit_card u₀) (F.iOrbit_card u₁) (F.iOrbit_card u₂)
      (F.iOrbit_disjoint ha01.1) (F.iOrbit_disjoint ha02.1) (F.iOrbit_disjoint ha12.1)
      (hi_zero u₀) (hi_zero u₁) (hi_zero u₂)
      (hq2_deg ha01) (hq2_deg ha02)
      (hq2_deg ha01.symm) (hq2_deg ha12)
      (hq2_deg ha02.symm) (hq2_deg ha12.symm)
  have hI_sum : ∀ j : Fin 27, j ≠ u₀ → j ≠ u₁ → j ≠ u₂ →
      F.qII j u₀ + F.qII j u₁ + F.qII j u₂ = 1 := by
    intro j hj0 hj1 hj2
    have hnotH : F.iVert j 0 ∉ H := by
      intro hm
      rcases Finset.mem_union.mp hm with h01 | h2
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h0; exact hj0 (F.iVert_inj h).1.symm
        · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1; exact hj1 (F.iVert_inj h).1.symm
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; exact hj2 (F.iVert_inj h).1.symm
    exact hf_ext (F.iVert j 0) hnotH
  have hI_iso : ∀ j : Fin 27, j ≠ u₀ → j ≠ u₁ → j ≠ u₂ →
      ¬ (F.q2IGraph hg3).Adj j u₀ ∧ ¬ (F.q2IGraph hg3).Adj j u₁ ∧ ¬ (F.q2IGraph hg3).Adj j u₂ := by
    intro j hj0 hj1 hj2
    have h1 := hI_sum j hj0 hj1 hj2
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h2 : F.qII j u₀ = 2 := by rw [F.qII_eq_filter_card]; exact h.2
      omega
    · have h2 : F.qII j u₁ = 2 := by rw [F.qII_eq_filter_card]; exact h.2
      omega
    · have h2 : F.qII j u₂ = 2 := by rw [F.qII_eq_filter_card]; exact h.2
      omega
  have hT_sum : ∀ a : Fin 6, F.qTI a u₀ + F.qTI a u₁ + F.qTI a u₂ = 1 := by
    intro a
    have hnotH : F.tVert a 0 ∉ H := by
      intro hm
      rcases Finset.mem_union.mp hm with h01 | h2
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · obtain ⟨s, _, h⟩ := Finset.mem_image.mp h0; exact F.tVert_ne_iVert a u₀ 0 s h.symm
        · obtain ⟨s, _, h⟩ := Finset.mem_image.mp h1; exact F.tVert_ne_iVert a u₁ 0 s h.symm
      · obtain ⟨s, _, h⟩ := Finset.mem_image.mp h2; exact F.tVert_ne_iVert a u₂ 0 s h.symm
    exact hf_ext (F.tVert a 0) hnotH
  exact ⟨hH_card, hf_sum, hf_ker, hI_sum, hI_iso, hT_sum⟩

/-- **Case-1 `18`-Vertex `T`-Block Spectral Bound & `3`-Regular `H_6` Global `M₋` Kernel:**
In **ANY** `P3Case1Frame G g`:
1. `|F.tSet| = 18`;
2. `∑ a : Fin 6, deg_{H_6}(a) ≤ 18` (`|E(H_6)| ≤ 9`, spectral bound from `conway99_subset18_edge_bound_and_kernel_lift`);
3. Whenever `H_6` is `3`-regular (`∀ a : Fin 6, deg_{H_6}(a) = 3`), `1_{F.tSet} ∈ ker(M₋)`
   globally on all `99` vertices, every `v ∈ V` has `|N(v) ∩ F.tSet| = if v ∈ F.tSet then 5 else 2`,
   and every independent orbit `u : Fin 27` has exact column sum **`∑ a : Fin 6, F.qTI a u = 2`**. -/
theorem p3Case1_tSet_edge_bound_and_threeReg_kernel (hG : IsConway99 G) (F : P3Case1Frame G g)
    (hg3 : g ^ 3 = 1) :
    F.tSet.card = 18 ∧
    (∑ a : Fin 6, ((F.h6Graph hg3).neighborFinset a).card) ≤ 18 ∧
    ((∀ a : Fin 6, ((F.h6Graph hg3).neighborFinset a).card = 3) →
      let f : V → ℤ := fun v => if v ∈ F.tSet then 1 else 0
      (∑ v : V, f v = 18) ∧
      (∀ v : V, 9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + 18 = 0) ∧
      (∀ v : V, (G.neighborFinset v ∩ F.tSet).card = if v ∈ F.tSet then 5 else 2) ∧
      (∀ u : Fin 27, ∑ a : Fin 6, F.qTI a u = 2)) := by
  have hpw : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint F.tOrbit :=
    fun _ _ _ _ hne => F.tOrbit_disjoint hne
  have hT_card : F.tSet.card = 18 := by
    rw [P3Case1Frame.tSet, Finset.card_biUnion hpw,
      Finset.sum_congr rfl fun a _ => F.tOrbit_card a,
      Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
  -- For `b ≠ a`, `|N(tVert a r) ∩ tOrbit b| = if H_6.Adj a b then 1 else 0`
  have hcross_card : ∀ (a b : Fin 6) (r : Fin 3), a ≠ b →
      (G.neighborFinset (F.tVert a r) ∩ F.tOrbit b).card =
        if (F.h6Graph hg3).Adj a b then 1 else 0 := by
    intro a b r hab
    have hshift : (G.neighborFinset (F.tVert a r) ∩ F.tOrbit b).card =
        (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert a 0) (F.tVert b s)).card := by
      refine (Finset.card_bij (fun s _ => F.tVert b (s + r)) ?_
        (fun _ _ _ _ h => add_right_cancel (F.tVert_inj h).2) ?_).symm
      · intro s hs
        have hadj := (p3_g_pow_shift_adj hg3 0 s r (F.tRep a) (F.tRep b)).mp
          (Finset.mem_filter.mp hs).2
        rw [zero_add] at hadj
        exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj,
           Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · intro w hw
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
        have hadj := (p3_g_pow_shift_adj hg3 r s (-r) (F.tRep a) (F.tRep b)).mp
          ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1)
        rw [add_neg_cancel] at hadj
        refine ⟨s + -r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
        simp [P3Case1Frame.tVert, add_assoc]
    rw [hshift]
    have hle1 : (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert a 0) (F.tVert b s)).card ≤ 1 :=
      F.tVert_adj_card_le_one hG hg3 a (F.tRep b) (F.tVert_notMem_other hab)
    by_cases hadj : (F.h6Graph hg3).Adj a b
    · rw [ite_eq_left hadj]
      obtain ⟨_, s, hs⟩ := hadj
      have hpos : 0 < (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert a 0) (F.tVert b s)).card :=
        Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
      omega
    · rw [ite_eq_right hadj, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs
      exact hadj ⟨hab, s, (Finset.mem_filter.mp hs).2⟩
  -- For any `tVert a r`, `|N(tVert a r) ∩ tOrbit a| = 2`
  have hself_card : ∀ (a : Fin 6) (r : Fin 3),
      (G.neighborFinset (F.tVert a r) ∩ F.tOrbit a).card = 2 := by
    intro a r
    have hbij : (G.neighborFinset (F.tVert a r) ∩ F.tOrbit a).card =
        (Finset.univ.filter fun s : Fin 3 => r ≠ s).card := by
      refine (Finset.card_bij (fun s _ => F.tVert a s) ?_
        (fun _ _ _ _ h => (F.tVert_inj h).2) ?_).symm
      · intro s hs
        exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
              ((F.tVert_adj_self hg3 a).mpr (Finset.mem_filter.mp hs).2),
           Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · intro w hw
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
        exact ⟨s, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,
           (F.tVert_adj_self hg3 a).mp ((SimpleGraph.mem_neighborFinset G _ _).mp
             (Finset.mem_inter.mp hw).1)⟩, rfl⟩
    rw [hbij]
    exact (by decide : ∀ k : Fin 3, (Finset.univ.filter fun s : Fin 3 => k ≠ s).card = 2) r
  -- For any `tVert a r`, `|N(tVert a r) ∩ F.tSet| = 2 + deg_{H_6}(a)`
  have hdeg_T : ∀ (a : Fin 6) (r : Fin 3),
      (G.neighborFinset (F.tVert a r) ∩ F.tSet).card =
        2 + ((F.h6Graph hg3).neighborFinset a).card := by
    intro a r
    have hdisj : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
        (fun b => G.neighborFinset (F.tVert a r) ∩ F.tOrbit b) :=
      fun _ _ _ _ hne => (F.tOrbit_disjoint hne).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [P3Case1Frame.tSet, Finset.inter_biUnion, Finset.card_biUnion hdisj,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hself_card a r]
    congr 1
    have hsum : ∑ b ∈ Finset.univ.erase a, (G.neighborFinset (F.tVert a r) ∩ F.tOrbit b).card =
        ∑ b ∈ Finset.univ.erase a, if (F.h6Graph hg3).Adj a b then 1 else 0 :=
      Finset.sum_congr rfl fun b hb => hcross_card a b r (Finset.mem_erase.mp hb).1.symm
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.1.symm, h⟩⟩
  -- Total internal degree sum `∑_{u ∈ F.tSet} |N(u) ∩ F.tSet| = 36 + 3 * ∑_{a : Fin 6} deg_{H_6}(a)`
  have hsum_T : ∑ u ∈ F.tSet, (G.neighborFinset u ∩ F.tSet).card =
      36 + 3 * ∑ a : Fin 6, ((F.h6Graph hg3).neighborFinset a).card := by
    have hbi : ∑ u ∈ F.tSet, (G.neighborFinset u ∩ F.tSet).card =
        ∑ a : Fin 6, ∑ u ∈ F.tOrbit a, (G.neighborFinset u ∩ F.tSet).card :=
      Finset.sum_biUnion hpw
    rw [hbi]
    have horb : ∀ a : Fin 6,
        ∑ u ∈ F.tOrbit a, (G.neighborFinset u ∩ F.tSet).card =
          3 * (2 + ((F.h6Graph hg3).neighborFinset a).card) := by
      intro a
      rw [P3Case1Frame.tOrbit, Finset.sum_image (fun _ _ _ _ h => (F.tVert_inj h).2),
        Finset.sum_congr rfl fun r _ => hdeg_T a r,
        Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun a _ => horb a, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
    ring
  obtain ⟨hle90, hiff90, hker90⟩ := conway99_subset18_edge_bound_and_kernel_lift hG hT_card
  rw [hsum_T] at hle90 hiff90 hker90
  refine ⟨hT_card, by omega, fun hreg => ?_⟩
  have hsum18 : ∑ a : Fin 6, ((F.h6Graph hg3).neighborFinset a).card = 18 := by
    rw [Finset.sum_congr rfl fun a _ => hreg a, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_fin]
  have h90 : 36 + 3 * ∑ a : Fin 6, ((F.h6Graph hg3).neighborFinset a).card = 90 := by omega
  obtain ⟨hf_sum, hf_ker⟩ := hker90 h90
  have hall := hiff90.mp h90
  refine ⟨hf_sum, hf_ker, hall, fun u => ?_⟩
  have hnotT : F.iVert u 0 ∉ F.tSet := by
    intro hm
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨s, _, h⟩ := Finset.mem_image.mp ha
    exact F.tVert_ne_iVert a u s 0 h
  have hu2 : (G.neighborFinset (F.iVert u 0) ∩ F.tSet).card = 2 := by
    simpa [hnotT] using hall (F.iVert u 0)
  have hdisj : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
      (fun a => G.neighborFinset (F.iVert u 0) ∩ F.tOrbit a) :=
    fun _ _ _ _ hne => (F.tOrbit_disjoint hne).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [P3Case1Frame.tSet, Finset.inter_biUnion, Finset.card_biUnion hdisj] at hu2
  rw [← hu2]
  exact Finset.sum_congr rfl fun a _ => (F.iVert_inter_tOrbit_card hg3 u a).symm

/-- **Concrete `H#122` (`K_{3,3}`) Global `M₋` Kernel & `X`-Column-Sum `= 2` Theorem:**
Whenever `F.h6Graph hg3 ≃g h122Graph` (`K_{3,3}`), the `18`-vertex `T`-block indicator
`1_{F.tSet}` lies in `ker(M₋)` globally on all `99` vertices and every independent orbit
`u : Fin 27` has exact cross-block degree sum **`∑ a : Fin 6, F.qTI a u = 2`**. -/
theorem p3Case1_h122_tSet_kernel_global (hG : IsConway99 G) (F : P3Case1Frame G g)
    (hg3 : g ^ 3 = 1) (e : F.h6Graph hg3 ≃g h122Graph) :
    let f : V → ℤ := fun v => if v ∈ F.tSet then 1 else 0
    (∀ a : Fin 6, ((F.h6Graph hg3).neighborFinset a).card = 3) ∧
    (∑ v : V, f v = 18) ∧
    (∀ v : V, 9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + 18 = 0) ∧
    (∀ v : V, (G.neighborFinset v ∩ F.tSet).card = if v ∈ F.tSet then 5 else 2) ∧
    (∀ u : Fin 27, ∑ a : Fin 6, F.qTI a u = 2) := by
  intro f
  have h122_reg : ∀ x : Fin 6, (h122Graph.neighborFinset x).card = 3 := by decide
  have hreg : ∀ a : Fin 6, ((F.h6Graph hg3).neighborFinset a).card = 3 := by
    intro a
    rw [← h122_reg (e a)]
    refine Finset.card_bij (fun b _ => e b) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro b hb
      exact (SimpleGraph.mem_neighborFinset h122Graph _ _).mpr
        (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hb))
    · intro y hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      have hrel : h122Graph.Adj (e a) (e (e.symm y)) := by
        simpa using (SimpleGraph.mem_neighborFinset h122Graph _ _).mp hy
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (e.map_rel_iff.mp hrel)
  obtain ⟨hf_sum, hf_ker, hall, hcol⟩ :=
    (p3Case1_tSet_edge_bound_and_threeReg_kernel hG F hg3).2.2 hreg
  exact ⟨hreg, hf_sum, hf_ker, hall, hcol⟩

end P3Case1Kernels

/-! ### Section 3: `p = 3` Case 2 (`Case2Frame`) — `Q = 2` Triangle Kernel & Unconditional `K₃`-Freeness -/

section P3Case2Kernels

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {g : G ≃g G}

/-- **Case-2 `Q = 2` Triangle Global `M₋` Kernel & Outer-Sum Identity:**
In ANY `Case2Frame G g`, if `a, b, c : Fin 32` are `3` pairwise-distinct independent orbits
(none in `T = {12, 13}`) with pairwise `Q = 2`, then `H := F.orb a ∪ F.orb b ∪ F.orb c`
satisfies `1_H ∈ ker(M₋)` globally, `F.Q j a + F.Q j b + F.Q j c = 1` for every outside orbit
`j ∉ {a, b, c}`, and `|N(F.fix r) ∩ H| = 1` for every fixed vertex `r : Fin 3`. -/
theorem p3Case2_q2_triangle_outer_sum (F : Case2Frame G g) {a b c : Fin 32}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (haI : ¬ (a.val = 12 ∨ a.val = 13))
    (hbI : ¬ (b.val = 12 ∨ b.val = 13))
    (hcI : ¬ (c.val = 12 ∨ c.val = 13))
    (hqab : F.Q a b = 2) (hqbc : F.Q b c = 2) (hqac : F.Q a c = 2) :
    let H : Finset V := F.orb a ∪ F.orb b ∪ F.orb c
    let f : V → ℤ := fun v => if v ∈ H then 1 else 0
    H.card = 9 ∧
    (∑ v : V, f v = 9) ∧
    (∀ v : V, 9 * (3 * f v - ∑ u ∈ G.neighborFinset v, f u) + 9 = 0) ∧
    (∀ j : Fin 32, j ≠ a → j ≠ b → j ≠ c → F.Q j a + F.Q j b + F.Q j c = 1) ∧
    (∀ r : Fin 3, (G.neighborFinset (F.fix r) ∩ H).card = 1) := by
  intro H f
  have hind : ∀ {i : Fin 32}, ¬ (i.val = 12 ∨ i.val = 13) →
      ∀ x ∈ F.orb i, (G.neighborFinset x ∩ F.orb i).card = 0 := by
    intro i hi x hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    rw [F.Q_shift_inv i i r, F.Q_diag i, ite_eq_right hi]
  have hdeg2 : ∀ {i j : Fin 32}, F.Q i j = 2 →
      ∀ x ∈ F.orb i, (G.neighborFinset x ∩ F.orb j).card = 2 := by
    intro i j hij x hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    rw [F.Q_shift_inv i j r, hij]
  obtain ⟨hH_card, _, hf_sum, hf_ker, hf_ext⟩ :=
    conway99_three_indep_orbits_q2_triangle_kernel F.hG
      (F.orb_card a) (F.orb_card b) (F.orb_card c)
      (F.orb_disjoint hab) (F.orb_disjoint hac) (F.orb_disjoint hbc)
      (hind haI) (hind hbI) (hind hcI)
      (hdeg2 hqab) (hdeg2 hqac)
      (hdeg2 (F.Q_symm b a ▸ hqab)) (hdeg2 hqbc)
      (hdeg2 (F.Q_symm c a ▸ hqac)) (hdeg2 (F.Q_symm c b ▸ hqbc))
  have hj_sum : ∀ j : Fin 32, j ≠ a → j ≠ b → j ≠ c → F.Q j a + F.Q j b + F.Q j c = 1 := by
    intro j hja hjb hjc
    have hnotH : F.orbVert j 0 ∉ H := by
      intro hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases Finset.mem_union.mp h1 with ha' | hb'
        · obtain ⟨_, _, h⟩ := Finset.mem_image.mp ha'; exact hja (F.orbVert_inj h).1.symm
        · obtain ⟨_, _, h⟩ := Finset.mem_image.mp hb'; exact hjb (F.orbVert_inj h).1.symm
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; exact hjc (F.orbVert_inj h).1.symm
    exact hf_ext (F.orbVert j 0) hnotH
  have hfix_one : ∀ r : Fin 3, (G.neighborFinset (F.fix r) ∩ H).card = 1 := by
    intro r
    have hnotH : F.fix r ∉ H := by
      intro hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases Finset.mem_union.mp h1 with ha' | hb'
        · obtain ⟨s, _, h⟩ := Finset.mem_image.mp ha'; exact F.fix_ne_orbVert r a s h.symm
        · obtain ⟨s, _, h⟩ := Finset.mem_image.mp hb'; exact F.fix_ne_orbVert r b s h.symm
      · obtain ⟨s, _, h⟩ := Finset.mem_image.mp h2; exact F.fix_ne_orbVert r c s h.symm
    have hsplit : (G.neighborFinset (F.fix r) ∩ H).card =
        (G.neighborFinset (F.fix r) ∩ F.orb a).card +
          (G.neighborFinset (F.fix r) ∩ F.orb b).card +
          (G.neighborFinset (F.fix r) ∩ F.orb c).card := by
      dsimp only [H]
      rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
        Finset.card_union_of_disjoint
          (Finset.disjoint_union_left.mpr
            ⟨(F.orb_disjoint hac).mono Finset.inter_subset_right Finset.inter_subset_right,
             (F.orb_disjoint hbc).mono Finset.inter_subset_right Finset.inter_subset_right⟩),
        Finset.card_union_of_disjoint
          ((F.orb_disjoint hab).mono Finset.inter_subset_right Finset.inter_subset_right)]
    rw [hsplit]
    exact hf_ext (F.fix r) hnotH
  exact ⟨hH_card, hf_sum, hf_ker, hj_sum, hfix_one⟩

/-- **Unconditional `K₃`-Freeness of the Entire `32`-Orbit `Q = 2` Graph in Every `Case2Frame`:**
No `3` pairwise-distinct orbits `a, b, c : Fin 32` in **ANY** `Case2Frame G g` can have pairwise
`F.Q a b = F.Q b c = F.Q a c = 2`:
- Triangle orbits `i ∈ {12, 13}` have `F.Q i j ≤ 1` for all `j ≠ i` (by `Case2Frame.cnSelf`);
- Independent triples `{a, b, c}` force `1 = |N(F.fix 0) ∩ (orb a ∪ orb b ∪ orb c)| ≡ 0 (mod 3)`
  via `p3Case2_q2_triangle_outer_sum`, contradiction. -/
theorem p3Case2_q2_graph_k3_free (F : Case2Frame G g) {a b c : Fin 32}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ¬ (F.Q a b = 2 ∧ F.Q b c = 2 ∧ F.Q a c = 2) := by
  rintro ⟨hqab, hqbc, hqac⟩
  have hno_t_q2 : ∀ {i j : Fin 32}, i ≠ j → (i.val = 12 ∨ i.val = 13) → F.Q i j ≠ 2 := by
    intro i j hij hiT hq2
    have hself := F.cnSelf i
    have hfd : fixDeg i = 0 := by
      dsimp only [fixDeg]; rw [ite_eq_right (by omega)]
    rw [hfd, F.Q_diag i, ite_eq_left hiT, ite_eq_left hiT] at hself
    have hsum0 : ∑ k ∈ Finset.univ.erase i, F.Q i k * (F.Q i k - 1) = 0 := by omega
    have hj0 := (Finset.sum_eq_zero_iff.mp hsum0) j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
    rw [hq2] at hj0
    norm_num at hj0
  have haI : ¬ (a.val = 12 ∨ a.val = 13) := fun haT => hno_t_q2 hab haT hqab
  have hbI : ¬ (b.val = 12 ∨ b.val = 13) := fun hbT => hno_t_q2 hbc hbT hqbc
  have hcI : ¬ (c.val = 12 ∨ c.val = 13) := fun hcT => hno_t_q2 hac.symm hcT (F.Q_symm c a ▸ hqac)
  have hfix1 := (p3Case2_q2_triangle_outer_sum F hab hbc hac haI hbI hcI hqab hqbc hqac).2.2.2.2 0
  have hfix_orb : ∀ i : Fin 32,
      (G.neighborFinset (F.fix 0) ∩ F.orb i).card = if i.val / 4 = 0 then 3 else 0 := by
    intro i
    by_cases h0 : i.val / 4 = 0
    · rw [ite_eq_left h0]
      have hEq : G.neighborFinset (F.fix 0) ∩ F.orb i = F.orb i := by
        ext w
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]
        intro hw
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hw
        exact (F.fix_adj_orbVert 0 i s).mpr h0
      rw [hEq, F.orb_card i]
    · rw [ite_eq_right h0, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
      exact h0 ((F.fix_adj_orbVert 0 i s).mp
        ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1))
  have hsplit : (G.neighborFinset (F.fix 0) ∩ (F.orb a ∪ F.orb b ∪ F.orb c)).card =
      (G.neighborFinset (F.fix 0) ∩ F.orb a).card +
        (G.neighborFinset (F.fix 0) ∩ F.orb b).card +
        (G.neighborFinset (F.fix 0) ∩ F.orb c).card := by
    rw [Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr
          ⟨(F.orb_disjoint hac).mono Finset.inter_subset_right Finset.inter_subset_right,
           (F.orb_disjoint hbc).mono Finset.inter_subset_right Finset.inter_subset_right⟩),
      Finset.card_union_of_disjoint
        ((F.orb_disjoint hab).mono Finset.inter_subset_right Finset.inter_subset_right)]
  rw [hsplit, hfix_orb a, hfix_orb b, hfix_orb c] at hfix1
  split_ifs at hfix1 <;> omega

end P3Case2Kernels

/-! ### Section 4: `g8[915]` Dual `M₊` Global Kernel `u₂₇⁺` & `dim ker(M₊|_{39}) ≥ 3` -/

section G8915MPlusDualKernel

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exact `27`-vertex dual `M₊` kernel vector `u₂₇⁺ = 1_RIM - 1_P + 1_{W₀}` of `g8[915]`,
complementary to `u₂₇⁻ = g8915KernelU27 H e` via `u₂₇⁻ + u₂₇⁺ = 7 · 1_H`. -/
def g8915KernelU27Plus (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) (v : V) : ℤ :=
  (if v ∈ g8915HSetRim H e then 1 else 0) -
  (if v ∈ g8915PSet H e then 1 else 0) +
  (if v ∈ attachClass H e ∅ then 1 else 0)

/-- Principal `S × S` restriction of `11 · M₊ = 11 (4 I + A) - 2 J` over `ℚ`. -/
def g8915MPlusSubMat (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Matrix ↥(S : Set V) ↥(S : Set V) ℚ :=
  fun x y => 11 * (if x = y then (4 : ℚ) else 0) + 11 * (if G.Adj x.1 y.1 then 1 else 0) - 2

/-- **Exact `g8[915]` Dual `M₊` Global Kernel Theorem (`u₂₇⁺ = 1_RIM - 1_P + 1_{W₀}`):**
Under strictly local no-`L₂(3)` on `H ≅ g8[915]` (zero global assumptions, zero FP):
1. `u₂₇⁻ + u₂₇⁺ = 7 · 1_H` pointwise on all `99` vertices;
2. `supp(u₂₇⁺) ⊆ S₂₇` and `∑ v : V, u₂₇⁺ v = 11`;
3. `u₂₇⁺ ∈ ker(M₊|_{27})`: `∀ v ∈ S₂₇, 4 * u₂₇⁺ v + (∑ w ∈ N(v) ∩ S₂₇, u₂₇⁺ w) = 2`;
4. `u₂₇⁺ᵀ (11 M₊) u₂₇⁺ = 0`;
5. **Global `99`-vertex kernel (`M₊ u₂₇⁺ = 0`):**
   `∀ v : V, 4 * u₂₇⁺ v + (∑ w ∈ G.neighborFinset v, u₂₇⁺ w) = 2`. -/
theorem conway99_g8915_u27Plus_kernel_global (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H)) :
    let S27 := g8915S27 H e
    let uPlus := g8915KernelU27Plus H e
    (∀ v : V, g8915KernelU27 H e v + uPlus v = if v ∈ H then 7 else 0) ∧
    (∀ w ∉ S27, uPlus w = 0) ∧
    (∑ v : V, uPlus v = 11) ∧
    (∀ v ∈ S27, 4 * uPlus v + (∑ w ∈ G.neighborFinset v ∩ S27, uPlus w) = 2) ∧
    (11 * (4 * (∑ v : V, uPlus v * uPlus v) +
        ∑ v : V, ∑ w ∈ G.neighborFinset v, uPlus v * uPlus w) -
      2 * ((∑ v : V, uPlus v) * (∑ v : V, uPlus v)) = 0) ∧
    (∀ v : V, 4 * uPlus v + (∑ w ∈ G.neighborFinset v, uPlus w) = 2) := by
  intro S27 uPlus
  let HR := g8915HSetRim H e
  let HC := g8915HSetCore H e
  let P := g8915PSet H e
  let W0 := attachClass H e ∅
  obtain ⟨_, hu_supp, hu_sum, _, _, hu_global, _, _⟩ :=
    conway99_g8915_u27_kernel_global hG e hNoLocalL23
  have hle2 := (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).1
  have he_inj : Function.Injective (fun i : Fin 8 => (e i).1) :=
    fun _ _ h => e.injective (Subtype.ext h)
  have hHR_HC_disj : Disjoint HR HC := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp h2
    exact (by decide : ∀ k : Fin 8, k ∈ g8915Rim → k ∉ g8915Core) j (he_inj hij ▸ hi) hj
  have hH_eq : H = HR ∪ HC := by
    ext x
    simp only [HR, HC, g8915HSetRim, g8915HSetCore, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hxH
      let i := e.symm ⟨x, hxH⟩
      have hi_eq : (e i).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxH⟩)
      rcases (by decide : ∀ k : Fin 8, k ∈ g8915Rim ∨ k ∈ g8915Core) i with hr | hc
      · exact Or.inl ⟨i, hr, hi_eq⟩
      · exact Or.inr ⟨i, hc, hi_eq⟩
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact (e i).2
  have hH_card : H.card = 8 := by
    have h1 := Fintype.card_congr e.toEquiv
    simp [Fintype.card_coe] at h1; exact h1.symm
  have hdHP : Disjoint H P :=
    Finset.disjoint_left.mpr fun w hH hP => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).2 hH
  have hdHPW : Disjoint (H ∪ P) W0 :=
    Finset.disjoint_left.mpr fun w h1 h2 => by
      have hwW := Finset.mem_filter.mp h2
      rcases Finset.mem_union.mp h1 with hH | hP
      · exact (Finset.mem_sdiff.mp hwW.1).2 hH
      · have hc2 := (Finset.mem_filter.mp hP).2; rw [hwW.2, Finset.card_empty] at hc2; omega
  -- 1. Exact complementarity `u₂₇⁻ + u₂₇⁺ = 7 · 1_H`
  have hcomp : ∀ v : V, g8915KernelU27 H e v + uPlus v = if v ∈ H then 7 else 0 := by
    intro v
    dsimp only [g8915KernelU27, uPlus, g8915KernelU27Plus]
    by_cases hvR : v ∈ HR
    · have hvH : v ∈ H := hH_eq ▸ Finset.mem_union_left _ hvR
      have hvC : v ∉ HC := Finset.disjoint_left.mp hHR_HC_disj hvR
      simp [HR, HC, hvR, hvC, hvH]
    · by_cases hvC : v ∈ HC
      · have hvH : v ∈ H := hH_eq ▸ Finset.mem_union_right _ hvC
        simp [HR, HC, hvR, hvC, hvH]
      · have hvH : v ∉ H := fun h => by
          rw [hH_eq] at h
          rcases Finset.mem_union.mp h with h1 | h2
          · exact hvR h1
          · exact hvC h2
        simp [HR, HC, hvR, hvC, hvH]
  -- 2. Support in `S₂₇` and total sum `11`
  have hsupp : ∀ w ∉ S27, uPlus w = 0 := by
    intro w hw
    have hnotH : w ∉ H := fun h => hw (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hc := hcomp w
    rw [hu_supp w hw, ite_eq_right hnotH] at hc
    linarith
  have hsum : ∑ v : V, uPlus v = 11 := by
    have hpt : ∀ v : V, uPlus v = (if v ∈ H then (7 : ℤ) else 0) - g8915KernelU27 H e v := fun v => by
      linarith [hcomp v]
    simp_rw [hpt, Finset.sum_sub_distrib]
    rw [hu_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, hH_card]
    norm_num
  -- Key pointwise identity `u₂₇⁻ = (A + 4I) 1_H - 1_V` on ALL `99` vertices!
  have hcard_att : ∀ w : V, (attachSet e w).card = (G.neighborFinset w ∩ H).card := by
    intro w
    refine Finset.card_bij (fun i _ => (e i).1) ?_ (fun _ _ _ _ h => he_inj h) ?_
    · intro i hi
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2, (e i).2⟩
    · intro x hx
      obtain ⟨hadj, hxH⟩ := Finset.mem_inter.mp hx
      exact ⟨e.symm ⟨x, hxH⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hadj⟩,
        congrArg Subtype.val (e.apply_symm_apply ⟨x, hxH⟩)⟩
  have hH_deg : ∀ i : Fin 8, (G.neighborFinset (e i).1 ∩ H).card =
      (g8915.neighborFinset i).card := by
    intro i
    refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩)
      ?_ (fun _ _ _ _ h => congrArg Subtype.val (e.symm.injective h)) ?_
    · intro x hx
      obtain ⟨hadj, hxH⟩ := Finset.mem_inter.mp hx
      have hadj' : G.Adj (e i).1 (e (e.symm ⟨x, hxH⟩)).1 := by
        simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hadj
      exact (SimpleGraph.mem_neighborFinset g8915 _ _).mpr (e.map_rel_iff.mp hadj')
    · intro j hj
      refine ⟨(e j).1, Finset.mem_inter.mpr ⟨?_, (e j).2⟩, e.symm_apply_apply j⟩
      exact (SimpleGraph.mem_neighborFinset G _ _).mpr
        (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g8915 _ _).mp hj))
  have hu_bridge : ∀ v : V,
      4 * (if v ∈ H then (1 : ℤ) else 0) + ((G.neighborFinset v ∩ H).card : ℤ) -
        g8915KernelU27 H e v = 1 := by
    intro v
    by_cases hvH : v ∈ H
    · rw [ite_eq_left hvH]
      rw [hH_eq] at hvH
      rcases Finset.mem_union.mp hvH with hvR | hvC
      · obtain ⟨i, hiR, rfl⟩ := Finset.mem_image.mp hvR
        have hvC : (e i).1 ∉ HC := Finset.disjoint_left.mp hHR_HC_disj hvR
        have hvP : (e i).1 ∉ P := Finset.disjoint_left.mp hdHP (e i).2
        have hvW : (e i).1 ∉ W0 := Finset.disjoint_left.mp hdHPW (Finset.mem_union_left _ (e i).2)
        have hdeg3 : (g8915.neighborFinset i).card = 3 :=
          (by decide : ∀ k : Fin 8, k ∈ g8915Rim → (g8915.neighborFinset k).card = 3) i hiR
        rw [hH_deg i, hdeg3]
        simp [g8915KernelU27, HR, HC, P, W0, hvR, hvC, hvP, hvW]
      · obtain ⟨i, hiC, rfl⟩ := Finset.mem_image.mp hvC
        have hvR : (e i).1 ∉ HR := Finset.disjoint_right.mp hHR_HC_disj hvC
        have hvP : (e i).1 ∉ P := Finset.disjoint_left.mp hdHP (e i).2
        have hvW : (e i).1 ∉ W0 := Finset.disjoint_left.mp hdHPW (Finset.mem_union_left _ (e i).2)
        have hdeg4 : (g8915.neighborFinset i).card = 4 :=
          (by decide : ∀ k : Fin 8, k ∈ g8915Core → (g8915.neighborFinset k).card = 4) i hiC
        rw [hH_deg i, hdeg4]
        simp [g8915KernelU27, HR, HC, P, W0, hvR, hvC, hvP, hvW]
    · rw [ite_eq_right hvH, mul_zero, zero_add]
      have hvR : v ∉ HR := fun h => hvH (hH_eq ▸ Finset.mem_union_left _ h)
      have hvC : v ∉ HC := fun h => hvH (hH_eq ▸ Finset.mem_union_right _ h)
      by_cases hvP : v ∈ P
      · have hvW : v ∉ W0 := Finset.disjoint_left.mp hdHPW (Finset.mem_union_right _ hvP)
        have hd2 : (G.neighborFinset v ∩ H).card = 2 := by
          rw [← hcard_att]; exact (Finset.mem_filter.mp hvP).2
        rw [hd2]
        simp [g8915KernelU27, HR, HC, P, W0, hvR, hvC, hvP, hvW]
      · by_cases hvW : v ∈ W0
        · have hd0 : (G.neighborFinset v ∩ H).card = 0 := by
            rw [← hcard_att, (Finset.mem_filter.mp hvW).2, Finset.card_empty]
          rw [hd0]
          simp [g8915KernelU27, HR, HC, P, W0, hvR, hvC, hvP, hvW]
        · have hle := hle2 v hvH
          have hvOut : v ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvH⟩
          have hne2 : (G.neighborFinset v ∩ H).card ≠ 2 := fun h2 =>
            hvP (Finset.mem_filter.mpr ⟨hvOut, by rw [hcard_att]; exact h2⟩)
          have hne0 : (G.neighborFinset v ∩ H).card ≠ 0 := fun h0 =>
            hvW (Finset.mem_filter.mpr ⟨hvOut, Finset.card_eq_zero.mp (by rw [hcard_att]; exact h0)⟩)
          have hd1 : (G.neighborFinset v ∩ H).card = 1 := by omega
          rw [hd1]
          simp [g8915KernelU27, HR, HC, P, W0, hvR, hvC, hvP, hvW]
  -- 3. Global `M₊ u₂₇⁺ = 0` on ALL `99` vertices (`4 u₂₇⁺ + A u₂₇⁺ = 2`)
  have hglobal : ∀ v : V, 4 * uPlus v + (∑ w ∈ G.neighborFinset v, uPlus w) = 2 := by
    intro v
    have hnb : ∑ w ∈ G.neighborFinset v, uPlus w =
        7 * ((G.neighborFinset v ∩ H).card : ℤ) - ∑ w ∈ G.neighborFinset v, g8915KernelU27 H e w := by
      have hpt : ∀ w : V, uPlus w = (if w ∈ H then (7 : ℤ) else 0) - g8915KernelU27 H e w :=
        fun w => by linarith [hcomp w]
      simp_rw [hpt, Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hflt : (G.neighborFinset v).filter (fun w => w ∈ H) = G.neighborFinset v ∩ H := by
        ext w; simp
      rw [hflt]
    have hcv := hcomp v
    have hgv := hu_global v
    have hbv := hu_bridge v
    rw [hnb]
    by_cases hvH : v ∈ H
    · simp only [hvH, ↓reduceIte] at hcv hbv
      linarith
    · simp only [hvH, ↓reduceIte] at hcv hbv
      linarith
  -- 4. Restriction to `S₂₇` and quadratic form `u₂₇⁺ᵀ (11 M₊) u₂₇⁺ = 0`
  have hker27 : ∀ v ∈ S27, 4 * uPlus v + (∑ w ∈ G.neighborFinset v ∩ S27, uPlus w) = 2 := by
    intro v _
    have hsub : ∑ w ∈ G.neighborFinset v ∩ S27, uPlus w = ∑ w ∈ G.neighborFinset v, uPlus w :=
      Finset.sum_subset Finset.inter_subset_left fun w hw hnot =>
        hsupp w (fun hwS => hnot (Finset.mem_inter.mpr ⟨hw, hwS⟩))
    rw [hsub, hglobal v]
  have hquad0 : 11 * (4 * (∑ v : V, uPlus v * uPlus v) +
        ∑ v : V, ∑ w ∈ G.neighborFinset v, uPlus v * uPlus w) -
      2 * ((∑ v : V, uPlus v) * (∑ v : V, uPlus v)) = 0 := by
    apply (conway99_mplus_psd_and_kernel_lift_int hG uPlus).2.mpr
    intro v
    rw [hsum, hglobal v]; norm_num
  exact ⟨hcomp, hsupp, hsum, hker27, hquad0, hglobal⟩

/-- **`g8[915]` `39`-Vertex `M₊` Nullity Lower Bound (`3 ≤ dim ker(M₊|_{39})`):**
Under strictly local no-`L₂(3)` on `H ≅ g8[915]`, let `{p, q}` be the unique `P`-edge and
`S₃₉ := H ∪ P ∪ W₀ ∪ S(p) ∪ S(q)`. Then `|S₃₉| = 39` and the three `S₃₉`-supported `M₊`
nullvectors `{u₂₇⁺, -3 e_p + 1_{N(p)}, -3 e_q + 1_{N(q)}}` are `ℚ`-linearly independent inside
`ker(M₊|_{39})`, proving **`3 ≤ Module.finrank ℚ (LinearMap.ker (g8915MPlusSubMat G S39).mulVecLin)`**. -/
theorem conway99_g8915_mplus_s39_finrank_ge_three (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V))
    (hNoLocalL23 : ∀ w : V, w ∉ H → ¬ IsInducedL23 G (insert w H))
    {p q : V} (hp : p ∈ g8915PSet H e) (hq : q ∈ g8915PSet H e) (hpq : G.Adj p q) :
    let S39 : Finset V := H ∪ g8915PSet H e ∪ attachClass H e ∅ ∪ g8915S G H e p ∪ g8915S G H e q
    S39.card = 39 ∧
    3 ≤ Module.finrank ℚ (LinearMap.ker (g8915MPlusSubMat G S39).mulVecLin) := by
  intro S39
  obtain ⟨hS39_card, _, _, houtS39⟩ := conway99_g8915_s39_edgeEigenVec hG e hNoLocalL23 hp hq hpq
  obtain ⟨_, huPlus_supp27, huPlus_sum, _, _, huPlus_global⟩ :=
    conway99_g8915_u27Plus_kernel_global hG e hNoLocalL23
  obtain ⟨_, _, hfp_sum, hfp_ker⟩ := conway99_closedNbhd_mminus_mplus_kernels hG p
  obtain ⟨_, _, hfq_sum, hfq_ker⟩ := conway99_closedNbhd_mminus_mplus_kernels hG q
  let f0 : V → ℤ := g8915KernelU27Plus H e
  let f1 : V → ℤ := fun v => if v = p then -3 else if G.Adj p v then 1 else 0
  let f2 : V → ℤ := fun v => if v = q then -3 else if G.Adj q v then 1 else 0
  -- Membership of `S₂₇`, `p`, `q`, `N(p)`, `N(q)` in `S₃₉`
  have hS27_sub : g8915S27 H e ⊆ S39 := fun w hw =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have hp_S39 : p ∈ S39 :=
    hS27_sub (Finset.mem_union_left _ (Finset.mem_union_right _ hp))
  have hq_S39 : q ∈ S39 :=
    hS27_sub (Finset.mem_union_left _ (Finset.mem_union_right _ hq))
  have hNp_sub : ∀ w : V, G.Adj p w → w ∈ S39 := by
    intro w hpw
    by_contra hnot
    exact (houtS39 w hnot).1 hpw.symm
  have hNq_sub : ∀ w : V, G.Adj q w → w ∈ S39 := by
    intro w hqw
    by_contra hnot
    exact (houtS39 w hnot).2.1 hqw.symm
  -- Helper: any `S₃₉`-supported global `M₊` nullvector restricts into `ker((g8915MPlusSubMat G S39).mulVecLin)`
  have hrestrict_ker : ∀ (f : V → ℤ),
      (∀ w ∉ S39, f w = 0) →
      (∀ v : V, 11 * (4 * f v + ∑ u ∈ G.neighborFinset v, f u) = 2 * ∑ u : V, f u) →
      (g8915MPlusSubMat G S39).mulVec (fun x => (f x.1 : ℚ)) = 0 := by
    intro f hsupp hglob
    funext x
    simp only [Matrix.mulVec, dotProduct, g8915MPlusSubMat, Pi.zero_apply]
    simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]
    have hdiag : (∑ y : ↥(S39 : Set V), (if x = y then (4 : ℚ) else 0) * (f y.1 : ℚ)) =
        4 * (f x.1 : ℚ) := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [hyx.symm]
      · intro hx; exact (hx (Finset.mem_univ _)).elim
    have hsum_all : (∑ y : ↥(S39 : Set V), (f y.1 : ℚ)) = ((∑ u : V, f u : ℤ) : ℚ) := by
      have hcoe : (∑ y : ↥(S39 : Set V), (f y.1 : ℚ)) = ∑ u ∈ S39, (f u : ℚ) :=
        Finset.sum_bij (fun y _ => y.1) (fun y _ => y.2) (fun _ _ _ _ h => Subtype.ext h)
          (fun u hu => ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hcoe, Int.cast_sum]
      exact Finset.sum_subset (Finset.subset_univ S39) fun u _ hu => by
        rw [hsupp u hu, Int.cast_zero]
    have hnb_all : (∑ y : ↥(S39 : Set V), (if G.Adj x.1 y.1 then (1 : ℚ) else 0) * (f y.1 : ℚ)) =
        ((∑ u ∈ G.neighborFinset x.1, f u : ℤ) : ℚ) := by
      have hcoe : (∑ y : ↥(S39 : Set V), (if G.Adj x.1 y.1 then (1 : ℚ) else 0) * (f y.1 : ℚ)) =
          ∑ u ∈ S39, (if G.Adj x.1 u then (1 : ℚ) else 0) * (f u : ℚ) :=
        Finset.sum_bij (fun y _ => y.1) (fun y _ => y.2) (fun _ _ _ _ h => Subtype.ext h)
          (fun u hu => ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hcoe, Int.cast_sum]
      have hpt : ∀ u ∈ S39, (if G.Adj x.1 u then (1 : ℚ) else 0) * (f u : ℚ) =
          if u ∈ G.neighborFinset x.1 then (f u : ℚ) else 0 := by
        intro u _
        simp [SimpleGraph.mem_neighborFinset]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
      have hflt : S39.filter (fun u => u ∈ G.neighborFinset x.1) = G.neighborFinset x.1 ∩ S39 := by
        ext u; simp [and_comm]
      rw [hflt]
      exact Finset.sum_subset Finset.inter_subset_left fun u hu hnot => by
        rw [hsupp u (fun huS => hnot (Finset.mem_inter.mpr ⟨hu, huS⟩)), Int.cast_zero]
    rw [hdiag, hnb_all, hsum_all]
    have hq_eq : ((11 * (4 * f x.1 + ∑ u ∈ G.neighborFinset x.1, f u) : ℤ) : ℚ) =
        ((2 * ∑ u : V, f u : ℤ) : ℚ) :=
      congrArg (Int.cast : ℤ → ℚ) (hglob x.1)
    push_cast at hq_eq ⊢
    linarith
  have hk0 : (g8915MPlusSubMat G S39).mulVec (fun x => (f0 x.1 : ℚ)) = 0 :=
    hrestrict_ker f0 (fun w hw => huPlus_supp27 w (fun hw27 => hw (hS27_sub hw27)))
      (fun v => by rw [huPlus_sum, huPlus_global v]; norm_num)
  have hk1 : (g8915MPlusSubMat G S39).mulVec (fun x => (f1 x.1 : ℚ)) = 0 :=
    hrestrict_ker f1 (fun w hw => by
      have hne : w ≠ p := fun h => hw (h ▸ hp_S39)
      have hna : ¬ G.Adj p w := fun h => hw (hNp_sub w h)
      simp [f1, hne, hna]) (fun v => by rw [hfp_sum]; exact hfp_ker v)
  have hk2 : (g8915MPlusSubMat G S39).mulVec (fun x => (f2 x.1 : ℚ)) = 0 :=
    hrestrict_ker f2 (fun w hw => by
      have hne : w ≠ q := fun h => hw (h ▸ hq_S39)
      have hna : ¬ G.Adj q w := fun h => hw (hNq_sub w h)
      simp [f2, hne, hna]) (fun v => by rw [hfq_sum]; exact hfq_ker v)
  -- Find a witness `w₀ ∈ W₀ \ (N(p) ∪ N(q))` (`|W₀| = 13 > 5 + 5 = 10`)
  obtain ⟨_, _, _, _, _, _, p₀, hp₀, q₀, hq₀, hp₀q₀, huniqP⟩ :=
    conway99_g8915_unique_p_edge_of_no_local_l23 hG e hNoLocalL23
  have hdegP_one : ∀ a b : V, a ∈ g8915PSet H e → b ∈ g8915PSet H e → G.Adj a b →
      (G.neighborFinset a ∩ g8915PSet H e).card = 1 := by
    intro a b ha hb hab
    have hab_eq := (huniqP a ha b hb).mp hab
    have heq : G.neighborFinset a ∩ g8915PSet H e = {b} := by
      ext z
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨haz, hzP⟩
        have h' := (huniqP a ha z hzP).mp haz
        rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases h' with ⟨_, rfl⟩ | ⟨heq', _⟩
          · rfl
          · exact (G.ne_of_adj hp₀q₀ heq').elim
        · rcases h' with ⟨heq', _⟩ | ⟨_, rfl⟩
          · exact (G.ne_of_adj hp₀q₀ heq'.symm).elim
          · rfl
      · rintro rfl; exact ⟨hab, hb⟩
    rw [heq, Finset.card_singleton]
  have hpW0 : (G.neighborFinset p ∩ attachClass H e ∅).card = 5 := by
    rw [conway99_g8915_p_w0_deg_of_no_local_l23 hG e hNoLocalL23 hp, hdegP_one p q hp hq hpq]
  have hqW0 : (G.neighborFinset q ∩ attachClass H e ∅).card = 5 := by
    rw [conway99_g8915_p_w0_deg_of_no_local_l23 hG e hNoLocalL23 hq, hdegP_one q p hq hp hpq.symm]
  have hW0_card : (attachClass H e ∅).card = 13 :=
    (conway99_g8915_unique_profile_of_no_local_l23 hG e hNoLocalL23).2.1
  have hrem_pos : 0 < (attachClass H e ∅ \
      ((G.neighborFinset p ∩ attachClass H e ∅) ∪ (G.neighborFinset q ∩ attachClass H e ∅))).card := by
    have hsub : (G.neighborFinset p ∩ attachClass H e ∅) ∪
        (G.neighborFinset q ∩ attachClass H e ∅) ⊆ attachClass H e ∅ :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub
    have hunion_le := Finset.card_union_le
      (G.neighborFinset p ∩ attachClass H e ∅) (G.neighborFinset q ∩ attachClass H e ∅)
    omega
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hrem_pos
  have hw₀_W0 : w₀ ∈ attachClass H e ∅ := (Finset.mem_sdiff.mp hw₀).1
  have hw₀_S39 : w₀ ∈ S39 := hS27_sub (Finset.mem_union_right _ hw₀_W0)
  have hw₀_na_p : ¬ G.Adj p w₀ := fun hadj =>
    (Finset.mem_sdiff.mp hw₀).2 (Finset.mem_union_left _
      (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hw₀_W0⟩))
  have hw₀_na_q : ¬ G.Adj q w₀ := fun hadj =>
    (Finset.mem_sdiff.mp hw₀).2 (Finset.mem_union_right _
      (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hw₀_W0⟩))
  have hw₀_notP : w₀ ∉ g8915PSet H e := fun hP => by
    have h2 := (Finset.mem_filter.mp hP).2
    rw [(Finset.mem_filter.mp hw₀_W0).2, Finset.card_empty] at h2; omega
  have hw₀_notR : w₀ ∉ g8915HSetRim H e := fun hR => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hR
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw₀_W0).1).2 (e i).2
  have hw₀_ne_p : w₀ ≠ p := fun h => hw₀_notP (h ▸ hp)
  have hw₀_ne_q : w₀ ≠ q := fun h => hw₀_notP (h ▸ hq)
  -- Linear injection `Fin 3 → ℚ ↪ ker((g8915MPlusSubMat G S39).mulVecLin)`
  let φ : (Fin 3 → ℚ) →ₗ[ℚ] LinearMap.ker (g8915MPlusSubMat G S39).mulVecLin :=
    { toFun := fun c =>
        ⟨fun x => c 0 * (f0 x.1 : ℚ) + c 1 * (f1 x.1 : ℚ) + c 2 * (f2 x.1 : ℚ), by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          change (g8915MPlusSubMat G S39).mulVec
            (c 0 • (fun x => (f0 x.1 : ℚ)) + c 1 • (fun x => (f1 x.1 : ℚ)) +
              c 2 • (fun x => (f2 x.1 : ℚ))) = 0
          rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.mulVec_smul, hk0, hk1, hk2, smul_zero, smul_zero, smul_zero, add_zero, add_zero]⟩
      map_add' := fun a b => by ext x; dsimp; ring
      map_smul' := fun s a => by ext x; dsimp; ring }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hpt : ∀ x : ↥(S39 : Set V),
        c 0 * (f0 x.1 : ℚ) + c 1 * (f1 x.1 : ℚ) + c 2 * (f2 x.1 : ℚ) = 0 := fun x =>
      congrFun (congrArg Subtype.val hc) x
    have hw0_eq := hpt ⟨w₀, hw₀_S39⟩
    have hf0_w0 : f0 w₀ = 1 := by simp [f0, g8915KernelU27Plus, hw₀_notR, hw₀_notP, hw₀_W0]
    have hf1_w0 : f1 w₀ = 0 := by simp [f1, hw₀_ne_p, hw₀_na_p]
    have hf2_w0 : f2 w₀ = 0 := by simp [f2, hw₀_ne_q, hw₀_na_q]
    rw [hf0_w0, hf1_w0, hf2_w0] at hw0_eq
    have hc0 : c 0 = 0 := by push_cast at hw0_eq; linarith
    have hp_eq := hpt ⟨p, hp_S39⟩
    have hq_eq := hpt ⟨q, hq_S39⟩
    have hpq_ne : p ≠ q := G.ne_of_adj hpq
    have hf1_p : f1 p = -3 := by simp [f1]
    have hf2_p : f2 p = 1 := by simp [f2, hpq_ne, hpq.symm]
    have hf1_q : f1 q = 1 := by simp [f1, hpq_ne.symm, hpq]
    have hf2_q : f2 q = -3 := by simp [f2]
    rw [hc0, hf1_p, hf2_p] at hp_eq
    rw [hc0, hf1_q, hf2_q] at hq_eq
    have hc1 : c 1 = 0 := by push_cast at hp_eq hq_eq; linarith
    have hc2 : c 2 = 0 := by push_cast at hp_eq hq_eq; linarith
    funext i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  have hfin := LinearMap.finrank_le_finrank_of_injective hφ_inj
  rw [Module.finrank_fin_fun] at hfin
  exact ⟨hS39_card, hfin⟩

end G8915MPlusDualKernel

end Graphs.Conway99
