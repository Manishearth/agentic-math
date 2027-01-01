import Graphs.Conway99.Q3Profile

/-!
# Unconditional Pure-`ℤ` `Q₃ = g8[859]` `5`-Class Rayleigh Theorems & Exact `2 × 2` Schur Cone

Building directly on `Graphs.Conway99.Q3Profile` and `Graphs.Conway99.G8915Profile1`, this module
formalizes the Wave-31 (`conway99/asym/runs/wave31/FINDINGS.md`, Target B Part 1) zero-computer,
zero-floating-point, zero-symmetry spectral bounds for **ANY** induced `3`-cube `H ≅ Q₃` (`g8[859]`)
inside **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)` — requiring **NO `#L₂(3) = 0` assumption**
and **NO automorphism-group assumption**:

Let `V = H ⊔ S₄₈ ⊔ A₈ ⊔ E₁₂ ⊔ W₀` be the exact unconditional `5`-class partition of all `99`
vertices (`[8, 48, 8, 12, 23]`) from `Q3Profile.lean`, and let:
- `a = e(A₈, A₈)` (`inducedEdgeCard G (q3A8Set H e)`),
- `b = E(A₈, E₁₂)` (`dirEdgeCount G (q3A8Set H e) (q3E12Set H e)`),
- `c = e(E₁₂, E₁₂)` (`inducedEdgeCard G (q3E12Set H e)`),
so `|E(P₂₀)| = a + b + c` and `e(W₀, W₀) = 17 + a + b + c`.

1. **Exact `5 × 5` coarse directed edge-count matrix (`conway99_q3_edgeMatrix5`):**
   Every one of the `25` entries `dirEdgeCount G C_i C_j` is determined linearly by `(a, b, c)`:
   `E₅(a, b, c) = E₀ + 2a g_a g_aᵀ + b (g_a g_cᵀ + g_c g_aᵀ) + 2c g_c g_cᵀ`
   with `g_a = (0, -2, 1, 0, 1)` and `g_c = (0, -2, 0, 1, 1)`.
2. **Pure-`ℤ` `5`-class Rayleigh inequality (`conway99_q3_rayleigh_5class`):**
   Derived directly from `conway99_rayleigh_le_three_int` (`7(3‖f‖² − fᵀ A f) = ∑ (3f − Af)² ≥ 0`
   on `f ⊥ 1`): every `w : Fin 5 → ℤ` with `∑ sz_i w_i = 0` satisfies `0 ≤ wᵀ (3 D − E₅(a, b, c)) w`.
3. **Universal `2`-parameter quadratic bound (`conway99_q3_rayleigh_quad_form`) & exact `2 × 2`
   Schur cone (`conway99_q3_schur_cone`):**
   Evaluating `conway99_q3_rayleigh_5class` at the zero-sum family
   `w(x, y) = [6x + 9y, -2x - 3y, 12x - 6y, -4x + 10y, 0]` (`w_{W₀} = 0`!) yields
   `2 (a x² + b x y + c y²) ≤ 20 x² − 12 x y + 27 y²` for all `x, y : ℤ`, forcing the exact
   `2 × 2` Schur cone **`(6 + b)² ≤ 2 (10 − a)(27 − 2c)`**.
4. **Four unconditional pure-`ℤ` edge-count theorems (`w_{W₀} = 0`):**
   - `conway99_q3_p20_and_w0_edge_bounds` (`w = [15, -5, 6, 6, 0]`):
     `2(a + b + c) ≤ 35` ⇒ **`|E(P₂₀)| ≤ 17`** and **`e(W₀, W₀) ∈ [17, 34]`**
     (sharpening `Q3Profile.lean`'s `46 / 63` by `−29` edges!).
   - `conway99_q3_a8_and_e12_edge_bounds`:
     - `w = [9, -3, 12, -2, 0]`: `81a + 18b + 4c ≤ 756` ⇒ **`E(A₈, A₈) ≤ 9`**.
     - `w = [27, -9, -6, 22, 0]`: `9a + 30b + 100c ≤ 1260` ⇒ **`E(E₁₂, E₁₂) ≤ 12`**.
   - `conway99_q3_a8_plus_cross_edge_bound` (`w = [6, -2, 3, 2, 0]`):
     `49a + 42b + 36c ≤ 724` ⇒ **`E(A₈, A₈) + E(A₈, E₁₂) ≤ 17`** (and `E(A₈, E₁₂) ≤ 17`).
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Pure `ℤ` Algebra of the `5 × 5` `Q₃` Coarse Quotient Matrix `E₅(a, b, c)` -/

section Q3RayleighAlg

/-- Sizes `[8, 48, 8, 12, 23]` of the `5` coarse vertex classes `(Q₃, S₄₈, A₈, E₁₂, W₀)`. -/
def q3Cls5Size (i : Fin 5) : ℕ :=
  match i.val with
  | 0 => 8
  | 1 => 48
  | 2 => 8
  | 3 => 12
  | _ => 23

/-- Exact symmetric `5 × 5` coarse directed edge-count matrix `E₅(a, b, c)` on
`(Q₃: 8, S₄₈: 48, A₈: 8, E₁₂: 12, W₀: 23)` parameterized by
`a = e(A₈, A₈)`, `b = E(A₈, E₁₂)`, `c = e(E₁₂, E₁₂)`. -/
def q3EdgeMatrix5 (a b c : ℤ) (i j : Fin 5) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 24
  | 0, 1 => 48
  | 0, 2 => 16
  | 0, 3 => 24
  | 0, _ => 0
  | 1, 0 => 48
  | 1, 1 => 256 + 8 * a + 8 * b + 8 * c
  | 1, 2 => 64 - 4 * a - 2 * b
  | 1, 3 => 96 - 2 * b - 4 * c
  | 1, _ => 208 - 4 * a - 4 * b - 4 * c
  | 2, 0 => 16
  | 2, 1 => 64 - 4 * a - 2 * b
  | 2, 2 => 2 * a
  | 2, 3 => b
  | 2, _ => 32 + 2 * a + b
  | 3, 0 => 24
  | 3, 1 => 96 - 2 * b - 4 * c
  | 3, 2 => b
  | 3, 3 => 2 * c
  | 3, _ => 48 + b + 2 * c
  | _, 0 => 0
  | _, 1 => 208 - 4 * a - 4 * b - 4 * c
  | _, 2 => 32 + 2 * a + b
  | _, 3 => 48 + b + 2 * c
  | _, _ => 34 + 2 * a + 2 * b + 2 * c

/-- Exact `5`-class Rayleigh gap `wᵀ (3 D − E₅(a, b, c)) w` in `ℤ`. -/
def q3RayleighGap5 (a b c : ℤ) (w : Fin 5 → ℤ) : ℤ :=
  3 * (∑ i : Fin 5, (q3Cls5Size i : ℤ) * (w i * w i)) -
    ∑ i : Fin 5, ∑ j : Fin 5, q3EdgeMatrix5 a b c i j * (w i * w j)

private lemma sum_fin5 {α : Type*} [AddCommMonoid α] (f : Fin 5 → α) :
    ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [add_assoc]

private lemma q3RayleighGap5_expand (a b c : ℤ) (w : Fin 5 → ℤ) :
    q3RayleighGap5 a b c w =
      3 * (8 * (w 0 * w 0) + 48 * (w 1 * w 1) + 8 * (w 2 * w 2) +
           12 * (w 3 * w 3) + 23 * (w 4 * w 4)) -
      ((24 * (w 0 * w 0) + 48 * (w 0 * w 1) + 16 * (w 0 * w 2) + 24 * (w 0 * w 3) + 0 * (w 0 * w 4)) +
       (48 * (w 1 * w 0) + (256 + 8 * a + 8 * b + 8 * c) * (w 1 * w 1) +
         (64 - 4 * a - 2 * b) * (w 1 * w 2) + (96 - 2 * b - 4 * c) * (w 1 * w 3) +
         (208 - 4 * a - 4 * b - 4 * c) * (w 1 * w 4)) +
       (16 * (w 2 * w 0) + (64 - 4 * a - 2 * b) * (w 2 * w 1) + (2 * a) * (w 2 * w 2) +
         b * (w 2 * w 3) + (32 + 2 * a + b) * (w 2 * w 4)) +
       (24 * (w 3 * w 0) + (96 - 2 * b - 4 * c) * (w 3 * w 1) + b * (w 3 * w 2) +
         (2 * c) * (w 3 * w 3) + (48 + b + 2 * c) * (w 3 * w 4)) +
       (0 * (w 4 * w 0) + (208 - 4 * a - 4 * b - 4 * c) * (w 4 * w 1) +
         (32 + 2 * a + b) * (w 4 * w 2) + (48 + b + 2 * c) * (w 4 * w 3) +
         (34 + 2 * a + 2 * b + 2 * c) * (w 4 * w 4))) := by
  unfold q3RayleighGap5
  rw [sum_fin5, sum_fin5]
  simp_rw [sum_fin5]
  rfl

/-- Universal `2`-parameter zero-sum `5`-class Rayleigh witness (`w_{W₀} = 0`):
`w(x, y) = [6x + 9y, -2x - 3y, 12x - 6y, -4x + 10y, 0]`. -/
def q3SchurWitness (x y : ℤ) : Fin 5 → ℤ
  | 0 => 6 * x + 9 * y
  | 1 => -2 * x - 3 * y
  | 2 => 12 * x - 6 * y
  | 3 => -4 * x + 10 * y
  | 4 => 0

private lemma q3SchurWitness_sum_zero (x y : ℤ) :
    ∑ i : Fin 5, (q3Cls5Size i : ℤ) * q3SchurWitness x y i = 0 := by
  rw [sum_fin5]
  change (8 : ℤ) * (6 * x + 9 * y) + 48 * (-2 * x - 3 * y) +
    8 * (12 * x - 6 * y) + 12 * (-4 * x + 10 * y) + 23 * 0 = 0
  ring

private lemma q3SchurWitness_gap_eq (a b c x y : ℤ) :
    q3RayleighGap5 a b c (q3SchurWitness x y) =
      256 * ((20 - 2 * a) * (x * x) - (12 + 2 * b) * (x * y) + (27 - 2 * c) * (y * y)) := by
  rw [q3RayleighGap5_expand]
  dsimp only [q3SchurWitness]
  ring

end Q3RayleighAlg

/-! ### Section 2: `5`-Class Realization, Pure-`ℤ` Rayleigh Inequality, Schur Cone & Four Bounds -/

section Q3RayleighTheory

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The `5` coarse vertex classes partitioning all `99` vertices around an induced `H ≅ Q₃`:
`0 ↦ H`, `1 ↦ S₄₈`, `2 ↦ A₈`, `3 ↦ E₁₂`, `4 ↦ W₀`. -/
def q3Cls5 (H : Finset V) (e : q3 ≃g G.induce (H : Set V)) (i : Fin 5) : Finset V :=
  match i.val with
  | 0 => H
  | 1 => q3S48Set H e
  | 2 => q3A8Set H e
  | 3 => q3E12Set H e
  | _ => attachClassQ3 H e ∅

private lemma dirEdgeCount_comm_q3r (A B : Finset V) :
    dirEdgeCount G A B = dirEdgeCount G B A := by
  have hr : ∀ X Y : Finset V,
      dirEdgeCount G X Y = ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then 1 else 0 := fun X Y => by
    unfold dirEdgeCount
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter]; congr 1; ext y
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]; exact and_comm
  rw [hr A B, hr B A, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by simp only [G.adj_comm x y]

private lemma dirEdgeCount_disjoint_union_right_q3r (A B₁ B₂ : Finset V) (hd : Disjoint B₁ B₂) :
    dirEdgeCount G A (B₁ ∪ B₂) = dirEdgeCount G A B₁ + dirEdgeCount G A B₂ := by
  unfold dirEdgeCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.inter_union_distrib_left,
    Finset.card_union_of_disjoint (hd.mono Finset.inter_subset_right Finset.inter_subset_right)]

private lemma dirEdgeCount_disjoint_union_left_q3r (A₁ A₂ B : Finset V) (hd : Disjoint A₁ A₂) :
    dirEdgeCount G (A₁ ∪ A₂) B = dirEdgeCount G A₁ B + dirEdgeCount G A₂ B := by
  unfold dirEdgeCount; exact Finset.sum_union hd

private lemma q3_card_attachSet_r {H : Finset V} (e : q3 ≃g G.induce (H : Set V)) (w : V) :
    (attachSetQ3 e w).card = (G.neighborFinset w ∩ H).card := by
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

private lemma q3_a8_card2_att {H : Finset V} (e : q3 ≃g G.induce (H : Set V))
    {w : V} (hw : w ∈ q3A8Set H e) : w ∉ H ∧ (attachSetQ3 e w).card = 2 := by
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hw
  refine ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hk).1).2, ?_⟩
  rw [(Finset.mem_filter.mp hk).2]
  exact (by decide : ∀ j : Fin 4, (q3Antipode4 j).card = 2) k

private lemma q3_e12_card2_att {H : Finset V} (e : q3 ≃g G.induce (H : Set V))
    {w : V} (hw : w ∈ q3E12Set H e) : w ∉ H ∧ (attachSetQ3 e w).card = 2 := by
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hw
  refine ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hk).1).2, ?_⟩
  rw [(Finset.mem_filter.mp hk).2]
  exact (by decide : ∀ j : Fin 12, (q3Edge12 j).card = 2) k

private lemma q3_a8_disjoint_e12 {H : Finset V} (e : q3 ≃g G.induce (H : Set V)) :
    Disjoint (q3A8Set H e) (q3E12Set H e) := by
  refine Finset.disjoint_left.mpr fun w h1 h2 => ?_
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h1
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h2
  have heq : q3Edge12 i = q3Antipode4 j :=
    (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2
  exact (by decide : ∀ (a : Fin 12) (b : Fin 4), q3Edge12 a ≠ q3Antipode4 b) i j heq

private lemma q3_p20_eq_a8_union_e12 (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) :
    q3P20Set H e = q3A8Set H e ∪ q3E12Set H e := by
  have hsub : q3A8Set H e ∪ q3E12Set H e ⊆ q3P20Set H e := by
    intro w hw
    rcases Finset.mem_union.mp hw with hA | hE
    · obtain ⟨hwH, hc2⟩ := q3_a8_card2_att e hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwH⟩, hc2⟩
    · obtain ⟨hwH, hc2⟩ := q3_e12_card2_att e hE
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwH⟩, hc2⟩
  obtain ⟨_, _, _, _, hE12, _, hA8, hP20⟩ := conway99_q3_unique_outer_profile hG e
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_union_of_disjoint (q3_a8_disjoint_e12 e), hA8, hE12, hP20]

private lemma q3Cls5_pairwise_disjoint {H : Finset V} (e : q3 ≃g G.induce (H : Set V))
    {i j : Fin 5} (hij : i ≠ j) : Disjoint (q3Cls5 H e i) (q3Cls5 H e j) := by
  have hd_HS : Disjoint H (q3S48Set H e) :=
    Finset.disjoint_left.mpr fun w hwH hwS => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwS).1).2 hwH
  have hd_HA : Disjoint H (q3A8Set H e) :=
    Finset.disjoint_left.mpr fun w hwH hwA => (q3_a8_card2_att e hwA).1 hwH
  have hd_HE : Disjoint H (q3E12Set H e) :=
    Finset.disjoint_left.mpr fun w hwH hwE => (q3_e12_card2_att e hwE).1 hwH
  have hd_HW : Disjoint H (attachClassQ3 H e ∅) :=
    Finset.disjoint_left.mpr fun w hwH hwW => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwW).1).2 hwH
  have hd_SA : Disjoint (q3S48Set H e) (q3A8Set H e) :=
    Finset.disjoint_left.mpr fun w hwS hwA => by
      have h1 := (Finset.mem_filter.mp hwS).2
      have h2 := (q3_a8_card2_att e hwA).2; omega
  have hd_SE : Disjoint (q3S48Set H e) (q3E12Set H e) :=
    Finset.disjoint_left.mpr fun w hwS hwE => by
      have h1 := (Finset.mem_filter.mp hwS).2
      have h2 := (q3_e12_card2_att e hwE).2; omega
  have hd_SW : Disjoint (q3S48Set H e) (attachClassQ3 H e ∅) :=
    Finset.disjoint_left.mpr fun w hwS hwW => by
      have h1 := (Finset.mem_filter.mp hwS).2
      rw [(Finset.mem_filter.mp hwW).2] at h1; simp at h1
  have hd_AE : Disjoint (q3A8Set H e) (q3E12Set H e) := q3_a8_disjoint_e12 e
  have hd_AW : Disjoint (q3A8Set H e) (attachClassQ3 H e ∅) :=
    Finset.disjoint_left.mpr fun w hwA hwW => by
      have h2 := (q3_a8_card2_att e hwA).2
      rw [(Finset.mem_filter.mp hwW).2] at h2; simp at h2
  have hd_EW : Disjoint (q3E12Set H e) (attachClassQ3 H e ∅) :=
    Finset.disjoint_left.mpr fun w hwE hwW => by
      have h2 := (q3_e12_card2_att e hwE).2
      rw [(Finset.mem_filter.mp hwW).2] at h2; simp at h2
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hd_HS
  · exact hd_HA
  · exact hd_HE
  · exact hd_HW
  · exact hd_HS.symm
  · exact (hij rfl).elim
  · exact hd_SA
  · exact hd_SE
  · exact hd_SW
  · exact hd_HA.symm
  · exact hd_SA.symm
  · exact (hij rfl).elim
  · exact hd_AE
  · exact hd_AW
  · exact hd_HE.symm
  · exact hd_SE.symm
  · exact hd_AE.symm
  · exact (hij rfl).elim
  · exact hd_EW
  · exact hd_HW.symm
  · exact hd_SW.symm
  · exact hd_AW.symm
  · exact hd_EW.symm
  · exact (hij rfl).elim

private lemma q3Cls5_card (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) (i : Fin 5) :
    (q3Cls5 H e i).card = q3Cls5Size i := by
  obtain ⟨hW0, _, hS48, _, hE12, _, hA8, _⟩ := conway99_q3_unique_outer_profile hG e
  have hH : H.card = 8 := by
    have h := Fintype.card_congr e.toEquiv
    rw [Fintype.card_fin] at h; change 8 = Fintype.card H at h
    rw [Fintype.card_coe] at h; exact h.symm
  fin_cases i
  · exact hH
  · exact hS48
  · exact hA8
  · exact hE12
  · exact hW0

private lemma q3Cls5_cover (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) :
    Finset.univ = Finset.univ.biUnion (q3Cls5 H e) := by
  refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
  rw [Finset.card_biUnion (fun i _ j _ hij => q3Cls5_pairwise_disjoint e hij),
    Finset.card_univ, hG.card_eq]
  rw [Finset.sum_congr rfl fun i _ => q3Cls5_card hG e i]
  decide

private lemma q3Cls5_row_sum (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) (A : Finset V) :
    dirEdgeCount G A (q3Cls5 H e 0) + dirEdgeCount G A (q3Cls5 H e 1) +
    dirEdgeCount G A (q3Cls5 H e 2) + dirEdgeCount G A (q3Cls5 H e 3) +
    dirEdgeCount G A (q3Cls5 H e 4) = 14 * A.card := by
  have htot : ∑ i : Fin 5, dirEdgeCount G A (q3Cls5 H e i) = 14 * A.card := by
    unfold dirEdgeCount
    rw [Finset.sum_comm]
    have hpt : ∀ x ∈ A, ∑ i : Fin 5, (G.neighborFinset x ∩ q3Cls5 H e i).card = 14 := fun x _ => by
      rw [← Finset.card_biUnion (fun i _ j _ hij =>
            (q3Cls5_pairwise_disjoint e hij).mono Finset.inter_subset_right Finset.inter_subset_right),
          ← Finset.inter_biUnion, ← q3Cls5_cover hG e, Finset.inter_univ, hG.srg.deg x]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [sum_fin5] at htot
  exact htot

/-- **Exact `5 × 5` Coarse Directed Edge-Count Realization (`conway99_q3_edgeMatrix5`):**
In ANY Conway-99 graph (NO `#L₂(3) = 0`, NO symmetry assumption), every induced `H ≅ Q₃` realizes
all `25` entries of `q3EdgeMatrix5 a b c` with `a = e(A₈, A₈)`, `b = E(A₈, E₁₂)`, `c = e(E₁₂, E₁₂)`,
and `|E(P₂₀)| = a + b + c`. -/
theorem conway99_q3_edgeMatrix5 (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) :
    let a : ℕ := inducedEdgeCard G (q3A8Set H e)
    let b : ℕ := dirEdgeCount G (q3A8Set H e) (q3E12Set H e)
    let c : ℕ := inducedEdgeCard G (q3E12Set H e)
    inducedEdgeCard G (q3P20Set H e) = a + b + c ∧
    ∀ i j : Fin 5,
      (dirEdgeCount G (q3Cls5 H e i) (q3Cls5 H e j) : ℤ) =
        q3EdgeMatrix5 (a : ℤ) (b : ℤ) (c : ℤ) i j := by
  let A8 := q3A8Set H e
  let E12 := q3E12Set H e
  let P20 := q3P20Set H e
  let S48 := q3S48Set H e
  let W0 := attachClassQ3 H e ∅
  let a : ℕ := inducedEdgeCard G A8
  let b : ℕ := dirEdgeCount G A8 E12
  let c : ℕ := inducedEdgeCard G E12
  obtain ⟨hW0_card, _, hS48_card, _, hE12_card, _, hA8_card, _⟩ :=
    conway99_q3_unique_outer_profile hG e
  obtain ⟨_, hP20_deg⟩ := conway99_q3_pointwise_w0_p20_degrees hG e
  obtain ⟨_, hdir_W0_P20, _, _, _, _⟩ := conway99_q3_w0_p20_edge_identities_and_rayleigh hG e
  have hP20_eq : P20 = A8 ∪ E12 := q3_p20_eq_a8_union_e12 hG e
  have hd_AE : Disjoint A8 E12 := q3_a8_disjoint_e12 e
  have hA8_shake : dirEdgeCount G A8 A8 = 2 * a := (conway99_subset_rayleigh_bound hG A8).1
  have hE12_shake : dirEdgeCount G E12 E12 = 2 * c := (conway99_subset_rayleigh_bound hG E12).1
  have hP20_shake : dirEdgeCount G P20 P20 = 2 * inducedEdgeCard G P20 :=
    (conway99_subset_rayleigh_bound hG P20).1
  have hEA : dirEdgeCount G E12 A8 = b := dirEdgeCount_comm_q3r E12 A8
  have hP20_dir : dirEdgeCount G P20 P20 = 2 * a + 2 * b + 2 * c := by
    rw [hP20_eq, dirEdgeCount_disjoint_union_left_q3r _ _ _ hd_AE,
      dirEdgeCount_disjoint_union_right_q3r _ _ _ hd_AE,
      dirEdgeCount_disjoint_union_right_q3r _ _ _ hd_AE,
      hA8_shake, hE12_shake, hEA]
    change 2 * a + b + (b + 2 * c) = 2 * a + 2 * b + 2 * c
    omega
  have hP20_edge : inducedEdgeCard G P20 = a + b + c := by omega
  -- Row 0 (`H`) exact directed counts
  have hHH : dirEdgeCount G H H = 24 := by
    have hbij : ∀ u : Fin 8, (G.neighborFinset (e u).1 ∩ H).card = 3 := fun u => by
      have hb : (G.neighborFinset (e u).1 ∩ H).card = (q3.neighborFinset u).card := by
        refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_
          (fun _ _ _ _ h => congrArg Subtype.val (e.symm.injective h)) ?_
        · intro x hx
          obtain ⟨hadj, hxH⟩ := Finset.mem_inter.mp hx
          exact (SimpleGraph.mem_neighborFinset q3 _ _).mpr
            (e.map_rel_iff.mp (by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hadj))
        · intro v hv
          exact ⟨(e v).1, Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
               (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset q3 _ _).mp hv)),
             (e v).2⟩, e.symm_apply_apply v⟩
      rw [hb]; exact (by decide : ∀ t : Fin 8, (q3.neighborFinset t).card = 3) u
    have hpt : ∀ x ∈ H, (G.neighborFinset x ∩ H).card = 3 := fun x hx => by
      have hx_eq : x = (e (e.symm ⟨x, hx⟩)).1 := by simp
      rw [hx_eq]; exact hbij _
    have hH8 : H.card = 8 := q3Cls5_card hG e 0
    unfold dirEdgeCount
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hH8]
  have hS48_H : dirEdgeCount G S48 H = 48 := by
    unfold dirEdgeCount
    have hpt : ∀ w ∈ S48, (G.neighborFinset w ∩ H).card = 1 := fun w hw => by
      rw [← q3_card_attachSet_r e w]; exact (Finset.mem_filter.mp hw).2
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hS48_card]
  have hA8_H : dirEdgeCount G A8 H = 16 := by
    unfold dirEdgeCount
    have hpt : ∀ w ∈ A8, (G.neighborFinset w ∩ H).card = 2 := fun w hw => by
      rw [← q3_card_attachSet_r e w]; exact (q3_a8_card2_att e hw).2
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hA8_card]
  have hE12_H : dirEdgeCount G E12 H = 24 := by
    unfold dirEdgeCount
    have hpt : ∀ w ∈ E12, (G.neighborFinset w ∩ H).card = 2 := fun w hw => by
      rw [← q3_card_attachSet_r e w]; exact (q3_e12_card2_att e hw).2
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hE12_card]
  have hW0_H : dirEdgeCount G W0 H = 0 := by
    unfold dirEdgeCount
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [← q3_card_attachSet_r e w, (Finset.mem_filter.mp hw).2]; simp
  -- `E[A₈, W₀] = 32 + 2a + b` and `E[E₁₂, W₀] = 48 + b + 2c` from pointwise `d_{W₀}(p) = 4 + d_{P₂₀}(p)`
  have hA8_W0 : dirEdgeCount G A8 W0 = 32 + 2 * a + b := by
    have hsub : A8 ⊆ P20 := by rw [hP20_eq]; exact Finset.subset_union_left
    have h1 : dirEdgeCount G A8 W0 = 32 + dirEdgeCount G A8 P20 := by
      unfold dirEdgeCount
      rw [Finset.sum_congr rfl fun p hp => hP20_deg p (hsub hp), Finset.sum_add_distrib,
        Finset.sum_const, smul_eq_mul, hA8_card]
    rw [h1, hP20_eq, dirEdgeCount_disjoint_union_right_q3r _ _ _ hd_AE, hA8_shake]
    change 32 + (2 * a + b) = 32 + 2 * a + b; omega
  have hE12_W0 : dirEdgeCount G E12 W0 = 48 + b + 2 * c := by
    have hsub : E12 ⊆ P20 := by rw [hP20_eq]; exact Finset.subset_union_right
    have h1 : dirEdgeCount G E12 W0 = 48 + dirEdgeCount G E12 P20 := by
      unfold dirEdgeCount
      rw [Finset.sum_congr rfl fun p hp => hP20_deg p (hsub hp), Finset.sum_add_distrib,
        Finset.sum_const, smul_eq_mul, hE12_card]
    rw [h1, hP20_eq, dirEdgeCount_disjoint_union_right_q3r _ _ _ hd_AE, hEA, hE12_shake]
    omega
  have hW0_W0 : dirEdgeCount G W0 W0 = 34 + 2 * a + 2 * b + 2 * c := by
    rw [hdir_W0_P20, hP20_dir]; omega
  -- Row-sum closures for `S₄₈` entries (cast directly to `ℤ` so subtractions never truncate!)
  have hrow_A8 := q3Cls5_row_sum hG e A8
  have hrow_E12 := q3Cls5_row_sum hG e E12
  have hrow_W0 := q3Cls5_row_sum hG e W0
  have hrow_S48 := q3Cls5_row_sum hG e S48
  change dirEdgeCount G A8 H + dirEdgeCount G A8 S48 + dirEdgeCount G A8 A8 +
    dirEdgeCount G A8 E12 + dirEdgeCount G A8 W0 = 14 * A8.card at hrow_A8
  change dirEdgeCount G E12 H + dirEdgeCount G E12 S48 + dirEdgeCount G E12 A8 +
    dirEdgeCount G E12 E12 + dirEdgeCount G E12 W0 = 14 * E12.card at hrow_E12
  change dirEdgeCount G W0 H + dirEdgeCount G W0 S48 + dirEdgeCount G W0 A8 +
    dirEdgeCount G W0 E12 + dirEdgeCount G W0 W0 = 14 * W0.card at hrow_W0
  change dirEdgeCount G S48 H + dirEdgeCount G S48 S48 + dirEdgeCount G S48 A8 +
    dirEdgeCount G S48 E12 + dirEdgeCount G S48 W0 = 14 * S48.card at hrow_S48
  have hW0_A8 : dirEdgeCount G W0 A8 = 32 + 2 * a + b := by rw [dirEdgeCount_comm_q3r, hA8_W0]
  have hW0_E12 : dirEdgeCount G W0 E12 = 48 + b + 2 * c := by rw [dirEdgeCount_comm_q3r, hE12_W0]
  have hA8_S48_Z : (dirEdgeCount G A8 S48 : ℤ) = 64 - 4 * (a : ℤ) - 2 * (b : ℤ) := by
    rw [hA8_H, hA8_shake, hA8_W0, hA8_card] at hrow_A8
    have hZ : (16 : ℤ) + (dirEdgeCount G A8 S48 : ℤ) + 2 * (a : ℤ) + (b : ℤ) +
        (32 + 2 * (a : ℤ) + (b : ℤ)) = 14 * 8 := by exact_mod_cast hrow_A8
    linarith
  have hE12_S48_Z : (dirEdgeCount G E12 S48 : ℤ) = 96 - 2 * (b : ℤ) - 4 * (c : ℤ) := by
    rw [hE12_H, hEA, hE12_shake, hE12_W0, hE12_card] at hrow_E12
    have hZ : (24 : ℤ) + (dirEdgeCount G E12 S48 : ℤ) + (b : ℤ) + 2 * (c : ℤ) +
        (48 + (b : ℤ) + 2 * (c : ℤ)) = 14 * 12 := by exact_mod_cast hrow_E12
    linarith
  have hW0_S48_Z : (dirEdgeCount G W0 S48 : ℤ) = 208 - 4 * (a : ℤ) - 4 * (b : ℤ) - 4 * (c : ℤ) := by
    rw [hW0_H, hW0_A8, hW0_E12, hW0_W0, hW0_card] at hrow_W0
    have hZ : (0 : ℤ) + (dirEdgeCount G W0 S48 : ℤ) + (32 + 2 * (a : ℤ) + (b : ℤ)) +
        (48 + (b : ℤ) + 2 * (c : ℤ)) + (34 + 2 * (a : ℤ) + 2 * (b : ℤ) + 2 * (c : ℤ)) = 14 * 23 := by
      exact_mod_cast hrow_W0
    linarith
  have hS48_A8_Z : (dirEdgeCount G S48 A8 : ℤ) = 64 - 4 * (a : ℤ) - 2 * (b : ℤ) := by
    rw [dirEdgeCount_comm_q3r]; exact hA8_S48_Z
  have hS48_E12_Z : (dirEdgeCount G S48 E12 : ℤ) = 96 - 2 * (b : ℤ) - 4 * (c : ℤ) := by
    rw [dirEdgeCount_comm_q3r]; exact hE12_S48_Z
  have hS48_W0_Z : (dirEdgeCount G S48 W0 : ℤ) = 208 - 4 * (a : ℤ) - 4 * (b : ℤ) - 4 * (c : ℤ) := by
    rw [dirEdgeCount_comm_q3r]; exact hW0_S48_Z
  have hS48_S48_Z : (dirEdgeCount G S48 S48 : ℤ) = 256 + 8 * (a : ℤ) + 8 * (b : ℤ) + 8 * (c : ℤ) := by
    rw [hS48_H, hS48_card] at hrow_S48
    have hZ : (48 : ℤ) + (dirEdgeCount G S48 S48 : ℤ) + (dirEdgeCount G S48 A8 : ℤ) +
        (dirEdgeCount G S48 E12 : ℤ) + (dirEdgeCount G S48 W0 : ℤ) = 14 * 48 := by
      exact_mod_cast hrow_S48
    linarith
  refine ⟨hP20_edge, fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  -- Row 0
  · change (dirEdgeCount G H H : ℤ) = 24; exact_mod_cast hHH
  · change (dirEdgeCount G H S48 : ℤ) = 48; rw [dirEdgeCount_comm_q3r]; exact_mod_cast hS48_H
  · change (dirEdgeCount G H A8 : ℤ) = 16; rw [dirEdgeCount_comm_q3r]; exact_mod_cast hA8_H
  · change (dirEdgeCount G H E12 : ℤ) = 24; rw [dirEdgeCount_comm_q3r]; exact_mod_cast hE12_H
  · change (dirEdgeCount G H W0 : ℤ) = 0; rw [dirEdgeCount_comm_q3r]; exact_mod_cast hW0_H
  -- Row 1
  · change (dirEdgeCount G S48 H : ℤ) = 48; exact_mod_cast hS48_H
  · exact hS48_S48_Z
  · exact hS48_A8_Z
  · exact hS48_E12_Z
  · exact hS48_W0_Z
  -- Row 2
  · change (dirEdgeCount G A8 H : ℤ) = 16; exact_mod_cast hA8_H
  · exact hA8_S48_Z
  · change (dirEdgeCount G A8 A8 : ℤ) = 2 * (a : ℤ); exact_mod_cast hA8_shake
  · rfl
  · change (dirEdgeCount G A8 W0 : ℤ) = 32 + 2 * (a : ℤ) + (b : ℤ); exact_mod_cast hA8_W0
  -- Row 3
  · change (dirEdgeCount G E12 H : ℤ) = 24; exact_mod_cast hE12_H
  · exact hE12_S48_Z
  · change (dirEdgeCount G E12 A8 : ℤ) = (b : ℤ); exact_mod_cast hEA
  · change (dirEdgeCount G E12 E12 : ℤ) = 2 * (c : ℤ); exact_mod_cast hE12_shake
  · change (dirEdgeCount G E12 W0 : ℤ) = 48 + (b : ℤ) + 2 * (c : ℤ); exact_mod_cast hE12_W0
  -- Row 4
  · change (dirEdgeCount G W0 H : ℤ) = 0; exact_mod_cast hW0_H
  · exact hW0_S48_Z
  · change (dirEdgeCount G W0 A8 : ℤ) = 32 + 2 * (a : ℤ) + (b : ℤ); exact_mod_cast hW0_A8
  · change (dirEdgeCount G W0 E12 : ℤ) = 48 + (b : ℤ) + 2 * (c : ℤ); exact_mod_cast hW0_E12
  · change (dirEdgeCount G W0 W0 : ℤ) = 34 + 2 * (a : ℤ) + 2 * (b : ℤ) + 2 * (c : ℤ)
    exact_mod_cast hW0_W0

/-- **Pure-`ℤ` `5`-Class Rayleigh Inequality on `Q₃` (`conway99_q3_rayleigh_5class`):**
In ANY Conway-99 graph (NO `#L₂(3) = 0`, NO symmetry assumption, ZERO floating point), for every
induced `H ≅ Q₃` and every zero-sum weight vector `w : Fin 5 → ℤ`
(`8 w₀ + 48 w₁ + 8 w₂ + 12 w₃ + 23 w₄ = 0`), we have `0 ≤ q3RayleighGap5 a b c w`. -/
theorem conway99_q3_rayleigh_5class (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) (w : Fin 5 → ℤ)
    (hsum : ∑ i : Fin 5, (q3Cls5Size i : ℤ) * w i = 0) :
    0 ≤ q3RayleighGap5
      (inducedEdgeCard G (q3A8Set H e) : ℤ)
      (dirEdgeCount G (q3A8Set H e) (q3E12Set H e) : ℤ)
      (inducedEdgeCard G (q3E12Set H e) : ℤ) w := by
  let f : V → ℤ := fun v => ∑ i : Fin 5, if v ∈ q3Cls5 H e i then w i else 0
  have hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (q3Cls5 H e i) (q3Cls5 H e j) :=
    fun _ _ hij => q3Cls5_pairwise_disjoint e hij
  have hf_on : ∀ (i : Fin 5) (v : V), v ∈ q3Cls5 H e i → f v = w i := fun i v hv => by
    dsimp only [f]
    rw [Finset.sum_eq_single i]
    · simp [hv]
    · intro j _ hji
      have hnot : v ∉ q3Cls5 H e j := Finset.disjoint_left.mp (hdisj i j hji.symm) hv
      simp [hnot]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hcov := q3Cls5_cover hG e
  have hf_sum : ∑ v : V, f v = 0 := by
    rw [hcov, Finset.sum_biUnion (fun i _ j _ hij => hdisj i j hij)]
    have hi : ∀ i : Fin 5, ∑ v ∈ q3Cls5 H e i, f v = (q3Cls5Size i : ℤ) * w i := fun i => by
      rw [Finset.sum_congr rfl fun v hv => hf_on i v hv, Finset.sum_const, nsmul_eq_mul,
        q3Cls5_card hG e i]
    rw [Finset.sum_congr rfl fun i _ => hi i]
    exact hsum
  have hf_sq : ∑ v : V, f v * f v = ∑ i : Fin 5, (q3Cls5Size i : ℤ) * (w i * w i) := by
    rw [hcov, Finset.sum_biUnion (fun i _ j _ hij => hdisj i j hij)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun v hv => by rw [hf_on i v hv], Finset.sum_const, nsmul_eq_mul,
      q3Cls5_card hG e i]
  have hf_quad : ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u =
      ∑ i : Fin 5, ∑ j : Fin 5,
        (dirEdgeCount G (q3Cls5 H e i) (q3Cls5 H e j) : ℤ) * (w i * w j) := by
    conv_lhs => rw [hcov, Finset.sum_biUnion (fun i _ j _ hij => hdisj i j hij)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hv : ∀ v ∈ q3Cls5 H e i, ∑ u ∈ G.neighborFinset v, f v * f u =
        ∑ j : Fin 5, ((G.neighborFinset v ∩ q3Cls5 H e j).card : ℤ) * (w i * w j) := fun v hv => by
      have hN : G.neighborFinset v = Finset.univ.biUnion fun j : Fin 5 => G.neighborFinset v ∩ q3Cls5 H e j := by
        rw [← Finset.inter_biUnion, ← hcov, Finset.inter_univ]
      conv_lhs => rw [hN]
      rw [Finset.sum_biUnion (fun a _ b _ hab =>
        (hdisj a b hab).mono Finset.inter_subset_right Finset.inter_subset_right)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_congr rfl fun u hu => by
            rw [hf_on i v hv, hf_on j u (Finset.mem_inter.mp hu).2],
          Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hv, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
    congr 1; unfold dirEdgeCount; push_cast; rfl
  have hray := conway99_rayleigh_le_three_int hG f hf_sum
  have hM := (conway99_q3_edgeMatrix5 hG e).2
  rw [hf_sq, hf_quad] at hray
  unfold q3RayleighGap5
  have hEq : ∑ i : Fin 5, ∑ j : Fin 5,
      (dirEdgeCount G (q3Cls5 H e i) (q3Cls5 H e j) : ℤ) * (w i * w j) =
      ∑ i : Fin 5, ∑ j : Fin 5,
        q3EdgeMatrix5 (inducedEdgeCard G (q3A8Set H e) : ℤ)
          (dirEdgeCount G (q3A8Set H e) (q3E12Set H e) : ℤ)
          (inducedEdgeCard G (q3E12Set H e) : ℤ) i j * (w i * w j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hM i j]
  rw [← hEq]
  exact hray

/-- **Universal `2`-Parameter Pure-`ℤ` Quadratic Inequality on `Q₃` (`conway99_q3_rayleigh_quad_form`):**
For EVERY induced `H ≅ Q₃` in ANY Conway-99 graph and EVERY `x, y : ℤ`:
`2 * (a * x² + b * x * y + c * y²) ≤ 20 * x² − 12 * x * y + 27 * y²`. -/
theorem conway99_q3_rayleigh_quad_form (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) (x y : ℤ) :
    let a : ℤ := (inducedEdgeCard G (q3A8Set H e) : ℤ)
    let b : ℤ := (dirEdgeCount G (q3A8Set H e) (q3E12Set H e) : ℤ)
    let c : ℤ := (inducedEdgeCard G (q3E12Set H e) : ℤ)
    2 * (a * (x * x) + b * (x * y) + c * (y * y)) ≤
      20 * (x * x) - 12 * (x * y) + 27 * (y * y) := by
  have h := conway99_q3_rayleigh_5class hG e (q3SchurWitness x y) (q3SchurWitness_sum_zero x y)
  rw [q3SchurWitness_gap_eq] at h
  linarith

/-- **Exact `2 × 2` Pure-`ℤ` Schur Cone on `Q₃` (`conway99_q3_schur_cone`):**
In ANY Conway-99 graph (NO `#L₂(3) = 0`, NO symmetry assumption, ZERO floating point), every
induced `H ≅ Q₃` satisfies:
`(6 + b)² ≤ 2 * (10 − a) * (27 − 2c)` (with `a ≤ 9` and `2c ≤ 27`), where
`a = E(A₈, A₈)`, `b = E(A₈, E₁₂)`, `c = E(E₁₂, E₁₂)`. -/
theorem conway99_q3_schur_cone (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) :
    let a : ℤ := (inducedEdgeCard G (q3A8Set H e) : ℤ)
    let b : ℤ := (dirEdgeCount G (q3A8Set H e) (q3E12Set H e) : ℤ)
    let c : ℤ := (inducedEdgeCard G (q3E12Set H e) : ℤ)
    a ≤ 9 ∧ 2 * c ≤ 27 ∧ (6 + b) * (6 + b) ≤ 2 * (10 - a) * (27 - 2 * c) := by
  let a : ℤ := (inducedEdgeCard G (q3A8Set H e) : ℤ)
  let b : ℤ := (dirEdgeCount G (q3A8Set H e) (q3E12Set H e) : ℤ)
  let c : ℤ := (inducedEdgeCard G (q3E12Set H e) : ℤ)
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have ha9 : a ≤ 9 := by
    have h := conway99_q3_rayleigh_quad_form hG e 9 2
    change 2 * (a * (9 * 9) + b * (9 * 2) + c * (2 * 2)) ≤ 20 * (9 * 9) - 12 * (9 * 2) + 27 * (2 * 2) at h
    have : 81 * a + 18 * b + 4 * c ≤ 756 := by linarith
    have : 81 * a ≤ 756 := by nlinarith
    omega
  have hc27 : 2 * c ≤ 27 := by
    have h := conway99_q3_rayleigh_quad_form hG e 0 1
    change 2 * (a * (0 * 0) + b * (0 * 1) + c * (1 * 1)) ≤ 20 * (0 * 0) - 12 * (0 * 1) + 27 * (1 * 1) at h
    linarith
  have hschur : (6 + b) * (6 + b) ≤ 2 * (10 - a) * (27 - 2 * c) := by
    have h := conway99_q3_rayleigh_quad_form hG e (6 + b) (2 * (10 - a))
    have hfac : (20 - 2 * a) * ((6 + b) * (6 + b)) - (12 + 2 * b) * ((6 + b) * (2 * (10 - a))) +
        (27 - 2 * c) * ((2 * (10 - a)) * (2 * (10 - a))) =
        2 * (10 - a) * (2 * (10 - a) * (27 - 2 * c) - (6 + b) * (6 + b)) := by ring
    have hnn : 0 ≤ 2 * (10 - a) * (2 * (10 - a) * (27 - 2 * c) - (6 + b) * (6 + b)) := by
      rw [← hfac]; linarith
    have hpos : 0 < 2 * (10 - a) := by omega
    nlinarith
  exact ⟨ha9, hc27, hschur⟩

/-- **Unconditional `|E(P₂₀)| ≤ 17` & `e(W₀, W₀) ∈ [17, 34]` Theorem (`conway99_q3_p20_and_w0_edge_bounds`):**
Via the explicit zero-sum witness `w = [15, -5, 6, 6, 0]` (`w_{W₀} = 0`), every induced `H ≅ Q₃`
in ANY Conway-99 graph satisfies `2 * |E(P₂₀)| ≤ 35`, hence **`|E(P₂₀)| ≤ 17`** and
**`17 ≤ e(W₀, W₀) ≤ 34`** (sharpening `Q3Profile.lean`'s `46 / 63` by `−29` edges!). -/
theorem conway99_q3_p20_and_w0_edge_bounds (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) :
    2 * inducedEdgeCard G (q3P20Set H e) ≤ 35 ∧
    inducedEdgeCard G (q3P20Set H e) ≤ 17 ∧
    17 ≤ inducedEdgeCard G (attachClassQ3 H e ∅) ∧
    inducedEdgeCard G (attachClassQ3 H e ∅) ≤ 34 := by
  let w : Fin 5 → ℤ | 0 => 15 | 1 => -5 | 2 => 6 | 3 => 6 | 4 => 0
  have hsum : ∑ i : Fin 5, (q3Cls5Size i : ℤ) * w i = 0 := by
    rw [sum_fin5]; change (8 : ℤ) * 15 + 48 * (-5) + 8 * 6 + 12 * 6 + 23 * 0 = 0; norm_num
  have hray := conway99_q3_rayleigh_5class hG e w hsum
  rw [q3RayleighGap5_expand] at hray
  dsimp only [w] at hray
  have hP20_abc := (conway99_q3_edgeMatrix5 hG e).1
  have hW0_eq := (conway99_q3_w0_p20_edge_identities_and_rayleigh hG e).2.2.1
  have h2le35 : 2 * inducedEdgeCard G (q3P20Set H e) ≤ 35 := by
    have hZ : (2 : ℤ) * ((inducedEdgeCard G (q3A8Set H e) : ℤ) +
        (dirEdgeCount G (q3A8Set H e) (q3E12Set H e) : ℤ) +
        (inducedEdgeCard G (q3E12Set H e) : ℤ)) ≤ 35 := by linarith
    have hN : 2 * (inducedEdgeCard G (q3A8Set H e) +
        dirEdgeCount G (q3A8Set H e) (q3E12Set H e) +
        inducedEdgeCard G (q3E12Set H e)) ≤ 35 := by zify; exact hZ
    omega
  exact ⟨h2le35, by omega, by omega, by omega⟩

/-- **Unconditional `E(A₈, A₈) ≤ 9` & `E(E₁₂, E₁₂) ≤ 12` Theorem (`conway99_q3_a8_and_e12_edge_bounds`):**
Via the explicit zero-sum witnesses `w = [9, -3, 12, -2, 0]` (`81a + 18b + 4c ≤ 756`) and
`w = [27, -9, -6, 22, 0]` (`9a + 30b + 100c ≤ 1260`), every induced `H ≅ Q₃` in ANY Conway-99
graph satisfies **`e(A₈, A₈) ≤ 9`** and **`e(E₁₂, E₁₂) ≤ 12`**. -/
theorem conway99_q3_a8_and_e12_edge_bounds (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) :
    let a := inducedEdgeCard G (q3A8Set H e)
    let b := dirEdgeCount G (q3A8Set H e) (q3E12Set H e)
    let c := inducedEdgeCard G (q3E12Set H e)
    81 * a + 18 * b + 4 * c ≤ 756 ∧ a ≤ 9 ∧
    9 * a + 30 * b + 100 * c ≤ 1260 ∧ c ≤ 12 := by
  let wA : Fin 5 → ℤ | 0 => 9 | 1 => -3 | 2 => 12 | 3 => -2 | 4 => 0
  have hsumA : ∑ i : Fin 5, (q3Cls5Size i : ℤ) * wA i = 0 := by
    rw [sum_fin5]; change (8 : ℤ) * 9 + 48 * (-3) + 8 * 12 + 12 * (-2) + 23 * 0 = 0; norm_num
  have hrayA := conway99_q3_rayleigh_5class hG e wA hsumA
  rw [q3RayleighGap5_expand] at hrayA
  dsimp only [wA] at hrayA
  have h81 : 81 * inducedEdgeCard G (q3A8Set H e) +
      18 * dirEdgeCount G (q3A8Set H e) (q3E12Set H e) +
      4 * inducedEdgeCard G (q3E12Set H e) ≤ 756 := by
    zify; linarith
  let wE : Fin 5 → ℤ | 0 => 27 | 1 => -9 | 2 => -6 | 3 => 22 | 4 => 0
  have hsumE : ∑ i : Fin 5, (q3Cls5Size i : ℤ) * wE i = 0 := by
    rw [sum_fin5]; change (8 : ℤ) * 27 + 48 * (-9) + 8 * (-6) + 12 * 22 + 23 * 0 = 0; norm_num
  have hrayE := conway99_q3_rayleigh_5class hG e wE hsumE
  rw [q3RayleighGap5_expand] at hrayE
  dsimp only [wE] at hrayE
  have h100 : 9 * inducedEdgeCard G (q3A8Set H e) +
      30 * dirEdgeCount G (q3A8Set H e) (q3E12Set H e) +
      100 * inducedEdgeCard G (q3E12Set H e) ≤ 1260 := by
    zify; linarith
  exact ⟨h81, by omega, h100, by omega⟩

/-- **Unconditional `E(A₈, A₈) + E(A₈, E₁₂) ≤ 17` Theorem (`conway99_q3_a8_plus_cross_edge_bound`):**
Via the explicit zero-sum witness `w = [6, -2, 3, 2, 0]` (`49a + 42b + 36c ≤ 724`), every induced
`H ≅ Q₃` in ANY Conway-99 graph satisfies **`e(A₈, A₈) + E(A₈, E₁₂) ≤ 17`** (and `E(A₈, E₁₂) ≤ 17`). -/
theorem conway99_q3_a8_plus_cross_edge_bound (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) :
    let a := inducedEdgeCard G (q3A8Set H e)
    let b := dirEdgeCount G (q3A8Set H e) (q3E12Set H e)
    let c := inducedEdgeCard G (q3E12Set H e)
    49 * a + 42 * b + 36 * c ≤ 724 ∧ a + b ≤ 17 ∧ b ≤ 17 := by
  let w : Fin 5 → ℤ | 0 => 6 | 1 => -2 | 2 => 3 | 3 => 2 | 4 => 0
  have hsum : ∑ i : Fin 5, (q3Cls5Size i : ℤ) * w i = 0 := by
    rw [sum_fin5]; change (8 : ℤ) * 6 + 48 * (-2) + 8 * 3 + 12 * 2 + 23 * 0 = 0; norm_num
  have hray := conway99_q3_rayleigh_5class hG e w hsum
  rw [q3RayleighGap5_expand] at hray
  dsimp only [w] at hray
  have h49 : 49 * inducedEdgeCard G (q3A8Set H e) +
      42 * dirEdgeCount G (q3A8Set H e) (q3E12Set H e) +
      36 * inducedEdgeCard G (q3E12Set H e) ≤ 724 := by
    zify; linarith
  exact ⟨h49, by omega, by omega⟩

end Q3RayleighTheory

end Graphs.Conway99
