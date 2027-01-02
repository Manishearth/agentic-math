import Graphs.Conway99.G8AffIdentities
import Graphs.Conway99.L23MinusE
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 Triangle-Shell `S₁₂` Gauge & Unconditional Prism / `g8[915]` Pareto Cut

Formalizes the zero-computer Triangle-Shell `S₁₂` proof breaking the `#g8[915] = 346.5` saturation
wall on **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)` (**zero symmetry, zero `#L₂(3) = 0`
assumption, zero floating point, zero `ℝ`, zero `native_decide`, zero `sorry`, strictly standard
axioms `[propext, Classical.choice, Quot.sound]`**):

Let `P` be the number of unlabeled induced triangular prisms (`K₃ □ K₂`), `L` the number of
unlabeled induced `L₂(3)` subgraphs, `G_tot = inducedSubgraphCount G g8915` the number of
unlabeled induced `g8[915] = L₂(3) − v` subgraphs, and `G₀` the number of **isolated** induced
`g8[915]` subgraphs (those not contained in any induced `L₂(3)`).

1. **Exact `K₃` / `C₄` Counts & Prism-Multiplicity Partition
   (`conway99_c4_partition_and_prism_counts`):**
   - `|K₃| = 231`, `|C₄| = 2,079` (every `C₄` in `srg(99, 14, 1, 2)` is induced);
   - Every `C₄` `Q` lies in `m(Q) ∈ {0, 1, 2}` induced prisms (`c₀ + c₁ + c₂ = 2,079`,
     `c₁ + 2 c₂ = 3 P`);
   - Exact bijection between `m(Q) = 2` `C₄`s and induced `g8[915]` subgraphs (`c₂ = G_tot`),
     splitting via `L23Structure.inducedL23_inter_law` and `L23MinusE` into `c₂ = 9 L + G₀`
     and `6 L + 2 G₀ ≤ P`.
2. **Triangle-Edge `4×` Double-Count (`conway99_triangle_edge_c4_double_count`):**
   Every `C₄` shares an edge (`|T ∩ Q| = 2`) with exactly `4` triangles, yielding
   `∑_T p_T = 2 P`, `∑_T c_i(T) = 4 c_i`, `∑_T g_T = 4 G₀`, `∑_T ℓ_T = 6 L`, and
   `∑_T (6 p_T + c₀(T)) = 8,316 + ∑_T c₂(T)`.
3. **Triangle-Shell `S₁₂` Gauge & Per-Triangle Cut (`conway99_triangle_shell_per_triangle_cut`):**
   Around each triangle `T = {a, b, c}`, transporting labels across the three `12`-vertex outer
   neighborhoods defines a permutation `π ∈ S₁₂` (`F = Fix(π)` of size `p_T ≤ 12`, `p_T ≠ 11`,
   `N = Fᶜ` of size `12 - p_T`) and three fixed-point-free involutions `α_a, α_b, α_c`.
   Using `3`-fold cyclic shell rotation, `conway99_g8915_no_triple_attach`, evenness of the three
   internal-pairing sets `S_a, S_b, S_c ⊆ N`, and triple-`2` saturation impossibility
   (`|S_a| = |S_b| = |S_c| = |E_{ab}| = |E_{bc}| = |E_{ca}| = 2 ⇒ |N(va r₁) ∩ N(vb r₂)| ≥ 3 > μ`),
   every triangle `T` satisfies `2 ℓ_T ≤ p_T`, `g_T ≤ c₀(T)`, `11 g_T ≤ 3 p_T + 7 c₀(T)`, and
   equivalently `4 g_T ≤ 3 (p_T - 2 ℓ_T) + 7 (c₀(T) - g_T) + 6 ℓ_T`.
4. **Unconditional Global Pareto Cut & `#g8[915] ≤ 338` (`conway99_prism_g8915_pareto_cut`):**
   Summing over all `231` triangles and eliminating `c₀ = 2,079 - 3 P + 9 L + G₀` yields:
   - **`39 P + 8 G₀ ≤ 29,106 + 126 L`**;
   - Combined with `6 L + 2 G₀ ≤ P`: **`43 G₀ + 54 L ≤ 14,553`** (so `G₀ ≤ (14,553 - 54 L) / 43`);
   - When **`#L₂(3) = 0`**: **`39 P + 8 · G_tot ≤ 29,106`**, **`G_tot ≤ 338`** (beating the
     `346.5` saturation wall), and **`P = 693 ⟹ G_tot ≤ 259`**.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Reference Graphs (`c4Graph`, `prismGraph`) and Finite Set Predicates -/

section RefGraphs

/-- Adjacency predicate of the triangular prism `K₃ □ K₂` on `Fin 6`:
triangles `{0, 1, 2}` and `{3, 4, 5}` joined by the matching `0-3, 1-4, 2-5`. -/
def prismAdj : Fin 6 → Fin 6 → Bool
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 0, 2 | 2, 0
  | 3, 4 | 4, 3 | 4, 5 | 5, 4 | 3, 5 | 5, 3
  | 0, 3 | 3, 0 | 1, 4 | 4, 1 | 2, 5 | 5, 2 => true
  | _, _ => false

/-- The `6`-vertex triangular prism graph `K₃ □ K₂`. -/
def prismGraph : SimpleGraph (Fin 6) where
  Adj i j := prismAdj i j = true
  symm := ⟨by intro i j; fin_cases i <;> fin_cases j <;> decide⟩
  loopless := ⟨by intro i; fin_cases i <;> decide⟩

instance : DecidableRel prismGraph.Adj := fun i j =>
  inferInstanceAs (Decidable (prismAdj i j = true))

/-- Predicate: `T : Finset V` induces a triangle `K₃` in `G`. -/
def IsTriangleSet {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  T.card = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v

/-- Predicate: `Q : Finset V` induces a `4`-cycle `C₄` (`4`-vertex `2`-regular) in `G`. -/
def IsC4Set {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Finset V) : Prop :=
  Q.card = 4 ∧ ∀ u ∈ Q, (G.neighborFinset u ∩ Q).card = 2

/-- Predicate: `K : Finset V` induces a triangular prism `K₃ □ K₂` in `G`. -/
def IsPrismSet {V : Type*} (G : SimpleGraph V) (K : Finset V) : Prop :=
  Nonempty (prismGraph ≃g G.induce (K : Set V))

open Classical in
/-- Finset of all unlabeled triangles `T : Finset V` in `G`. -/
noncomputable def trianglesFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finset (Finset V) :=
  Finset.univ.filter (IsTriangleSet G)

open Classical in
/-- Finset of all unlabeled induced `C₄` subsets `Q : Finset V` in `G`. -/
noncomputable def c4Finset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.filter (IsC4Set G)

open Classical in
/-- Finset of all unlabeled induced triangular prisms `K : Finset V` in `G`. -/
noncomputable def prismFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finset (Finset V) :=
  Finset.univ.filter (IsPrismSet G)

open Classical in
/-- Finset of all unlabeled induced `g8[915]` subgraphs `H : Finset V` in `G`. -/
noncomputable def g8915Finset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finset (Finset V) :=
  Finset.univ.filter (IsInducedG8915 G)

open Classical in
/-- Finset of all unlabeled induced `L₂(3)` subgraphs `M : Finset V` in `G`. -/
noncomputable def l23Finset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.filter (IsInducedL23 G)

open Classical in
/-- Finset of all unlabeled **isolated** induced `g8[915]` subgraphs (not contained in any
induced `L₂(3)`). -/
noncomputable def isoG8915Finset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset V) :=
  (g8915Finset G).filter fun H => ∀ M : Finset V, IsInducedL23 G M → ¬ H ⊆ M

/-- Number of unlabeled induced prisms `K` containing `Q`. -/
noncomputable def c4PrismCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (Q : Finset V) : ℕ :=
  ((prismFinset G).filter fun K => Q ⊆ K).card

/-- `C₄` subsets of `G` contained in exactly `m` induced prisms (`m ∈ {0, 1, 2}`). -/
noncomputable def c4Class {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) : Finset (Finset V) :=
  (c4Finset G).filter fun Q => c4PrismCount G Q = m

/-- `8`-vertex closure of a `C₄` `Q`: `Q` together with `triMate u v` for all adjacent
`u, v ∈ Q`. For `Q ∈ c4Class G 2`, this is the unique induced `g8[915]` with core `Q`. -/
noncomputable def g8915OfC4 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsConway99 G) (Q : Finset V) : Finset V :=
  Q ∪ Q.biUnion fun u => Q.biUnion fun v => if G.Adj u v then {triMate hG.srg u v} else ∅

/-- `C₄` subsets in `c4Class G 2` whose induced `g8[915]` closure is isolated (not in any `L₂(3)`). -/
noncomputable def isoC4Finset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsConway99 G) : Finset (Finset V) :=
  (c4Class G 2).filter fun Q => g8915OfC4 hG Q ∈ isoG8915Finset G

/-- Number of induced prisms containing triangle `T`. -/
noncomputable def triPrismCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (T : Finset V) : ℕ :=
  ((prismFinset G).filter fun K => T ⊆ K).card

/-- Number of `C₄`s in `c4Class G m` sharing an edge (`|T ∩ Q| = 2`) with triangle `T`. -/
noncomputable def triC4ClassCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) (T : Finset V) : ℕ :=
  ((c4Class G m).filter fun Q => (T ∩ Q).card = 2).card

/-- Number of isolated-`g8[915]` core `C₄`s sharing an edge (`|T ∩ Q| = 2`) with triangle `T`. -/
noncomputable def triIsoG8915Count {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsConway99 G) (T : Finset V) : ℕ :=
  ((isoC4Finset hG).filter fun Q => (T ∩ Q).card = 2).card

/-- Number of induced `L₂(3)` subgraphs containing triangle `T`. -/
noncomputable def triL23Count {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) : ℕ :=
  ((l23Finset G).filter fun M => T ⊆ M).card

private lemma card_prismGraph_tri :
    ((Finset.univ : Finset (Finset (Fin 6))).filter fun S =>
      S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → prismGraph.Adj u v) =
    {{0, 1, 2}, {3, 4, 5}} := by
  decide

private lemma card_prismGraph_c4 :
    ((Finset.univ : Finset (Finset (Fin 6))).filter fun S =>
      S.card = 4 ∧ ∀ u ∈ S, (prismGraph.neighborFinset u ∩ S).card = 2) =
    {{0, 1, 3, 4}, {1, 2, 4, 5}, {0, 2, 3, 5}} := by
  decide

private lemma double_count {α β : Type*} (A : Finset α) (B : Finset β) (R : α → β → Prop)
    [∀ a, DecidablePred (R a)] [∀ b, DecidablePred (R · b)] :
    ∑ a ∈ A, (B.filter fun b => R a b).card = ∑ b ∈ B, (A.filter fun a => R a b).card := by
  have h1 : ∀ a ∈ A, (B.filter fun b => R a b).card = ∑ b ∈ B, if R a b then 1 else 0 :=
    fun a _ => Finset.card_filter (fun b => R a b) B
  have h2 : ∀ b ∈ B, (A.filter fun a => R a b).card = ∑ a ∈ A, if R a b then 1 else 0 :=
    fun b _ => Finset.card_filter (fun a => R a b) A
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl fun b hb => (h2 b hb).symm]

private lemma card_even_of_fpf_invol {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (S : Finset α), S.card = n →
      ∀ f : α → α, (∀ x ∈ S, f x ∈ S) → (∀ x ∈ S, f (f x) = x) → (∀ x ∈ S, f x ≠ x) →
      ∃ k : ℕ, S.card = 2 * k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hS f hm hi hf
    by_cases h0 : S = ∅
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp h0
      have hfx : f x ∈ S := hm x hx
      have hne : f x ≠ x := hf x hx
      let S' : Finset α := (S.erase x).erase (f x)
      have hfx_er : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
      have hcard' : S'.card = n - 2 := by
        dsimp only [S']
        rw [Finset.card_erase_of_mem hfx_er, Finset.card_erase_of_mem hx, hS]
        omega
      have hge2 : 2 ≤ n := by
        have hpos : 0 < (S.erase x).card := Finset.card_pos.mpr ⟨f x, hfx_er⟩
        rw [Finset.card_erase_of_mem hx, hS] at hpos; omega
      have hsub : ∀ y ∈ S', y ∈ S := fun y hy =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
      obtain ⟨k, hk⟩ := ih (n - 2) (by omega) S' hcard' f
        (fun y hy => by
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hm y (hsub y hy)⟩⟩
          · intro hEq
            have hyx : y = x := by rw [← hi y (hsub y hy), hEq, hi x hx]
            exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy)).1 hyx
          · intro hEq
            have hyfx : y = f x := by rw [← hi y (hsub y hy), hEq]
            exact (Finset.mem_erase.mp hy).1 hyfx)
        (fun y hy => hi y (hsub y hy))
        (fun y hy => hf y (hsub y hy))
      exact ⟨k + 1, by omega⟩

private noncomputable def mkIsoOfFn {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α) (f : α → V)
    (hinj : Function.Injective f) (hadj : ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j)) :
    H ≃g G.induce ((Finset.univ.image f : Finset V) : Set V) where
  toEquiv := Equiv.ofBijective (fun i => ⟨f i, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact ⟨i, rfl⟩⟩
  map_rel_iff' := fun {i j} => (hadj i j).symm

/-- Transfer `|N_G(e i) ∩ A| = |N_H(i) ∩ S|` under an induced isomorphism `e : H ≃g G.induce M`. -/
private lemma card_neighbor_inter_iso {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph α} [DecidableRel H.Adj] {M : Finset V}
    (e : H ≃g G.induce (M : Set V)) (S : Finset α) (i : α) :
    (G.neighborFinset (e i).1 ∩ S.image (fun j => (e j).1)).card =
      (H.neighborFinset i ∩ S).card := by
  refine (Finset.card_bij (fun j _ => (e j).1) ?_
    (fun _ _ _ _ h => e.injective (Subtype.ext h)) ?_).symm
  · intro j hj
    rcases Finset.mem_inter.mp hj with ⟨hadj, hjS⟩
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
          (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset H _ _).mp hadj)),
       Finset.mem_image_of_mem _ hjS⟩
  · intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hadj, hwIm⟩
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hwIm
    exact ⟨j, Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset H _ _).mpr
          (e.map_rel_iff.mp ((SimpleGraph.mem_neighborFinset G _ _).mp hadj)), hjS⟩, rfl⟩

private lemma card_image_sub {V α : Type*} [DecidableEq V] [DecidableEq α]
    {G : SimpleGraph V} {H : SimpleGraph α} {M : Finset V}
    (e : H ≃g G.induce (M : Set V)) (S : Finset α) :
    (S.image fun j => (e j).1).card = S.card :=
  Finset.card_image_of_injective _ fun _ _ h => e.injective (Subtype.ext h)

private lemma exists_preimage_subset {V α : Type*} [Fintype α] [DecidableEq V] [DecidableEq α]
    {G : SimpleGraph V} {H : SimpleGraph α} {M : Finset V}
    (e : H ≃g G.induce (M : Set V)) {A : Finset V} (hA : A ⊆ M) :
    ∃ S : Finset α, A = S.image fun j => (e j).1 := by
  refine ⟨Finset.univ.filter fun j => (e j).1 ∈ A, ?_⟩
  ext w
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hw => ⟨e.symm ⟨w, hA hw⟩, by simpa using hw, by simp⟩,
    fun ⟨_, hj, h⟩ => h ▸ hj⟩

private noncomputable def induceImageIso {V α : Type*} [DecidableEq V] [DecidableEq α]
    {G : SimpleGraph V} {H : SimpleGraph α} {M : Finset V}
    (e : H ≃g G.induce (M : Set V)) (S : Finset α) :
    H.induce (S : Set α) ≃g G.induce ((S.image fun j => (e j).1 : Finset V) : Set V) where
  toEquiv := Equiv.ofBijective
    (fun p => ⟨(e p.1).1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ p.2)⟩)
    ⟨fun p q h => Subtype.ext (e.injective (Subtype.ext
      (show (e p.1).1 = (e q.1).1 from congrArg (fun z => z.1) h))),
     fun ⟨w, hw⟩ => by
       obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
       exact ⟨⟨j, hj⟩, rfl⟩⟩
  map_rel_iff' := fun {_ _} => e.map_rel_iff

private lemma card_sub_image_iso {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] [DecidableEq α] {G : SimpleGraph V} {H : SimpleGraph α} {M : Finset V}
    (e : H ≃g G.induce (M : Set V)) (P : Finset V → Prop) (Q : Finset α → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hiff : ∀ S : Finset α, P (S.image fun j => (e j).1) ↔ Q S) :
    ((Finset.univ.filter P).filter fun A => A ⊆ M).card = (Finset.univ.filter Q).card := by
  refine (Finset.card_bij (fun S _ => S.image fun j => (e j).1) ?_ ?_ ?_).symm
  · intro S hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hiff S).mpr (Finset.mem_filter.mp hS).2⟩, ?_⟩
    intro w hw; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; exact (e j).2
  · intro S₁ _ S₂ _ hEq
    ext j
    have hm : (e j).1 ∈ S₁.image (fun j => (e j).1) ↔ (e j).1 ∈ S₂.image (fun j => (e j).1) := by
      rw [hEq]
    simp only [Finset.mem_image] at hm
    exact ⟨fun h => by obtain ⟨k, hk, heq⟩ := hm.mp ⟨j, h, rfl⟩; rwa [e.injective (Subtype.ext heq)] at hk,
      fun h => by obtain ⟨k, hk, heq⟩ := hm.mpr ⟨j, h, rfl⟩; rwa [e.injective (Subtype.ext heq)] at hk⟩
  · intro A hA
    obtain ⟨hAP, hAM⟩ := Finset.mem_filter.mp hA
    obtain ⟨S, rfl⟩ := exists_preimage_subset e hAM
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff S).mp (Finset.mem_filter.mp hAP).2⟩, rfl⟩

end RefGraphs

/-! ### Section 2: `C₄` & Prism Structure, `|K₃| = 231`, `|C₄| = 2079`, `c₂ = 9 L + G₀` -/

section C4AndPrism

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma isC4Set_iff_cycle (Q : Finset V) :
    IsC4Set G Q ↔
      ∃ x₀ x₁ x₂ x₃ : V,
        x₀ ≠ x₂ ∧ x₁ ≠ x₃ ∧ ¬ G.Adj x₀ x₂ ∧ ¬ G.Adj x₁ x₃ ∧
        G.Adj x₀ x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ x₀ ∧
        Q = {x₀, x₁, x₂, x₃} := by
  constructor
  · rintro ⟨hcard, hreg⟩
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
    obtain ⟨x₁, x₃, h13, hnb0⟩ := Finset.card_eq_two.mp (hreg x₀ hx₀)
    have hx₁_m : x₁ ∈ G.neighborFinset x₀ ∩ Q := by rw [hnb0]; simp
    have hx₃_m : x₃ ∈ G.neighborFinset x₀ ∩ Q := by rw [hnb0]; simp
    have h01 : G.Adj x₀ x₁ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hx₁_m).1
    have h03 : G.Adj x₀ x₃ := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hx₃_m).1
    have hx₁ : x₁ ∈ Q := (Finset.mem_inter.mp hx₁_m).2
    have hx₃ : x₃ ∈ Q := (Finset.mem_inter.mp hx₃_m).2
    have hsub3 : ({x₀, x₁, x₃} : Finset V) ⊆ Q := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hc3 : ({x₀, x₁, x₃} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h13]
      · simp [G.ne_of_adj h01, G.ne_of_adj h03]
    have hrem : (Q \ {x₀, x₁, x₃}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub3, hcard, hc3]
    obtain ⟨x₂, hx₂_eq⟩ := Finset.card_eq_one.mp hrem
    have hx₂_s : x₂ ∈ Q \ {x₀, x₁, x₃} := by rw [hx₂_eq]; simp
    rcases Finset.mem_sdiff.mp hx₂_s with ⟨hx₂, hx₂_not⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₂_not
    have hQ : Q = {x₀, x₁, x₂, x₃} := by
      have hu := Finset.union_sdiff_of_subset hsub3
      rw [hx₂_eq] at hu
      rw [← hu]; ext w; simp; tauto
    have hn02 : ¬ G.Adj x₀ x₂ := by
      intro ha
      have hm : x₂ ∈ G.neighborFinset x₀ ∩ Q :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr ha, hx₂⟩
      rw [hnb0] at hm; simp [hx₂_not.2.1, hx₂_not.2.2] at hm
    have hsub2 : G.neighborFinset x₂ ∩ Q ⊆ {x₁, x₃} := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨ha, hwQ⟩
      rw [SimpleGraph.mem_neighborFinset] at ha
      rw [hQ] at hwQ; simp only [Finset.mem_insert, Finset.mem_singleton] at hwQ ⊢
      rcases hwQ with rfl | rfl | rfl | rfl
      · exact (hn02 ha.symm).elim
      · exact Or.inl rfl
      · exact (G.loopless.irrefl _ ha).elim
      · exact Or.inr rfl
    have hnb2 : G.neighborFinset x₂ ∩ Q = {x₁, x₃} :=
      Finset.eq_of_subset_of_card_le hsub2 (by rw [hreg x₂ hx₂, Finset.card_pair h13])
    have h12 : G.Adj x₁ x₂ := ((SimpleGraph.mem_neighborFinset G _ _).mp
      (Finset.mem_inter.mp (by rw [hnb2]; simp : x₁ ∈ G.neighborFinset x₂ ∩ Q)).1).symm
    have h23 : G.Adj x₂ x₃ := (SimpleGraph.mem_neighborFinset G _ _).mp
      (Finset.mem_inter.mp (by rw [hnb2]; simp : x₃ ∈ G.neighborFinset x₂ ∩ Q)).1
    have hn13 : ¬ G.Adj x₁ x₃ := by
      intro ha
      have hsub : ({x₀, x₂, x₃} : Finset V) ⊆ G.neighborFinset x₁ ∩ Q := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h01.symm, hx₀⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h12, hx₂⟩
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr ha, hx₃⟩
      have hle := Finset.card_le_card hsub
      rw [hreg x₁ hx₁, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] at hle
      · omega
      · simp [hx₂_not.2.2]
      · simp [Ne.symm hx₂_not.1, G.ne_of_adj h03]
    exact ⟨x₀, x₁, x₂, x₃, Ne.symm hx₂_not.1, h13, hn02, hn13, h01, h12, h23, h03.symm, hQ⟩
  · rintro ⟨x₀, x₁, x₂, x₃, h02ne, h13ne, hn02, hn13, h01, h12, h23, h30, rfl⟩
    have h01ne := G.ne_of_adj h01
    have h12ne := G.ne_of_adj h12
    have h23ne := G.ne_of_adj h23
    have h30ne := G.ne_of_adj h30
    have hreg4 : ∀ a b c d : V, a ≠ c → b ≠ d → ¬ G.Adj a c →
        G.Adj a b → G.Adj d a →
        (G.neighborFinset a ∩ ({a, b, c, d} : Finset V)).card = 2 := fun a b c d _ hbd hnac hab hda => by
      have heq : G.neighborFinset a ∩ ({a, b, c, d} : Finset V) = {b, d} := by
        ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨ha, rfl | rfl | rfl | rfl⟩
          · exact (G.loopless.irrefl _ ha).elim
          · exact Or.inl rfl
          · exact (hnac ha).elim
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hab, Or.inr (Or.inl rfl)⟩
          · exact ⟨hda.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      rw [heq, Finset.card_pair hbd]
    refine ⟨?_, fun u hu => ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23ne]
      · simp [h12ne, h13ne]
      · simp [h01ne, h02ne, h30ne.symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu | hu <;> rw [hu]
      · exact hreg4 x₀ x₁ x₂ x₃ h02ne h13ne hn02 h01 h30
      · have hs : ({x₀, x₁, x₂, x₃} : Finset V) = {x₁, x₂, x₃, x₀} := by ext w; simp; tauto
        rw [hs]; exact hreg4 x₁ x₂ x₃ x₀ h13ne h02ne.symm hn13 h12 h01
      · have hs : ({x₀, x₁, x₂, x₃} : Finset V) = {x₂, x₃, x₀, x₁} := by ext w; simp; tauto
        rw [hs]; exact hreg4 x₂ x₃ x₀ x₁ h02ne.symm h13ne.symm (fun h => hn02 h.symm) h23 h12
      · have hs : ({x₀, x₁, x₂, x₃} : Finset V) = {x₃, x₀, x₁, x₂} := by ext w; simp; tauto
        rw [hs]; exact hreg4 x₃ x₀ x₁ x₂ h13ne.symm h02ne (fun h => hn13 h.symm) h30 h23

private lemma card_trianglesFinset (hG : IsConway99 G) : (trianglesFinset G).card = 231 := by
  classical
  let E : Finset (V × V) := Finset.univ.filter fun p => G.Adj p.1 p.2
  have hE : E.card = 1386 := by
    have h1 : E.card = ∑ u : V, (G.neighborFinset u).card := by
      simp only [E, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
    rw [h1, Finset.sum_congr rfl fun u _ => hG.srg.deg u, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, hG.card_eq]
  have hdc := double_count E (trianglesFinset G) fun p T => p.1 ∈ T ∧ p.2 ∈ T
  have hL : ∀ p ∈ E, ((trianglesFinset G).filter fun T => p.1 ∈ T ∧ p.2 ∈ T).card = 1 := by
    intro ⟨u, v⟩ hp
    have huv : G.Adj u v := (Finset.mem_filter.mp hp).2
    let w := triMate hG.srg u v
    have huw := triMate_adj_left hG.srg huv
    have hvw := triMate_adj_right hG.srg huv
    have heq : ((trianglesFinset G).filter fun T => u ∈ T ∧ v ∈ T) = {{u, v, w}} := by
      ext T
      simp only [Finset.mem_filter, trianglesFinset, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hc3, hcl⟩, huT, hvT⟩
        have hsub : ({u, v} : Finset V) ⊆ T := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        have hrem : (T \ {u, v}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub, hc3, Finset.card_pair (G.ne_of_adj huv)]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrem
        have hzm : z ∈ T \ {u, v} := by rw [hz]; simp
        rcases Finset.mem_sdiff.mp hzm with ⟨hzT, hzn⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzn
        have hzw : z = w := triMate_eq_of_adj hG.srg huv
          (hcl u huT z hzT (Ne.symm hzn.1)) (hcl v hvT z hzT (Ne.symm hzn.2))
        have hu' := Finset.union_sdiff_of_subset hsub
        rw [hz, hzw] at hu'
        rw [← hu']; ext x; simp
      · rintro rfl
        refine ⟨⟨?_, fun x hx y hy hxy => ?_⟩, by simp, by simp⟩
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · exact Finset.notMem_singleton.mpr (G.ne_of_adj hvw)
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨G.ne_of_adj huv, G.ne_of_adj huw⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          all_goals first
            | exact (hxy rfl).elim | exact huv | exact huv.symm
            | exact huw | exact huw.symm | exact hvw | exact hvw.symm
    rw [heq, Finset.card_singleton]
  have hR : ∀ T ∈ trianglesFinset G, (E.filter fun p => p.1 ∈ T ∧ p.2 ∈ T).card = 6 := by
    intro T hT
    obtain ⟨hc3, hcl⟩ := (Finset.mem_filter.mp hT).2
    have heq : (E.filter fun p => p.1 ∈ T ∧ p.2 ∈ T) = T.offDiag := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, E, Finset.mem_univ, true_and, Finset.mem_offDiag]
      exact ⟨fun ⟨huv, hu, hv⟩ => ⟨hu, hv, G.ne_of_adj huv⟩,
        fun ⟨hu, hv, hne⟩ => ⟨hcl u hu v hv hne, hu, hv⟩⟩
    rw [heq, Finset.offDiag_card, hc3]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, mul_one, hE] at hdc
  omega

private lemma card_c4_of_nonadj (hG : IsConway99 G) {u v : V}
    (huv_ne : u ≠ v) (huv_na : ¬ G.Adj u v) :
    ((c4Finset G).filter fun Q => u ∈ Q ∧ v ∈ Q).card = 1 := by
  classical
  obtain ⟨x, y, hxy_ne, hcn⟩ := Finset.card_eq_two.mp (hG.srg.nonadj_common huv_ne huv_na)
  have hxm : x ∈ G.neighborFinset u ∩ G.neighborFinset v := by rw [hcn]; simp
  have hym : y ∈ G.neighborFinset u ∩ G.neighborFinset v := by rw [hcn]; simp
  have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hxm).1
  have hvx : G.Adj v x := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hxm).2
  have huy : G.Adj u y := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hym).1
  have hvy : G.Adj v y := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hym).2
  have hxy_na : ¬ G.Adj x y := fun ha =>
    huv_ne (Finset.card_le_one.mp (by rw [hG.srg.adj_common ha])
      u (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hux.symm,
        (SimpleGraph.mem_neighborFinset G _ _).mpr huy.symm⟩)
      v (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hvx.symm,
        (SimpleGraph.mem_neighborFinset G _ _).mpr hvy.symm⟩))
  have hstep : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      b ≠ d → a = u → c = v → ({a, b, c, d} : Finset V) = {u, x, v, y} := by
    rintro _ b _ d hab hbc hcd hda hbd rfl rfl
    have hsub : ({b, d} : Finset V) ⊆ {x, y} := by
      rw [← hcn]; intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hab,
          (SimpleGraph.mem_neighborFinset G _ _).mpr hbc.symm⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hda.symm,
          (SimpleGraph.mem_neighborFinset G _ _).mpr hcd⟩
    have hbd_eq : ({b, d} : Finset V) = {x, y} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hbd, Finset.card_pair hxy_ne])
    ext w
    have hw' : w ∈ ({b, d} : Finset V) ↔ w ∈ ({x, y} : Finset V) := by rw [hbd_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw' ⊢
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · rcases hw'.mp (Or.inl rfl) with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))]
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases hw'.mp (Or.inr rfl) with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))]
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · rcases hw'.mpr (Or.inl rfl) with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))]
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases hw'.mpr (Or.inr rfl) with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))]
  have hrot4 : ∀ p q r t : V, ({p, q, r, t} : Finset V) = {q, r, t, p} := by
    intro p q r t; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have heq : ((c4Finset G).filter fun Q => u ∈ Q ∧ v ∈ Q) = {{u, x, v, y}} := by
    ext Q
    simp only [Finset.mem_filter, c4Finset, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hQ, huQ, hvQ⟩
      obtain ⟨x₀, x₁, x₂, x₃, h02, h13, _, _, h01, h12, h23, h30, rfl⟩ := (isC4Set_iff_cycle Q).mp hQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at huQ hvQ
      rcases huQ with hu | hu | hu | hu <;> rcases hvQ with hv | hv | hv | hv
      · exact (huv_ne (hu.trans hv.symm)).elim
      · exact (huv_na (hu ▸ hv ▸ h01)).elim
      · exact hstep x₀ x₁ x₂ x₃ h01 h12 h23 h30 h13 hu.symm hv.symm
      · exact (huv_na (hu ▸ hv ▸ h30.symm)).elim
      · exact (huv_na (hu ▸ hv ▸ h01.symm)).elim
      · exact (huv_ne (hu.trans hv.symm)).elim
      · exact (huv_na (hu ▸ hv ▸ h12)).elim
      · exact (hrot4 x₀ x₁ x₂ x₃).trans (hstep x₁ x₂ x₃ x₀ h12 h23 h30 h01 h02.symm hu.symm hv.symm)
      · exact ((hrot4 x₀ x₁ x₂ x₃).trans (hrot4 x₁ x₂ x₃ x₀)).trans
          (hstep x₂ x₃ x₀ x₁ h23 h30 h01 h12 h13.symm hu.symm hv.symm)
      · exact (huv_na (hu ▸ hv ▸ h12.symm)).elim
      · exact (huv_ne (hu.trans hv.symm)).elim
      · exact (huv_na (hu ▸ hv ▸ h23)).elim
      · exact (huv_na (hu ▸ hv ▸ h30)).elim
      · exact (hrot4 x₃ x₀ x₁ x₂).symm.trans (hstep x₃ x₀ x₁ x₂ h30 h01 h12 h23 h02 hu.symm hv.symm)
      · exact (huv_na (hu ▸ hv ▸ h23.symm)).elim
      · exact (huv_ne (hu.trans hv.symm)).elim
    · rintro rfl
      exact ⟨(isC4Set_iff_cycle _).mpr
        ⟨u, x, v, y, huv_ne, hxy_ne, huv_na, hxy_na, hux, hvx.symm, hvy, huy.symm, rfl⟩,
        by simp, by simp⟩
  rw [heq, Finset.card_singleton]

private lemma card_c4Finset (hG : IsConway99 G) : (c4Finset G).card = 2079 := by
  classical
  let NE : Finset (V × V) := Finset.univ.filter fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2
  have hNE : NE.card = 8316 := by
    have h1 : NE.card = ∑ u : V, ((Finset.univ.erase u) \ G.neighborFinset u).card := by
      simp only [NE, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, ne_comm]
    have hpt : ∀ u : V, ((Finset.univ.erase u) \ G.neighborFinset u).card = 84 := fun u => by
      have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun v hv =>
        Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G _ _).mp hv)).symm,
          Finset.mem_univ v⟩
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, hG.card_eq, hG.srg.deg u]
    rw [h1, Finset.sum_congr rfl fun u _ => hpt u, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, hG.card_eq]
  have hdc := double_count NE (c4Finset G) fun p Q => p.1 ∈ Q ∧ p.2 ∈ Q
  have hL : ∀ p ∈ NE, ((c4Finset G).filter fun Q => p.1 ∈ Q ∧ p.2 ∈ Q).card = 1 :=
    fun p hp => card_c4_of_nonadj hG (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
  have hR : ∀ Q ∈ c4Finset G, (NE.filter fun p => p.1 ∈ Q ∧ p.2 ∈ Q).card = 4 := by
    intro Q hQ
    obtain ⟨h4, hreg⟩ := (Finset.mem_filter.mp hQ).2
    have hsplit : (NE.filter fun p => p.1 ∈ Q ∧ p.2 ∈ Q) =
        Q.offDiag \ (Q.offDiag.filter fun p => G.Adj p.1 p.2) := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_sdiff, NE, Finset.mem_univ, true_and,
        Finset.mem_offDiag]; tauto
    have hsub : (Q.offDiag.filter fun p => G.Adj p.1 p.2) ⊆ Q.offDiag := Finset.filter_subset _ _
    have hedge : (Q.offDiag.filter fun p => G.Adj p.1 p.2).card = 8 := by
      have hfp : Q.offDiag.filter (fun p => G.Adj p.1 p.2) =
          (Q ×ˢ Q).filter fun p => G.Adj p.1 p.2 := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
        exact ⟨fun ⟨⟨hu, hv, _⟩, ha⟩ => ⟨⟨hu, hv⟩, ha⟩,
          fun ⟨⟨hu, hv⟩, ha⟩ => ⟨⟨hu, hv, G.ne_of_adj ha⟩, ha⟩⟩
      rw [hfp, Finset.card_filter, Finset.sum_product]
      have hpt : ∀ u ∈ Q, (∑ v ∈ Q, if G.Adj u v then 1 else 0) = (G.neighborFinset u ∩ Q).card :=
        fun u _ => by
          rw [← Finset.card_filter]
          congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, and_comm]
      rw [Finset.sum_congr rfl hpt, Finset.sum_congr rfl hreg, Finset.sum_const, smul_eq_mul, h4]
    rw [hsplit, Finset.card_sdiff_of_subset hsub, Finset.offDiag_card, h4, hedge]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, mul_one, hNE] at hdc
  omega

private lemma triMate_comm (hG : IsConway99 G) {x y : V} (hxy : G.Adj x y) :
    triMate hG.srg x y = triMate hG.srg y x :=
  triMate_eq_of_adj hG.srg hxy.symm (triMate_adj_right hG.srg hxy) (triMate_adj_left hG.srg hxy)

/-- An oriented induced `C₄` `(x₀, x₁, x₂, x₃)` in Conway-99. -/
private structure C4Frame (G : SimpleGraph V) where
  x₀ : V
  x₁ : V
  x₂ : V
  x₃ : V
  h02 : x₀ ≠ x₂
  h13 : x₁ ≠ x₃
  hn02 : ¬ G.Adj x₀ x₂
  hn13 : ¬ G.Adj x₁ x₃
  h01 : G.Adj x₀ x₁
  h12 : G.Adj x₁ x₂
  h23 : G.Adj x₂ x₃
  h30 : G.Adj x₃ x₀

private def C4Frame.rot (C : C4Frame G) : C4Frame G where
  x₀ := C.x₁; x₁ := C.x₂; x₂ := C.x₃; x₃ := C.x₀
  h02 := C.h13; h13 := C.h02.symm
  hn02 := C.hn13; hn13 := fun h => C.hn02 h.symm
  h01 := C.h12; h12 := C.h23; h23 := C.h30; h30 := C.h01

private def C4Frame.verts (C : C4Frame G) : Finset V := {C.x₀, C.x₁, C.x₂, C.x₃}

private noncomputable def C4Frame.y₀ (hG : IsConway99 G) (C : C4Frame G) : V :=
  triMate hG.srg C.x₀ C.x₁

private lemma C4Frame.y₀_props (hG : IsConway99 G) (C : C4Frame G) :
    let y₀ := C.y₀ hG
    G.Adj C.x₀ y₀ ∧ G.Adj C.x₁ y₀ ∧
    y₀ ≠ C.x₀ ∧ y₀ ≠ C.x₁ ∧ y₀ ≠ C.x₂ ∧ y₀ ≠ C.x₃ ∧
    ¬ G.Adj y₀ C.x₂ ∧ ¬ G.Adj y₀ C.x₃ := by
  intro y₀
  have h0y : G.Adj C.x₀ y₀ := triMate_adj_left hG.srg C.h01
  have h1y : G.Adj C.x₁ y₀ := triMate_adj_right hG.srg C.h01
  have hy0 : y₀ ≠ C.x₀ := (G.ne_of_adj h0y).symm
  have hy1 : y₀ ≠ C.x₁ := (G.ne_of_adj h1y).symm
  have hy2 : y₀ ≠ C.x₂ := fun h => C.hn02 (h ▸ h0y)
  have hy3 : y₀ ≠ C.x₃ := fun h => C.hn13 (h ▸ h1y)
  have hn_y2 : ¬ G.Adj y₀ C.x₂ := fun ha => by
    have hsub : ({C.x₁, C.x₃, y₀} : Finset V) ⊆ G.neighborFinset C.x₀ ∩ G.neighborFinset C.x₂ := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr C.h01,
          (SimpleGraph.mem_neighborFinset G _ _).mpr C.h12.symm⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr C.h30.symm,
          (SimpleGraph.mem_neighborFinset G _ _).mpr C.h23⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h0y,
          (SimpleGraph.mem_neighborFinset G _ _).mpr ha.symm⟩
    have hle := Finset.card_le_card hsub
    rw [hG.srg.nonadj_common C.h02 C.hn02, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] at hle
    · omega
    · simp [hy3.symm]
    · simp [C.h13, hy1.symm]
  have hn_y3 : ¬ G.Adj y₀ C.x₃ := fun ha => by
    have hsub : ({C.x₀, C.x₂, y₀} : Finset V) ⊆ G.neighborFinset C.x₁ ∩ G.neighborFinset C.x₃ := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr C.h01.symm,
          (SimpleGraph.mem_neighborFinset G _ _).mpr C.h30⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr C.h12,
          (SimpleGraph.mem_neighborFinset G _ _).mpr C.h23.symm⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h1y,
          (SimpleGraph.mem_neighborFinset G _ _).mpr ha.symm⟩
    have hle := Finset.card_le_card hsub
    rw [hG.srg.nonadj_common C.h13 C.hn13, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] at hle
    · omega
    · simp [hy2.symm]
    · simp [C.h02, hy0.symm]
  exact ⟨h0y, h1y, hy0, hy1, hy2, hy3, hn_y2, hn_y3⟩

private lemma C4Frame.y₀_nadj_y₁ (hG : IsConway99 G) (C : C4Frame G) :
    let y₀ := C.y₀ hG
    let y₁ := C.rot.y₀ hG
    ¬ G.Adj y₀ y₁ ∧ y₀ ≠ y₁ ∧ y₀ ≠ C.rot.rot.y₀ hG ∧ y₀ ≠ C.rot.rot.rot.y₀ hG := by
  have p0 := C.y₀_props hG
  have p1 := C.rot.y₀_props hG
  have p2 := C.rot.rot.y₀_props hG
  have p3 := C.rot.rot.rot.y₀_props hG
  dsimp only [C4Frame.rot] at p1 p2 p3
  have hna : ¬ G.Adj (C.y₀ hG) (C.rot.y₀ hG) := fun ha =>
    p1.2.2.2.2.2.1 (Finset.card_le_one.mp (by rw [hG.srg.adj_common p0.2.1])
      (C.rot.y₀ hG) (Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr p1.1,
         (SimpleGraph.mem_neighborFinset G _ _).mpr ha⟩)
      C.x₀ (Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr C.h01.symm,
         (SimpleGraph.mem_neighborFinset G _ _).mpr p0.1.symm⟩))
  refine ⟨hna, fun h => p0.2.2.2.2.2.2.1 (h ▸ p1.2.1.symm),
    fun h => p0.2.2.2.2.2.2.1 (h ▸ p2.1.symm),
    fun h => p0.2.2.2.2.2.2.2 (h ▸ p3.1.symm)⟩

private noncomputable def mkIsoOfLt {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} (H : SimpleGraph (Fin n)) (f : Fin n → V)
    (hlt : ∀ i j : Fin n, i.val < j.val → f i ≠ f j ∧ (H.Adj i j ↔ G.Adj (f i) (f j))) :
    H ≃g G.induce ((Finset.univ.image f : Finset V) : Set V) :=
  mkIsoOfFn H f
    (fun i j hij => by
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact ((hlt i j h).1 hij).elim
      · exact Fin.ext h
      · exact ((hlt j i h).1 hij.symm).elim)
    (fun i j => by
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact (hlt i j h).2
      · obtain rfl := Fin.ext h
        exact ⟨fun ha => (H.loopless.irrefl _ ha).elim, fun ha => (G.loopless.irrefl _ ha).elim⟩
      · exact ⟨fun ha => ((hlt j i h).2.mp ha.symm).symm, fun ha => ((hlt j i h).2.mpr ha.symm).symm⟩)

private noncomputable def castInduceIso {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S T : Finset V} (h : S = T) : G.induce (S : Set V) ≃g G.induce (T : Set V) where
  toEquiv :=
    { toFun := fun x => ⟨x.1, h ▸ x.2⟩
      invFun := fun x => ⟨x.1, h.symm ▸ x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

private lemma card_pair_le_two {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α).card ≤ 2 := by
  by_cases h : a = b <;> simp [h]

private lemma card_triple_le_three {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 :=
  (Finset.card_insert_le a {b, c}).trans (Nat.succ_le_succ (card_pair_le_two b c))

private lemma fin6_lt_elim {P : Fin 6 → Fin 6 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h04 : P 0 4) (h05 : P 0 5)
    (h12 : P 1 2) (h13 : P 1 3) (h14 : P 1 4) (h15 : P 1 5)
    (h23 : P 2 3) (h24 : P 2 4) (h25 : P 2 5)
    (h34 : P 3 4) (h35 : P 3 5) (h45 : P 4 5) :
    ∀ i j : Fin 6, i.val < j.val → P i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | exact h01 | exact h02 | exact h03 | exact h04 | exact h05
    | exact h12 | exact h13 | exact h14 | exact h15
    | exact h23 | exact h24 | exact h25
    | exact h34 | exact h35 | exact h45

private lemma fin8_lt_elim {P : Fin 8 → Fin 8 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h04 : P 0 4) (h05 : P 0 5) (h06 : P 0 6) (h07 : P 0 7)
    (h12 : P 1 2) (h13 : P 1 3) (h14 : P 1 4) (h15 : P 1 5) (h16 : P 1 6) (h17 : P 1 7)
    (h23 : P 2 3) (h24 : P 2 4) (h25 : P 2 5) (h26 : P 2 6) (h27 : P 2 7)
    (h34 : P 3 4) (h35 : P 3 5) (h36 : P 3 6) (h37 : P 3 7)
    (h45 : P 4 5) (h46 : P 4 6) (h47 : P 4 7)
    (h56 : P 5 6) (h57 : P 5 7) (h67 : P 6 7) :
    ∀ i j : Fin 8, i.val < j.val → P i j := by
  intro i j hij
  fin_cases i
  · fin_cases j <;> first | exact absurd hij (by decide) | exact h01 | exact h02 | exact h03 | exact h04 | exact h05 | exact h06 | exact h07
  · fin_cases j <;> first | exact absurd hij (by decide) | exact h12 | exact h13 | exact h14 | exact h15 | exact h16 | exact h17
  · fin_cases j <;> first | exact absurd hij (by decide) | exact h23 | exact h24 | exact h25 | exact h26 | exact h27
  · fin_cases j <;> first | exact absurd hij (by decide) | exact h34 | exact h35 | exact h36 | exact h37
  · fin_cases j <;> first | exact absurd hij (by decide) | exact h45 | exact h46 | exact h47
  · fin_cases j <;> first | exact absurd hij (by decide) | exact h56 | exact h57
  · fin_cases j <;> first | exact absurd hij (by decide) | exact h67
  · fin_cases j <;> exact absurd hij (by decide)

private lemma C4Frame.mkPrism_mem (hG : IsConway99 G) (D : C4Frame G)
    (hy : G.Adj (D.y₀ hG) (D.rot.rot.y₀ hG)) :
    ({D.x₀, D.x₁, D.y₀ hG, D.x₃, D.x₂, D.rot.rot.y₀ hG} : Finset V) ∈ prismFinset G := by
  classical
  have p0 := D.y₀_props hG
  have p2 := D.rot.rot.y₀_props hG
  dsimp only [C4Frame.rot] at p2
  let f : Fin 6 → V := ![D.x₀, D.x₁, D.y₀ hG, D.x₃, D.x₂, D.rot.rot.y₀ hG]
  have himg : Finset.univ.image f = {D.x₀, D.x₁, D.y₀ hG, D.x₃, D.x₂, D.rot.rot.y₀ hG} := by
    have hu : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
    rw [hu]; simp only [Finset.image_insert, Finset.image_singleton]; rfl
  have he : ∀ (i j : Fin 6), prismAdj i j = true → G.Adj (f i) (f j) →
      f i ≠ f j ∧ (prismGraph.Adj i j ↔ G.Adj (f i) (f j)) := fun _ _ hp ha =>
    ⟨G.ne_of_adj ha, by simp [prismGraph, hp, ha]⟩
  have hn : ∀ (i j : Fin 6), prismAdj i j = false → f i ≠ f j → ¬ G.Adj (f i) (f j) →
      f i ≠ f j ∧ (prismGraph.Adj i j ↔ G.Adj (f i) (f j)) := fun _ _ hp hne hna =>
    ⟨hne, by simp [prismGraph, hp, hna]⟩
  have hlt := fin6_lt_elim (P := fun i j => f i ≠ f j ∧ (prismGraph.Adj i j ↔ G.Adj (f i) (f j)))
    (he 0 1 rfl D.h01)
    (he 0 2 rfl p0.1)
    (he 0 3 rfl D.h30.symm)
    (hn 0 4 rfl D.h02 D.hn02)
    (hn 0 5 rfl p2.2.2.2.2.1.symm (fun h => p2.2.2.2.2.2.2.1 h.symm))
    (he 1 2 rfl p0.2.1)
    (hn 1 3 rfl D.h13 D.hn13)
    (he 1 4 rfl D.h12)
    (hn 1 5 rfl p2.2.2.2.2.2.1.symm (fun h => p2.2.2.2.2.2.2.2 h.symm))
    (hn 2 3 rfl p0.2.2.2.2.2.1 p0.2.2.2.2.2.2.2)
    (hn 2 4 rfl p0.2.2.2.2.1 p0.2.2.2.2.2.2.1)
    (he 2 5 rfl hy)
    (he 3 4 rfl D.h23.symm)
    (he 3 5 rfl p2.2.1)
    (he 4 5 rfl p2.1)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(mkIsoOfLt prismGraph f hlt).trans (castInduceIso himg)⟩⟩

omit [Fintype V] in
private lemma pair_compl_of_four {a₁ a₂ b₁ b₂ p₁ p₂ q₁ q₂ : V}
    (hQ_eq : ({a₁, a₂, b₁, b₂} : Finset V) = {p₁, p₂, q₁, q₂})
    (hdisj : Disjoint ({a₁, a₂} : Finset V) {b₁, b₂})
    (hua : ({a₁, a₂} : Finset V) = {p₁, p₂})
    (n1 : p₁ ≠ q₁) (n2 : p₁ ≠ q₂) (n3 : p₂ ≠ q₁) (n4 : p₂ ≠ q₂) :
    ({b₁, b₂} : Finset V) = {q₁, q₂} := by
  have hu_sub : ({a₁, a₂} : Finset V) ∪ {b₁, b₂} = {p₁, p₂, q₁, q₂} := by
    rw [← hQ_eq]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have hv_eq : ({b₁, b₂} : Finset V) = {p₁, p₂, q₁, q₂} \ {p₁, p₂} :=
    (Finset.union_sdiff_cancel_left hdisj).symm.trans (by rw [hu_sub, hua])
  rw [hv_eq]; ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, ⟨ha, hb⟩⟩
    · exact (ha rfl).elim
    · exact (hb rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), n1.symm, n3.symm⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), n2.symm, n4.symm⟩

omit [Fintype V] in
private lemma finset_rot4 (p q r t : V) :
    ({p, q, r, t} : Finset V) = {q, r, t, p} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> [exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))],
    fun h => by rcases h with rfl | rfl | rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inl rfl]⟩

omit [Fintype V] [DecidableRel G.Adj] in
private lemma C4Frame.pair_edge_cases (C : C4Frame G) {a₁ a₂ b₁ b₂ : V}
    (hQ_eq : ({a₁, a₂, b₁, b₂} : Finset V) = {C.x₀, C.x₁, C.x₂, C.x₃})
    (hdisj : Disjoint ({a₁, a₂} : Finset V) {b₁, b₂})
    (hgu : G.Adj a₁ a₂) :
    (({a₁, a₂} : Finset V) = {C.x₀, C.x₁} ∧ ({b₁, b₂} : Finset V) = {C.x₂, C.x₃}) ∨
    (({a₁, a₂} : Finset V) = {C.x₂, C.x₃} ∧ ({b₁, b₂} : Finset V) = {C.x₀, C.x₁}) ∨
    (({a₁, a₂} : Finset V) = {C.x₁, C.x₂} ∧ ({b₁, b₂} : Finset V) = {C.x₃, C.x₀}) ∨
    (({a₁, a₂} : Finset V) = {C.x₃, C.x₀} ∧ ({b₁, b₂} : Finset V) = {C.x₁, C.x₂}) := by
  have hne01 := G.ne_of_adj C.h01; have hne12 := G.ne_of_adj C.h12
  have hne23 := G.ne_of_adj C.h23; have hne30 := G.ne_of_adj C.h30
  have hu1m : a₁ ∈ ({C.x₀, C.x₁, C.x₂, C.x₃} : Finset V) := hQ_eq ▸ by simp
  have hu2m : a₂ ∈ ({C.x₀, C.x₁, C.x₂, C.x₃} : Finset V) := hQ_eq ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu1m hu2m
  have hs2 := finset_rot4 C.x₀ C.x₁ C.x₂ C.x₃
  have hs1 := hs2.trans (finset_rot4 C.x₁ C.x₂ C.x₃ C.x₀)
  have hs3 := (finset_rot4 C.x₃ C.x₀ C.x₁ C.x₂).symm
  have h01 : ({a₁, a₂} : Finset V) = {C.x₀, C.x₁} →
      (({a₁, a₂} : Finset V) = {C.x₀, C.x₁} ∧ ({b₁, b₂} : Finset V) = {C.x₂, C.x₃}) := fun hp =>
    ⟨hp, pair_compl_of_four hQ_eq hdisj hp C.h02 hne30.symm hne12 C.h13⟩
  have h23 : ({a₁, a₂} : Finset V) = {C.x₂, C.x₃} →
      (({a₁, a₂} : Finset V) = {C.x₂, C.x₃} ∧ ({b₁, b₂} : Finset V) = {C.x₀, C.x₁}) := fun hp =>
    ⟨hp, pair_compl_of_four (hQ_eq.trans hs1) hdisj hp C.h02.symm hne12.symm hne30 C.h13.symm⟩
  have h12 : ({a₁, a₂} : Finset V) = {C.x₁, C.x₂} →
      (({a₁, a₂} : Finset V) = {C.x₁, C.x₂} ∧ ({b₁, b₂} : Finset V) = {C.x₃, C.x₀}) := fun hp =>
    ⟨hp, pair_compl_of_four (hQ_eq.trans hs2) hdisj hp C.h13 hne01.symm hne23 C.h02.symm⟩
  have h30 : ({a₁, a₂} : Finset V) = {C.x₃, C.x₀} →
      (({a₁, a₂} : Finset V) = {C.x₃, C.x₀} ∧ ({b₁, b₂} : Finset V) = {C.x₁, C.x₂}) := fun hp =>
    ⟨hp, pair_compl_of_four (hQ_eq.trans hs3) hdisj hp C.h13.symm hne23.symm hne01 C.h02⟩
  rcases hu1m with rfl | rfl | rfl | rfl <;> rcases hu2m with rfl | rfl | rfl | rfl
  · exact (G.loopless.irrefl _ hgu).elim
  · exact Or.inl (h01 rfl)
  · exact (C.hn02 hgu).elim
  · exact Or.inr (Or.inr (Or.inr (h30 (Finset.pair_comm _ _))))
  · exact Or.inl (h01 (Finset.pair_comm _ _))
  · exact (G.loopless.irrefl _ hgu).elim
  · exact Or.inr (Or.inr (Or.inl (h12 rfl)))
  · exact (C.hn13 hgu).elim
  · exact (C.hn02 hgu.symm).elim
  · exact Or.inr (Or.inr (Or.inl (h12 (Finset.pair_comm _ _))))
  · exact (G.loopless.irrefl _ hgu).elim
  · exact Or.inr (Or.inl (h23 rfl))
  · exact Or.inr (Or.inr (Or.inr (h30 rfl)))
  · exact (C.hn13 hgu.symm).elim
  · exact Or.inr (Or.inl (h23 (Finset.pair_comm _ _)))
  · exact (G.loopless.irrefl _ hgu).elim

private lemma C4Frame.prism_c4_pair_cls (hG : IsConway99 G) (C : C4Frame G) {K : Finset V}
    (e : prismGraph ≃g G.induce (K : Set V)) {S : Finset (Fin 6)}
    (hS_eq : C.verts = S.image fun j => (e j).1) (hcs4 : S.card = 4)
    {u₁ u₂ v₁ v₂ w₁ w₂ : Fin 6} (hSq : S = {u₁, u₂, v₁, v₂})
    (hu12 : prismGraph.Adj u₁ u₂) (huw1 : prismGraph.Adj u₁ w₁) (huw2 : prismGraph.Adj u₂ w₁)
    (hv12 : prismGraph.Adj v₁ v₂) (hvw1 : prismGraph.Adj v₁ w₂) (hvw2 : prismGraph.Adj v₂ w₂)
    (hww : prismGraph.Adj w₁ w₂)
    (huniv6 : (Finset.univ : Finset (Fin 6)) = {u₁, u₂, w₁, v₁, v₂, w₂}) :
    (K = {C.x₀, C.x₁, C.y₀ hG, C.x₃, C.x₂, C.rot.rot.y₀ hG} ∧ G.Adj (C.y₀ hG) (C.rot.rot.y₀ hG)) ∨
    (K = {C.x₁, C.x₂, C.rot.y₀ hG, C.x₀, C.x₃, C.rot.rot.rot.y₀ hG} ∧
      G.Adj (C.rot.y₀ hG) (C.rot.rot.rot.y₀ hG)) := by
  have hK_un : K = ({(e u₁).1, (e u₂).1} ∪ {(e v₁).1, (e v₂).1}) ∪ {(e w₁).1, (e w₂).1} := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have hm : e.symm ⟨x, hx⟩ ∈ ({u₁, u₂, w₁, v₁, v₂, w₂} : Finset (Fin 6)) := huniv6 ▸ Finset.mem_univ _
      have hev : ∀ q : Fin 6, e.symm ⟨x, hx⟩ = q → x = (e q).1 := fun q hq => by
        have := congrArg (fun p => (e p).1) hq; simpa using this
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (hev _ h)))
      · exact Or.inl (Or.inl (Or.inr (hev _ h)))
      · exact Or.inr (Or.inl (hev _ h))
      · exact Or.inl (Or.inr (Or.inl (hev _ h)))
      · exact Or.inl (Or.inr (Or.inr (hev _ h)))
      · exact Or.inr (Or.inr (hev _ h))
    · rintro (((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)) <;> exact (e _).2
  have hQ_eq : {(e u₁).1, (e u₂).1, (e v₁).1, (e v₂).1} = ({C.x₀, C.x₁, C.x₂, C.x₃} : Finset V) := by
    have := hS_eq.symm; rw [hSq] at this; simpa [C4Frame.verts] using this
  have hgu : G.Adj (e u₁).1 (e u₂).1 := e.map_rel_iff.mpr hu12
  have hgv : G.Adj (e v₁).1 (e v₂).1 := e.map_rel_iff.mpr hv12
  have hgw1 : (e w₁).1 = triMate hG.srg (e u₁).1 (e u₂).1 :=
    triMate_eq_of_adj hG.srg hgu (e.map_rel_iff.mpr huw1) (e.map_rel_iff.mpr huw2)
  have hgw2 : (e w₂).1 = triMate hG.srg (e v₁).1 (e v₂).1 :=
    triMate_eq_of_adj hG.srg hgv (e.map_rel_iff.mpr hvw1) (e.map_rel_iff.mpr hvw2)
  have hgww : G.Adj (e w₁).1 (e w₂).1 := e.map_rel_iff.mpr hww
  have hdisj : Disjoint ({(e u₁).1, (e u₂).1} : Finset V) {(e v₁).1, (e v₂).1} := by
    rw [hSq] at hcs4; rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
    · have heq : u₁ = v₁ := e.injective (Subtype.ext h); subst heq
      have hs : ({u₁, u₂, u₁, v₂} : Finset (Fin 6)) = {u₁, u₂, v₂} := by ext q; simp; tauto
      rw [hs] at hcs4; have := card_triple_le_three u₁ u₂ v₂; omega
    · have heq : u₁ = v₂ := e.injective (Subtype.ext h); subst heq
      have hs : ({u₁, u₂, v₁, u₁} : Finset (Fin 6)) = {u₁, u₂, v₁} := by ext q; simp; tauto
      rw [hs] at hcs4; have := card_triple_le_three u₁ u₂ v₁; omega
    · have heq : u₂ = v₁ := e.injective (Subtype.ext h); subst heq
      have hs : ({u₁, u₂, u₂, v₂} : Finset (Fin 6)) = {u₁, u₂, v₂} := by ext q; simp
      rw [hs] at hcs4; have := card_triple_le_three u₁ u₂ v₂; omega
    · have heq : u₂ = v₂ := e.injective (Subtype.ext h); subst heq
      have hs : ({u₁, u₂, v₁, u₂} : Finset (Fin 6)) = {u₁, u₂, v₁} := by ext q; simp; tauto
      rw [hs] at hcs4; have := card_triple_le_three u₁ u₂ v₁; omega
  have htm : ∀ {p q r t : V}, G.Adj p q → ({p, q} : Finset V) = {r, t} →
      triMate hG.srg p q = triMate hG.srg r t := by
    intro p q r t hpq hpqr
    have hp' : p ∈ ({r, t} : Finset V) := hpqr ▸ by simp
    have hq' : q ∈ ({r, t} : Finset V) := hpqr ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp' hq'
    rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
    · exact (G.loopless.irrefl _ hpq).elim
    · rfl
    · exact triMate_comm hG hpq
    · exact (G.loopless.irrefl _ hpq).elim
  rcases C.pair_edge_cases hQ_eq hdisj hgu with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · left
    have hw1e : (e w₁).1 = C.y₀ hG := hgw1.trans (htm hgu hu)
    have hw2e : (e w₂).1 = C.rot.rot.y₀ hG := hgw2.trans (htm hgv hv)
    exact ⟨by rw [hK_un, hu, hv, hw1e, hw2e]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto,
      by rwa [hw1e, hw2e] at hgww⟩
  · left
    have hw1e : (e w₁).1 = C.rot.rot.y₀ hG := hgw1.trans (htm hgu hu)
    have hw2e : (e w₂).1 = C.y₀ hG := hgw2.trans (htm hgv hv)
    exact ⟨by rw [hK_un, hu, hv, hw1e, hw2e]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto,
      by rw [hw1e, hw2e] at hgww; exact hgww.symm⟩
  · right
    have hw1e : (e w₁).1 = C.rot.y₀ hG := hgw1.trans (htm hgu hu)
    have hw2e : (e w₂).1 = C.rot.rot.rot.y₀ hG := hgw2.trans (htm hgv hv)
    exact ⟨by rw [hK_un, hu, hv, hw1e, hw2e]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto,
      by rwa [hw1e, hw2e] at hgww⟩
  · right
    have hw1e : (e w₁).1 = C.rot.rot.rot.y₀ hG := hgw1.trans (htm hgu hu)
    have hw2e : (e w₂).1 = C.rot.y₀ hG := hgw2.trans (htm hgv hv)
    exact ⟨by rw [hK_un, hu, hv, hw1e, hw2e]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto,
      by rw [hw1e, hw2e] at hgww; exact hgww.symm⟩

private lemma C4Frame.prisms_filter_eq (hG : IsConway99 G) (C : C4Frame G) :
    let y₀ := C.y₀ hG
    let y₁ := C.rot.y₀ hG
    let y₂ := C.rot.rot.y₀ hG
    let y₃ := C.rot.rot.rot.y₀ hG
    let K₀ : Finset V := {C.x₀, C.x₁, y₀, C.x₃, C.x₂, y₂}
    let K₁ : Finset V := {C.x₁, C.x₂, y₁, C.x₀, C.x₃, y₃}
    K₀ ≠ K₁ ∧
    (K₀ ∈ prismFinset G ↔ G.Adj y₀ y₂) ∧
    (K₁ ∈ prismFinset G ↔ G.Adj y₁ y₃) ∧
    (∀ K ∈ prismFinset G, C.verts ⊆ K → K = K₀ ∨ K = K₁) := by
  classical
  have honly : ∀ K ∈ prismFinset G, C.verts ⊆ K →
      (K = {C.x₀, C.x₁, C.y₀ hG, C.x₃, C.x₂, C.rot.rot.y₀ hG} ∧ G.Adj (C.y₀ hG) (C.rot.rot.y₀ hG)) ∨
      (K = {C.x₁, C.x₂, C.rot.y₀ hG, C.x₀, C.x₃, C.rot.rot.rot.y₀ hG} ∧
        G.Adj (C.rot.y₀ hG) (C.rot.rot.rot.y₀ hG)) := by
    intro K hK hsub
    obtain ⟨e⟩ := (Finset.mem_filter.mp hK).2
    obtain ⟨S, hS_eq⟩ := exists_preimage_subset e hsub
    have hC4 : IsC4Set G C.verts := (isC4Set_iff_cycle _).mpr
      ⟨C.x₀, C.x₁, C.x₂, C.x₃, C.h02, C.h13, C.hn02, C.hn13, C.h01, C.h12, C.h23, C.h30, rfl⟩
    have hcs4 : S.card = 4 := (card_image_sub e S).symm.trans (hS_eq ▸ hC4.1)
    have hS_mem : S ∈ ({{0, 1, 3, 4}, {1, 2, 4, 5}, {0, 2, 3, 5}} : Finset (Finset (Fin 6))) := by
      rw [← card_prismGraph_c4, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hcs4, fun i hi => ?_⟩
      have := hC4.2 (e i).1 (hS_eq ▸ Finset.mem_image_of_mem _ hi)
      rwa [hS_eq, card_neighbor_inter_iso] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS_mem
    rcases hS_mem with h | h | h
    · exact C.prism_c4_pair_cls hG e hS_eq hcs4 (w₁ := 2) (w₂ := 5) h (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact C.prism_c4_pair_cls hG e hS_eq hcs4 (w₁ := 0) (w₂ := 3) h (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact C.prism_c4_pair_cls hG e hS_eq hcs4 (w₁ := 1) (w₂ := 4) h (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hne : ({C.x₀, C.x₁, C.y₀ hG, C.x₃, C.x₂, C.rot.rot.y₀ hG} : Finset V) ≠
      {C.x₁, C.x₂, C.rot.y₀ hG, C.x₀, C.x₃, C.rot.rot.rot.y₀ hG} := by
    intro h
    have hm : C.y₀ hG ∈ ({C.x₁, C.x₂, C.rot.y₀ hG, C.x₀, C.x₃, C.rot.rot.rot.y₀ hG} : Finset V) := by
      rw [← h]; simp
    have p0 := C.y₀_props hG
    have q0 := C.y₀_nadj_y₁ hG
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with e | e | e | e | e | e
    · exact p0.2.2.2.1 e
    · exact p0.2.2.2.2.1 e
    · exact q0.2.1 e
    · exact p0.2.2.1 e
    · exact p0.2.2.2.2.2.1 e
    · exact q0.2.2.2 e
  have hsub0 : C.verts ⊆ {C.x₀, C.x₁, C.y₀ hG, C.x₃, C.x₂, C.rot.rot.y₀ hG} := by
    intro z hz; simp only [C4Frame.verts, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have hsub1 : C.verts ⊆ {C.x₁, C.x₂, C.rot.y₀ hG, C.x₀, C.x₃, C.rot.rot.rot.y₀ hG} := by
    intro z hz; simp only [C4Frame.verts, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  refine ⟨hne, ⟨fun hK => (honly _ hK hsub0).elim And.right (fun h => (hne h.1).elim), C.mkPrism_mem hG⟩,
    ⟨fun hK => (honly _ hK hsub1).elim (fun h => (hne h.1.symm).elim) And.right, C.rot.mkPrism_mem hG⟩,
    fun K hK hs => (honly K hK hs).imp And.left And.left⟩

private lemma C4Frame.prismCount_eq (hG : IsConway99 G) (C : C4Frame G) :
    c4PrismCount G C.verts =
      (if G.Adj (C.y₀ hG) (C.rot.rot.y₀ hG) then 1 else 0) +
      (if G.Adj (C.rot.y₀ hG) (C.rot.rot.rot.y₀ hG) then 1 else 0) := by
  obtain ⟨hne, h0, h1, hall⟩ := C.prisms_filter_eq hG
  set K₀ : Finset V := {C.x₀, C.x₁, C.y₀ hG, C.x₃, C.x₂, C.rot.rot.y₀ hG}
  set K₁ : Finset V := {C.x₁, C.x₂, C.rot.y₀ hG, C.x₀, C.x₃, C.rot.rot.rot.y₀ hG}
  have hsub0 : C.verts ⊆ K₀ := fun z hz => by simp [C4Frame.verts, K₀] at hz ⊢; tauto
  have hsub1 : C.verts ⊆ K₁ := fun z hz => by simp [C4Frame.verts, K₁] at hz ⊢; tauto
  have heq : (prismFinset G).filter (fun K => C.verts ⊆ K) =
      ({K₀, K₁} : Finset (Finset V)).filter fun K => K ∈ prismFinset G := by
    ext K; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hK, hs⟩ => ⟨hall K hK hs, hK⟩,
      fun ⟨hor, hK⟩ => ⟨hK, hor.elim (· ▸ hsub0) (· ▸ hsub1)⟩⟩
  rw [c4PrismCount, heq, Finset.card_filter, Finset.sum_pair hne]
  simp [h0, h1]

private lemma C4Frame.g8915OfC4_eq (hG : IsConway99 G) (C : C4Frame G) :
    g8915OfC4 hG C.verts =
      {C.rot.rot.rot.y₀ hG, C.rot.y₀ hG, C.y₀ hG, C.x₀, C.x₁, C.rot.rot.y₀ hG, C.x₃, C.x₂} := by
  ext z
  simp only [g8915OfC4, C4Frame.verts, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton]
  have htc : ∀ {a b : V}, G.Adj a b → triMate hG.srg b a = triMate hG.srg a b :=
    fun h => (triMate_comm hG h).symm
  constructor
  · rintro ((rfl | rfl | rfl | rfl) | ⟨u, hu, v, hv, hz⟩)
    · simp
    · simp
    · simp
    · simp
    · rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · simp at hz
      · simp [C.h01] at hz; simp [hz, C4Frame.y₀]
      · simp [C.hn02] at hz
      · simp [C.h30.symm, htc C.h30] at hz; simp [hz, C4Frame.y₀, C4Frame.rot]
      · simp [C.h01.symm, htc C.h01] at hz; simp [hz, C4Frame.y₀]
      · simp at hz
      · simp [C.h12] at hz; simp [hz, C4Frame.y₀, C4Frame.rot]
      · simp [C.hn13] at hz
      · simp [show ¬ G.Adj C.x₂ C.x₀ from fun h => C.hn02 h.symm] at hz
      · simp [C.h12.symm, htc C.h12] at hz; simp [hz, C4Frame.y₀, C4Frame.rot]
      · simp at hz
      · simp [C.h23] at hz; simp [hz, C4Frame.y₀, C4Frame.rot]
      · simp [C.h30] at hz; simp [hz, C4Frame.y₀, C4Frame.rot]
      · simp [show ¬ G.Adj C.x₃ C.x₁ from fun h => C.hn13 h.symm] at hz
      · simp [C.h23.symm, htc C.h23] at hz; simp [hz, C4Frame.y₀, C4Frame.rot]
      · simp at hz
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inr ⟨C.x₃, by simp, C.x₀, by simp, by simp [C.h30, C4Frame.y₀, C4Frame.rot]⟩
    · exact Or.inr ⟨C.x₁, by simp, C.x₂, by simp, by simp [C.h12, C4Frame.y₀, C4Frame.rot]⟩
    · exact Or.inr ⟨C.x₀, by simp, C.x₁, by simp, by simp [C.h01, C4Frame.y₀]⟩
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨C.x₂, by simp, C.x₃, by simp, by simp [C.h23, C4Frame.y₀, C4Frame.rot]⟩
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)

private lemma C4Frame.mkG8915Iso_hlt (hG : IsConway99 G) (C : C4Frame G)
    (h02 : G.Adj (C.y₀ hG) (C.rot.rot.y₀ hG))
    (h13 : G.Adj (C.rot.y₀ hG) (C.rot.rot.rot.y₀ hG)) :
    let f : Fin 8 → V :=
      ![C.rot.rot.rot.y₀ hG, C.rot.y₀ hG, C.y₀ hG, C.x₀, C.x₁, C.rot.rot.y₀ hG, C.x₃, C.x₂]
    ∀ i j : Fin 8, i.val < j.val → f i ≠ f j ∧ (g8915.Adj i j ↔ G.Adj (f i) (f j)) := by
  intro f
  have p0 := C.y₀_props hG
  have p1 := C.rot.y₀_props hG
  have p2 := C.rot.rot.y₀_props hG
  have p3 := C.rot.rot.rot.y₀_props hG
  have q0 := C.y₀_nadj_y₁ hG
  have q1 := C.rot.y₀_nadj_y₁ hG
  have q2 := C.rot.rot.y₀_nadj_y₁ hG
  have q3 := C.rot.rot.rot.y₀_nadj_y₁ hG
  dsimp only [C4Frame.rot] at p1 p2 p3 q1 q2 q3
  have he : ∀ (i j : Fin 8), g8915.Adj i j → G.Adj (f i) (f j) →
      f i ≠ f j ∧ (g8915.Adj i j ↔ G.Adj (f i) (f j)) := fun _ _ hp ha =>
    ⟨G.ne_of_adj ha, ⟨fun _ => ha, fun _ => hp⟩⟩
  have hn : ∀ (i j : Fin 8), ¬ g8915.Adj i j → f i ≠ f j → ¬ G.Adj (f i) (f j) →
      f i ≠ f j ∧ (g8915.Adj i j ↔ G.Adj (f i) (f j)) := fun _ _ hp hne hna =>
    ⟨hne, ⟨fun h => (hp h).elim, fun h => (hna h).elim⟩⟩
  exact fin8_lt_elim (P := fun i j => f i ≠ f j ∧ (g8915.Adj i j ↔ G.Adj (f i) (f j)))
    (he 0 1 (by decide) h13.symm)
    (hn 0 2 (by decide) q3.2.1 q3.1)
    (he 0 3 (by decide) p3.2.1.symm)
    (hn 0 4 (by decide) p3.2.2.2.2.1 p3.2.2.2.2.2.2.1)
    (hn 0 5 (by decide) q2.2.1.symm (fun h => q2.1 h.symm))
    (he 0 6 (by decide) p3.1.symm)
    (hn 0 7 (by decide) p3.2.2.2.2.2.1 p3.2.2.2.2.2.2.2)
    (hn 1 2 (by decide) q0.2.1.symm (fun h => q0.1 h.symm))
    (hn 1 3 (by decide) p1.2.2.2.2.2.1 p1.2.2.2.2.2.2.2)
    (he 1 4 (by decide) p1.1.symm)
    (hn 1 5 (by decide) q1.2.1 q1.1)
    (hn 1 6 (by decide) p1.2.2.2.2.1 p1.2.2.2.2.2.2.1)
    (he 1 7 (by decide) p1.2.1.symm)
    (he 2 3 (by decide) p0.1.symm)
    (he 2 4 (by decide) p0.2.1.symm)
    (he 2 5 (by decide) h02)
    (hn 2 6 (by decide) p0.2.2.2.2.2.1 p0.2.2.2.2.2.2.2)
    (hn 2 7 (by decide) p0.2.2.2.2.1 p0.2.2.2.2.2.2.1)
    (he 3 4 (by decide) C.h01)
    (hn 3 5 (by decide) p2.2.2.2.2.1.symm (fun h => p2.2.2.2.2.2.2.1 h.symm))
    (he 3 6 (by decide) C.h30.symm)
    (hn 3 7 (by decide) C.h02 C.hn02)
    (hn 4 5 (by decide) p2.2.2.2.2.2.1.symm (fun h => p2.2.2.2.2.2.2.2 h.symm))
    (hn 4 6 (by decide) C.h13 C.hn13)
    (he 4 7 (by decide) C.h12)
    (he 5 6 (by decide) p2.2.1.symm)
    (he 5 7 (by decide) p2.1.symm)
    (he 6 7 (by decide) C.h23.symm)

private noncomputable def C4Frame.mkG8915Iso (hG : IsConway99 G) (C : C4Frame G)
    (h02 : G.Adj (C.y₀ hG) (C.rot.rot.y₀ hG))
    (h13 : G.Adj (C.rot.y₀ hG) (C.rot.rot.rot.y₀ hG)) :
    g8915 ≃g G.induce ((g8915OfC4 hG C.verts : Finset V) : Set V) :=
  (mkIsoOfLt g8915
    ![C.rot.rot.rot.y₀ hG, C.rot.y₀ hG, C.y₀ hG, C.x₀, C.x₁, C.rot.rot.y₀ hG, C.x₃, C.x₂]
    (C.mkG8915Iso_hlt hG h02 h13)).trans
    (castInduceIso (by
      rw [C.g8915OfC4_eq hG]
      have hu : (Finset.univ : Finset (Fin 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
      rw [hu]; simp only [Finset.image_insert, Finset.image_singleton]; rfl))

private lemma C4Frame.mkG8915Iso_vals (hG : IsConway99 G) (C : C4Frame G)
    (h02 : G.Adj (C.y₀ hG) (C.rot.rot.y₀ hG))
    (h13 : G.Adj (C.rot.y₀ hG) (C.rot.rot.rot.y₀ hG)) :
    (C.mkG8915Iso hG h02 h13 0).1 = C.rot.rot.rot.y₀ hG ∧
    (C.mkG8915Iso hG h02 h13 1).1 = C.rot.y₀ hG ∧
    (C.mkG8915Iso hG h02 h13 2).1 = C.y₀ hG ∧
    (C.mkG8915Iso hG h02 h13 3).1 = C.x₀ ∧
    (C.mkG8915Iso hG h02 h13 4).1 = C.x₁ ∧
    (C.mkG8915Iso hG h02 h13 5).1 = C.rot.rot.y₀ hG ∧
    (C.mkG8915Iso hG h02 h13 6).1 = C.x₃ ∧
    (C.mkG8915Iso hG h02 h13 7).1 = C.x₂ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma g8915_three_nb_extends_l23 (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) {w : V} (hw : w ∉ H)
    (hge3 : 3 ≤ (attachSet e w).card) :
    attachSet e w = g8915Rim ∧ IsInducedL23 G (insert w H) := by
  have h20 := g8915_attachSet_mem_valid20 hG e hw
  have hvalid := (Finset.mem_filter.mp h20).2
  have hpair : ∀ a b : Fin 8, a ≠ b →
      ((g8915.neighborFinset a ∩ g8915.neighborFinset b).card + 1 ≤
        if g8915.Adj a b then 1 else 2) → a ∈ g8915Rim ∧ b ∈ g8915Rim := by decide
  have hsub : attachSet e w ⊆ g8915Rim := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (attachSet e w).card)
    intro x hx
    by_cases hxa : x = a
    · exact (hpair a b hab (hvalid a ha b hb hab)).1 |> (hxa ▸ ·)
    · exact (hpair x a hxa (hvalid x hx a ha hxa)).1
  have hcard_eq : (attachSet e w).card = (G.neighborFinset w ∩ H).card := by
    refine Finset.card_bij (fun i _ => (e i).1)
      (fun i hi => Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2, (e i).2⟩)
      (fun _ _ _ _ h => e.injective (Subtype.ext h))
      (fun x hx => ⟨e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hx).1⟩,
        congrArg Subtype.val (e.apply_symm_apply ⟨x, (Finset.mem_inter.mp hx).2⟩)⟩)
  have hne3 : (attachSet e w).card ≠ 3 := by
    rw [hcard_eq]; exact conway99_g8915_no_triple_attach hG ⟨e⟩ w hw
  have h4 : g8915Rim.card = 4 := by decide
  have hrim : attachSet e w = g8915Rim :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  exact ⟨hrim, g8915_rim_attach_gives_inducedL23 e hw hrim⟩

private lemma exists_c4Frame_of_mem {Q : Finset V} (hQ : Q ∈ c4Finset G) :
    ∃ C : C4Frame G, C.verts = Q := by
  classical
  obtain ⟨x₀, x₁, x₂, x₃, h02, h13, hn02, hn13, h01, h12, h23, h30, rfl⟩ :=
    (isC4Set_iff_cycle Q).mp (Finset.mem_filter.mp hQ).2
  exact ⟨⟨x₀, x₁, x₂, x₃, h02, h13, hn02, hn13, h01, h12, h23, h30⟩, rfl⟩

private lemma c4_prismCount_le_two (hG : IsConway99 G) {Q : Finset V} (hQ : Q ∈ c4Finset G) :
    c4PrismCount G Q ≤ 2 := by
  obtain ⟨C, rfl⟩ := exists_c4Frame_of_mem hQ
  rw [C.prismCount_eq hG]; split_ifs <;> omega

private lemma card_c4_in_prism {K : Finset V} (hK : K ∈ prismFinset G) :
    ((c4Finset G).filter fun Q => Q ⊆ K).card = 3 := by
  classical
  obtain ⟨e⟩ := (Finset.mem_filter.mp hK).2
  rw [c4Finset, card_sub_image_iso e (IsC4Set G)
    (fun S => S.card = 4 ∧ ∀ u ∈ S, (prismGraph.neighborFinset u ∩ S).card = 2)]
  · rw [card_prismGraph_c4]; decide
  · intro S; constructor
    · rintro ⟨h4, hreg⟩
      exact ⟨by rw [← h4, card_image_sub], fun i hi => by
        rw [← card_neighbor_inter_iso e S i]; exact hreg _ (Finset.mem_image_of_mem _ hi)⟩
    · rintro ⟨h4, hreg⟩
      refine ⟨by rw [card_image_sub, h4], fun w hw => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      rw [card_neighbor_inter_iso e S i]; exact hreg i hi

omit [DecidableRel G.Adj] in
private lemma card_tri_in_prism {K : Finset V} (hK : K ∈ prismFinset G) :
    ((trianglesFinset G).filter fun T => T ⊆ K).card = 2 := by
  classical
  obtain ⟨e⟩ := (Finset.mem_filter.mp hK).2
  rw [trianglesFinset, card_sub_image_iso e (IsTriangleSet G)
    (fun S => S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → prismGraph.Adj u v)]
  · rw [card_prismGraph_tri]; decide
  · intro S; constructor
    · rintro ⟨h3, hcl⟩
      exact ⟨(card_image_sub e S).symm.trans h3, fun i hi j hj hij =>
        e.map_rel_iff.mp (hcl _ (Finset.mem_image_of_mem _ hi) _ (Finset.mem_image_of_mem _ hj)
          (fun h => hij (e.injective (Subtype.ext h))))⟩
    · rintro ⟨h3, hcl⟩
      refine ⟨by rw [card_image_sub, h3], fun x hx y hy hxy => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact e.map_rel_iff.mpr (hcl i hi j hj fun h => hxy (h ▸ rfl))

private lemma c4Class2_g8915_bij (hG : IsConway99 G) :
    (∀ Q ∈ c4Class G 2, g8915OfC4 hG Q ∈ g8915Finset G ∧
      (g8915OfC4 hG Q).filter (fun u => (G.neighborFinset u ∩ g8915OfC4 hG Q).card = 4) = Q) ∧
    (∀ H ∈ g8915Finset G, ∃ Q ∈ c4Class G 2, g8915OfC4 hG Q = H) := by
  classical
  have hcore_g8 : ∀ (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)),
      H.filter (fun u => (G.neighborFinset u ∩ H).card = 4) =
        g8915Core.image (fun i => (e i).1) := by
    intro H e
    have hH_im : H = Finset.univ.image (fun i => (e i).1) := by
      ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hw => ⟨e.symm ⟨w, hw⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e i).2⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hwH, hd4⟩
      obtain ⟨i, rfl⟩ := (by rw [hH_im] at hwH; simpa using hwH : ∃ i, (e i).1 = w)
      have hd := card_neighbor_inter_iso e Finset.univ i
      rw [← hH_im] at hd; rw [hd] at hd4
      exact ⟨i, (by decide : ∀ j : Fin 8, (g8915.neighborFinset j ∩ Finset.univ).card = 4 →
        j ∈ g8915Core) i hd4, rfl⟩
    · rintro ⟨i, hiC, rfl⟩
      refine ⟨(e i).2, ?_⟩
      have hd := card_neighbor_inter_iso e Finset.univ i
      rw [← hH_im] at hd; rw [hd]
      exact (by decide : ∀ j : Fin 8, j ∈ g8915Core →
        (g8915.neighborFinset j ∩ Finset.univ).card = 4) i hiC
  constructor
  · intro Q hQ
    obtain ⟨hQ4, hpm⟩ := Finset.mem_filter.mp hQ
    obtain ⟨C, rfl⟩ := exists_c4Frame_of_mem hQ4
    rw [C.prismCount_eq hG] at hpm
    have h02 : G.Adj (C.y₀ hG) (C.rot.rot.y₀ hG) := by
      by_contra h; rw [ite_eq_right h] at hpm
      by_cases h1 : G.Adj (C.rot.y₀ hG) (C.rot.rot.rot.y₀ hG) <;> simp [h1] at hpm
    have h13 : G.Adj (C.rot.y₀ hG) (C.rot.rot.rot.y₀ hG) := by
      by_contra h; rw [ite_eq_right h] at hpm
      by_cases h1 : G.Adj (C.y₀ hG) (C.rot.rot.y₀ hG) <;> simp [h1] at hpm
    let e := C.mkG8915Iso hG h02 h13
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e⟩⟩, ?_⟩
    rw [hcore_g8 _ e]
    have hv := C.mkG8915Iso_vals hG h02 h13
    have hv3 : (e 3).1 = C.x₀ := hv.2.2.2.1
    have hv4 : (e 4).1 = C.x₁ := hv.2.2.2.2.1
    have hv6 : (e 6).1 = C.x₃ := hv.2.2.2.2.2.2.1
    have hv7 : (e 7).1 = C.x₂ := hv.2.2.2.2.2.2.2
    ext w
    simp only [g8915Core, C4Frame.verts, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases hi with rfl | rfl | rfl | rfl
      · exact Or.inl hv3
      · exact Or.inr (Or.inl hv4)
      · exact Or.inr (Or.inr (Or.inr hv6))
      · exact Or.inr (Or.inr (Or.inl hv7))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨3, by simp, hv3⟩
      · exact ⟨4, by simp, hv4⟩
      · exact ⟨7, by simp, hv7⟩
      · exact ⟨6, by simp, hv6⟩
  · intro H hH
    obtain ⟨e⟩ := (Finset.mem_filter.mp hH).2
    let C : C4Frame G :=
      { x₀ := (e 3).1, x₁ := (e 4).1, x₂ := (e 7).1, x₃ := (e 6).1,
        h02 := fun h => by have := e.injective (Subtype.ext h); simp at this,
        h13 := fun h => by have := e.injective (Subtype.ext h); simp at this,
        hn02 := fun h => absurd (e.map_rel_iff.mp h) (by decide),
        hn13 := fun h => absurd (e.map_rel_iff.mp h) (by decide),
        h01 := e.map_rel_iff.mpr (by decide),
        h12 := e.map_rel_iff.mpr (by decide),
        h23 := e.map_rel_iff.mpr (by decide),
        h30 := e.map_rel_iff.mpr (by decide) }
    have hy0 : C.y₀ hG = (e 2).1 :=
      (triMate_eq_of_adj hG.srg C.h01 (e.map_rel_iff.mpr (by decide)) (e.map_rel_iff.mpr (by decide))).symm
    have hy1 : C.rot.y₀ hG = (e 1).1 :=
      (triMate_eq_of_adj hG.srg C.h12 (e.map_rel_iff.mpr (by decide)) (e.map_rel_iff.mpr (by decide))).symm
    have hy2 : C.rot.rot.y₀ hG = (e 5).1 :=
      (triMate_eq_of_adj hG.srg C.h23 (e.map_rel_iff.mpr (by decide)) (e.map_rel_iff.mpr (by decide))).symm
    have hy3 : C.rot.rot.rot.y₀ hG = (e 0).1 :=
      (triMate_eq_of_adj hG.srg C.h30 (e.map_rel_iff.mpr (by decide)) (e.map_rel_iff.mpr (by decide))).symm
    have h02 : G.Adj (C.y₀ hG) (C.rot.rot.y₀ hG) := by rw [hy0, hy2]; exact e.map_rel_iff.mpr (by decide)
    have h13 : G.Adj (C.rot.y₀ hG) (C.rot.rot.rot.y₀ hG) := by rw [hy1, hy3]; exact e.map_rel_iff.mpr (by decide)
    refine ⟨C.verts, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isC4Set_iff_cycle _).mpr ⟨C.x₀, C.x₁, C.x₂, C.x₃, C.h02, C.h13, C.hn02, C.hn13,
        C.h01, C.h12, C.h23, C.h30, rfl⟩⟩, by rw [C.prismCount_eq hG, ite_eq_left h02, ite_eq_left h13]⟩, ?_⟩
    rw [C.g8915OfC4_eq hG, hy0, hy1, hy2, hy3]
    ext w
    simp only [C, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact (e _).2
    · intro hw
      have hi := e.apply_symm_apply ⟨w, hw⟩
      generalize hk : e.symm ⟨w, hw⟩ = k at hi
      have hwk : w = (e k).1 := (congrArg Subtype.val hi).symm
      rw [hwk]; fin_cases k <;> simp

private lemma rook3_erase_iso_g8915 (p₀ : Fin 3 × Fin 3) :
    Nonempty (g8915 ≃g rook3.induce (((Finset.univ : Finset (Fin 3 × Fin 3)).erase p₀ : Finset _) : Set _)) := by
  let f : Fin 8 → Fin 3 × Fin 3 := fun i => g8915Pt i + p₀
  have hf0_inj : Function.Injective g8915Pt := by decide
  have hf0_ne : ∀ i : Fin 8, g8915Pt i ≠ (0, 0) := by decide
  have hf0_surj : ∀ q : Fin 3 × Fin 3, q ≠ (0, 0) → ∃ i : Fin 8, g8915Pt i = q := by decide
  have hf_inj : Function.Injective f := fun _ _ h => hf0_inj (add_right_cancel h)
  have hf_img : Finset.univ.image f = (Finset.univ : Finset (Fin 3 × Fin 3)).erase p₀ := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true, f]
    constructor
    · rintro ⟨i, rfl⟩ h
      have h0 : g8915Pt i = 0 := by have := congrArg (· - p₀) h; simpa using this
      exact hf0_ne i h0
    · intro hne
      obtain ⟨i, hi⟩ := hf0_surj (q - p₀) (sub_ne_zero.mpr hne)
      exact ⟨i, by rw [hi, sub_add_cancel]⟩
  have hf_adj : ∀ i j : Fin 8, g8915.Adj i j ↔ rook3.Adj (f i) (f j) := by
    intro i j
    simp only [g8915, rook3, f, ne_eq, hf_inj.eq_iff, Prod.fst_add, Prod.snd_add, add_left_inj]
  exact ⟨(mkIsoOfFn g8915 f hf_inj hf_adj).trans
    (RelIso.cast (by rw [hf_img]) (by rw [hf_img]))⟩

private lemma fin3_triple_eq {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> intro x <;> fin_cases x <;> simp_all

private lemma rook3_tri_iff (S : Finset (Fin 3 × Fin 3)) :
    (S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → rook3.Adj u v) ↔
      (∃ r : Fin 3, S = {(r, 0), (r, 1), (r, 2)}) ∨
      (∃ c : Fin 3, S = {(0, c), (1, c), (2, c)}) := by
  constructor
  · rintro ⟨h3, hcl⟩
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨q, r, hqr, her⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hp, h3] : (S.erase p).card = 2)
    have hq_e : q ∈ S.erase p := by rw [her]; simp
    have hr_e : r ∈ S.erase p := by rw [her]; simp
    have hpq : rook3.Adj p q := hcl p hp q (Finset.mem_of_mem_erase hq_e) (Finset.mem_erase.mp hq_e).1.symm
    have hpr : rook3.Adj p r := hcl p hp r (Finset.mem_of_mem_erase hr_e) (Finset.mem_erase.mp hr_e).1.symm
    have hqr_a : rook3.Adj q r := hcl q (Finset.mem_of_mem_erase hq_e) r (Finset.mem_of_mem_erase hr_e) hqr
    have hS : S = {p, q, r} := by
      have := Finset.insert_erase hp; rw [her] at this; exact this.symm
    rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩; rcases r with ⟨r₁, r₂⟩
    simp only [rook3, ne_eq, Prod.mk.injEq, not_and] at hpq hpr hqr_a
    rcases hpq.2 with h1 | h2
    · subst h1
      have hpq2 : p₂ ≠ q₂ := hpq.1 rfl
      rcases hpr.2 with hr1 | hr2
      · subst hr1
        left; refine ⟨p₁, ?_⟩
        rw [hS]; ext ⟨x₁, x₂⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        have hcov := fin3_triple_eq hpq2 (hpr.1 rfl) (hqr_a.1 rfl) x₂
        have hx : x₂ = 0 ∨ x₂ = 1 ∨ x₂ = 2 := by fin_cases x₂ <;> simp
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> (rcases hx with rfl | rfl | rfl <;> simp [h])
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> (rcases hcov with rfl | rfl | rfl <;> simp [h])
      · have hpr1 : p₁ ≠ r₁ := fun h => hpr.1 h hr2
        rcases hqr_a.2 with h | h
        · exact (hpr1 h).elim
        · exact (hpq2 (hr2.trans h.symm)).elim
    · subst h2
      have hpq1 : p₁ ≠ q₁ := fun h => hpq.1 h rfl
      rcases hpr.2 with hr1 | hr2
      · have hpr2 : p₂ ≠ r₂ := hpr.1 hr1
        rcases hqr_a.2 with h | h
        · exact (hpq1 (hr1.trans h.symm)).elim
        · exact (hpr2 h).elim
      · subst hr2
        right; refine ⟨p₂, ?_⟩
        rw [hS]; ext ⟨x₁, x₂⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        have hcov := fin3_triple_eq hpq1 (fun h => hpr.1 h rfl) (fun h => hqr_a.1 h rfl) x₁
        have hx : x₁ = 0 ∨ x₁ = 1 ∨ x₁ = 2 := by fin_cases x₁ <;> simp
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> (rcases hx with rfl | rfl | rfl <;> simp [h])
        · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> (rcases hcov with rfl | rfl | rfl <;> simp [h])
  · rintro (⟨r, rfl⟩ | ⟨c, rfl⟩)
    · fin_cases r <;> decide
    · fin_cases c <;> decide

private lemma rook3_card_tri :
    ((Finset.univ : Finset (Finset (Fin 3 × Fin 3))).filter fun S =>
      S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → rook3.Adj u v).card = 6 := by
  let g : Fin 6 → Finset (Fin 3 × Fin 3) := fun k => match k.val with
    | 0 => {(0, 0), (0, 1), (0, 2)} | 1 => {(1, 0), (1, 1), (1, 2)} | 2 => {(2, 0), (2, 1), (2, 2)}
    | 3 => {(0, 0), (1, 0), (2, 0)} | 4 => {(0, 1), (1, 1), (2, 1)} | _ => {(0, 2), (1, 2), (2, 2)}
  have heq : (Finset.univ.filter fun S : Finset (Fin 3 × Fin 3) =>
      S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → rook3.Adj u v) = Finset.univ.image g := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, rook3_tri_iff]
    constructor
    · rintro (⟨r, rfl⟩ | ⟨c, rfl⟩)
      · fin_cases r; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
      · fin_cases c; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩
    · rintro ⟨k, rfl⟩; fin_cases k
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inl ⟨2, rfl⟩
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
      · exact Or.inr ⟨2, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (by decide), Finset.card_univ, Fintype.card_fin]

private lemma rook3_compl_tri_is_prism (k : Fin 6) :
    let g : Fin 6 → Finset (Fin 3 × Fin 3) := fun k => match k.val with
      | 0 => {(0, 0), (0, 1), (0, 2)} | 1 => {(1, 0), (1, 1), (1, 2)} | 2 => {(2, 0), (2, 1), (2, 2)}
      | 3 => {(0, 0), (1, 0), (2, 0)} | 4 => {(0, 1), (1, 1), (2, 1)} | _ => {(0, 2), (1, 2), (2, 2)}
    Nonempty (prismGraph ≃g rook3.induce ((Finset.univ \ g k : Finset _) : Set _)) := by
  intro g
  let emb : Fin 6 → Fin 6 → Fin 3 × Fin 3 := fun k => match k.val with
    | 0 => ![(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
    | 1 => ![(0, 0), (0, 1), (0, 2), (2, 0), (2, 1), (2, 2)]
    | 2 => ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]
    | 3 => ![(0, 1), (1, 1), (2, 1), (0, 2), (1, 2), (2, 2)]
    | 4 => ![(0, 0), (1, 0), (2, 0), (0, 2), (1, 2), (2, 2)]
    | _ => ![(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)]
  have himg : Finset.univ.image (emb k) = Finset.univ \ g k := by
    ext ⟨a, b⟩; fin_cases k <;> fin_cases a <;> fin_cases b <;> decide
  have hinj : Function.Injective (emb k) := by
    intro i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
  have hadj : ∀ i j : Fin 6, prismGraph.Adj i j ↔ rook3.Adj (emb k i) (emb k j) := by
    intro i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
  exact ⟨(mkIsoOfFn prismGraph (emb k) hinj hadj).trans
    (RelIso.cast (by rw [himg]) (by rw [himg]))⟩

private lemma rook3_prism_iff (S : Finset (Fin 3 × Fin 3)) :
    Nonempty (prismGraph ≃g rook3.induce (S : Set _)) ↔
      (Finset.univ \ S).card = 3 ∧ ∀ u ∈ Finset.univ \ S, ∀ v ∈ Finset.univ \ S, u ≠ v → rook3.Adj u v := by
  let g : Fin 6 → Finset (Fin 3 × Fin 3) := fun k => match k.val with
    | 0 => {(0, 0), (0, 1), (0, 2)} | 1 => {(1, 0), (1, 1), (1, 2)} | 2 => {(2, 0), (2, 1), (2, 2)}
    | 3 => {(0, 0), (1, 0), (2, 0)} | 4 => {(0, 1), (1, 1), (2, 1)} | _ => {(0, 2), (1, 2), (2, 2)}
  constructor
  · rintro ⟨e⟩
    have hS6 : S.card = 6 := by
      have := Fintype.card_congr e.toEquiv; simpa using this.symm
    have hS_im : S = Finset.univ.image (fun i => (e i).1) := by
      ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hp => ⟨e.symm ⟨p, hp⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e i).2⟩
    have hreg3 : ∀ p ∈ S, (rook3.neighborFinset p ∩ S).card = 3 := by
      intro p hp
      obtain ⟨i, rfl⟩ := (by rw [hS_im] at hp; simpa using hp : ∃ i, (e i).1 = p)
      have hd := card_neighbor_inter_iso e Finset.univ i
      rw [← hS_im] at hd; rw [hd]
      exact (by decide : ∀ j : Fin 6, (prismGraph.neighborFinset j ∩ Finset.univ).card = 3) i
    set T := Finset.univ \ S
    have hT3 : T.card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, hS6]
    have hST : ∑ p ∈ S, (rook3.neighborFinset p ∩ T).card = 6 := by
      have hpt : ∀ p ∈ S, (rook3.neighborFinset p ∩ T).card = 1 := fun p hp => by
        have h4 : (rook3.neighborFinset p).card = 4 := (by decide : ∀ q, (rook3.neighborFinset q).card = 4) p
        have hu : (rook3.neighborFinset p ∩ S).card + (rook3.neighborFinset p ∩ T).card = 4 := by
          rw [← Finset.card_union_of_disjoint
            (Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right),
            ← Finset.inter_union_distrib_left,
            Finset.union_sdiff_of_subset (Finset.subset_univ S), Finset.inter_univ, h4]
        have := hreg3 p hp; omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hS6]
    have hTS : ∑ q ∈ T, (rook3.neighborFinset q ∩ S).card = 6 := by
      rw [← hST]
      have hL : ∀ X Y : Finset (Fin 3 × Fin 3),
          ∑ x ∈ X, (rook3.neighborFinset x ∩ Y).card =
            ∑ x ∈ X, ∑ y ∈ Y, if rook3.Adj x y then 1 else 0 := fun X Y =>
        Finset.sum_congr rfl fun x _ => by
          simp only [Finset.sum_boole, Nat.cast_id]
          congr 1; ext y; simp [SimpleGraph.mem_neighborFinset, and_comm]
      rw [hL, hL, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [rook3.adj_comm]
    have hTT : ∑ q ∈ T, (rook3.neighborFinset q ∩ T).card = 6 := by
      have htot : (∑ q ∈ T, (rook3.neighborFinset q ∩ S).card) +
          (∑ q ∈ T, (rook3.neighborFinset q ∩ T).card) = 12 := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ q ∈ T, (rook3.neighborFinset q ∩ S).card +
            (rook3.neighborFinset q ∩ T).card = 4 := fun q _ => by
          have h4 : (rook3.neighborFinset q).card = 4 := (by decide : ∀ r, (rook3.neighborFinset r).card = 4) q
          rw [← Finset.card_union_of_disjoint
            (Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right),
            ← Finset.inter_union_distrib_left,
            Finset.union_sdiff_of_subset (Finset.subset_univ S), Finset.inter_univ, h4]
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hT3]
      omega
    have hle2 : ∀ q ∈ T, (rook3.neighborFinset q ∩ T).card ≤ 2 := fun q hq => by
      have hsub : rook3.neighborFinset q ∩ T ⊆ T.erase q := fun r hr =>
        Finset.mem_erase.mpr ⟨(rook3.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp
          (Finset.mem_inter.mp hr).1)).symm, (Finset.mem_inter.mp hr).2⟩
      calc (rook3.neighborFinset q ∩ T).card ≤ (T.erase q).card := Finset.card_le_card hsub
        _ = 2 := by rw [Finset.card_erase_of_mem hq, hT3]
    refine ⟨hT3, fun u hu v hv huv => ?_⟩
    have heq2 : (rook3.neighborFinset u ∩ T).card = 2 := by
      by_contra hlt
      have h1 : (rook3.neighborFinset u ∩ T).card ≤ 1 := by have := hle2 u hu; omega
      have hsum_le : ∑ q ∈ T, (rook3.neighborFinset q ∩ T).card ≤ 5 := by
        rw [← Finset.add_sum_erase _ _ hu]
        have her : ∑ q ∈ T.erase u, (rook3.neighborFinset q ∩ T).card ≤ (T.erase u).card * 2 := by
          calc ∑ q ∈ T.erase u, (rook3.neighborFinset q ∩ T).card
              ≤ ∑ _q ∈ T.erase u, 2 := Finset.sum_le_sum fun q hq => hle2 q (Finset.mem_of_mem_erase hq)
            _ = (T.erase u).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        rw [Finset.card_erase_of_mem hu, hT3] at her; omega
      omega
    have hsub : rook3.neighborFinset u ∩ T ⊆ T.erase u := fun r hr =>
      Finset.mem_erase.mpr ⟨(rook3.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp
        (Finset.mem_inter.mp hr).1)).symm, (Finset.mem_inter.mp hr).2⟩
    have heq_set : rook3.neighborFinset u ∩ T = T.erase u :=
      Finset.eq_of_subset_of_card_le hsub (by rw [heq2, Finset.card_erase_of_mem hu, hT3])
    have hvm : v ∈ rook3.neighborFinset u ∩ T := by rw [heq_set]; exact Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hvm).1
  · intro htri
    have hhex : ∃ k : Fin 6, Finset.univ \ S = g k := by
      rcases (rook3_tri_iff (Finset.univ \ S)).mp htri with ⟨r, hr⟩ | ⟨c, hc⟩
      · fin_cases r; exact ⟨0, hr⟩; exact ⟨1, hr⟩; exact ⟨2, hr⟩
      · fin_cases c; exact ⟨3, hc⟩; exact ⟨4, hc⟩; exact ⟨5, hc⟩
    obtain ⟨k, hk⟩ := hhex
    have hS : S = Finset.univ \ g k := by
      ext p; have hp : p ∈ Finset.univ \ S ↔ p ∈ g k := by rw [hk]
      simp at hp ⊢; tauto
    rw [hS]; exact rook3_compl_tri_is_prism k

private lemma card_tri_in_l23 {M : Finset V} (hM : IsInducedL23 G M) :
    ((trianglesFinset G).filter fun T => T ⊆ M).card = 6 := by
  classical
  obtain ⟨e⟩ := inducedL23_iso_rook3 hM
  rw [trianglesFinset, card_sub_image_iso e (IsTriangleSet G)
    (fun S => S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → rook3.Adj u v), rook3_card_tri]
  intro S; constructor
  · rintro ⟨h3, hcl⟩
    exact ⟨(card_image_sub e S).symm.trans h3, fun i hi j hj hij =>
      e.map_rel_iff.mp (hcl _ (Finset.mem_image_of_mem _ hi) _ (Finset.mem_image_of_mem _ hj)
        (fun h => hij (e.injective (Subtype.ext h))))⟩
  · rintro ⟨h3, hcl⟩
    refine ⟨by rw [card_image_sub, h3], fun x hx y hy hxy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact e.map_rel_iff.mpr (hcl i hi j hj fun h => hxy (h ▸ rfl))

private lemma card_prism_in_l23 {M : Finset V} (hM : IsInducedL23 G M) :
    ((prismFinset G).filter fun K => K ⊆ M).card = 6 := by
  classical
  obtain ⟨e⟩ := inducedL23_iso_rook3 hM
  have hbij : (Finset.univ.filter fun S : Finset (Fin 3 × Fin 3) =>
      Nonempty (prismGraph ≃g rook3.induce (S : Set _))).card = 6 := by
    refine Eq.trans ?_ rook3_card_tri
    refine Finset.card_bij (fun S _ => Finset.univ \ S)
      (fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (rook3_prism_iff S).mp (Finset.mem_filter.mp hS).2⟩)
      (fun S₁ _ S₂ _ hEq => by ext p; have := Finset.ext_iff.mp hEq p; simp at this; exact not_iff_not.mp this)
      (fun T hT => ⟨Finset.univ \ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (rook3_prism_iff _).mpr (by simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)]
          using (Finset.mem_filter.mp hT).2)⟩,
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)⟩)
  rw [prismFinset, card_sub_image_iso e (IsPrismSet G)
    (fun S => Nonempty (prismGraph ≃g rook3.induce (S : Set _))), hbij]
  intro S
  let φ := induceImageIso e S
  exact ⟨fun ⟨ψ⟩ => ⟨ψ.trans φ.symm⟩, fun ⟨ψ⟩ => ⟨ψ.trans φ⟩⟩

private lemma card_isoC4_eq (hG : IsConway99 G) :
    (isoC4Finset hG).card = (isoG8915Finset G).card ∧
    (c4Class G 2).card = (g8915Finset G).card := by
  classical
  obtain ⟨hfwd, hsurj⟩ := c4Class2_g8915_bij hG
  have hinj : ∀ Q₁ ∈ c4Class G 2, ∀ Q₂ ∈ c4Class G 2, g8915OfC4 hG Q₁ = g8915OfC4 hG Q₂ → Q₁ = Q₂ := by
    intro Q₁ h1 Q₂ h2 hEq
    rw [← (hfwd Q₁ h1).2, ← (hfwd Q₂ h2).2, hEq]
  refine ⟨Finset.card_bij (fun Q _ => g8915OfC4 hG Q)
    (fun _ hQ => (Finset.mem_filter.mp hQ).2)
    (fun Q₁ h1 Q₂ h2 => hinj Q₁ (Finset.mem_filter.mp h1).1 Q₂ (Finset.mem_filter.mp h2).1)
    (fun H hH => by
      obtain ⟨Q, hQ, hQH⟩ := hsurj H (Finset.mem_filter.mp hH).1
      exact ⟨Q, Finset.mem_filter.mpr ⟨hQ, hQH.symm ▸ hH⟩, hQH⟩),
    Finset.card_bij (fun Q _ => g8915OfC4 hG Q) (fun Q hQ => (hfwd Q hQ).1) hinj
      (fun H hH => by obtain ⟨Q, hQ, hQH⟩ := hsurj H hH; exact ⟨Q, hQ, hQH⟩)⟩

open Classical in
private lemma card_inL23_eq_nine_mul (hG : IsConway99 G) :
    ((g8915Finset G).filter fun H => ∃ M : Finset V, IsInducedL23 G M ∧ H ⊆ M).card =
      9 * (l23Finset G).card := by
  classical
  let inL23 := (g8915Finset G).filter fun H => ∃ M : Finset V, IsInducedL23 G M ∧ H ⊆ M
  have hdc := double_count inL23 (l23Finset G) fun H M => H ⊆ M
  have hL : ∀ H ∈ inL23, ((l23Finset G).filter fun M => H ⊆ M).card = 1 := by
    intro H hH
    obtain ⟨hHg, ⟨M, hML, hHM⟩⟩ := Finset.mem_filter.mp (show H ∈ inL23 from hH)
    obtain ⟨e⟩ := (Finset.mem_filter.mp hHg).2
    have hH8 : H.card = 8 := by have := Fintype.card_congr e.toEquiv; simpa using this.symm
    have heq : ((l23Finset G).filter fun M' => H ⊆ M') = {M} := by
      ext M'; simp only [Finset.mem_filter, l23Finset, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨hM'L, hHM'⟩ => ?_, fun h => h ▸ ⟨hML, hHM⟩⟩
      by_contra hne
      have hge8 : 8 ≤ (M' ∩ M).card := hH8 ▸ Finset.card_le_card (Finset.subset_inter hHM' hHM)
      rcases inducedL23_inter_law hG.srg hM'L hML hne with h | h | ⟨h, _⟩ <;> omega
    rw [heq, Finset.card_singleton]
  have hR : ∀ M ∈ l23Finset G, (inL23.filter fun H => H ⊆ M).card = 9 := by
    intro M hM
    have hML : IsInducedL23 G M := (Finset.mem_filter.mp hM).2
    obtain ⟨e⟩ := inducedL23_iso_rook3 hML
    have hbij : (inL23.filter fun H => H ⊆ M) = M.image (fun w => M.erase w) := by
      ext H; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hHin, hHM⟩
        obtain ⟨hHg, _⟩ := Finset.mem_filter.mp (show H ∈ inL23 from hHin)
        obtain ⟨eH⟩ := (Finset.mem_filter.mp hHg).2
        have hH8 : H.card = 8 := by have := Fintype.card_congr eH.toEquiv; simpa using this.symm
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hHM, hML.card_eq, hH8] : (M \ H).card = 1)
        have hwm : w ∈ M \ H := by rw [hw]; simp
        refine ⟨w, (Finset.mem_sdiff.mp hwm).1, ?_⟩
        ext x
        have hx' : x ∈ M \ H ↔ x = w := by rw [hw, Finset.mem_singleton]
        simp only [Finset.mem_sdiff, Finset.mem_erase] at hx' ⊢
        exact ⟨fun ⟨hxw, hxM⟩ => by by_contra hxH; exact hxw (hx'.mp ⟨hxM, hxH⟩),
          fun hxH => ⟨fun h => (Finset.mem_sdiff.mp hwm).2 (h ▸ hxH), hHM hxH⟩⟩
      · rintro ⟨w, hwM, rfl⟩
        let p₀ := e.symm ⟨w, hwM⟩
        have hp₀_val : (e p₀).1 = w := congrArg (fun z => z.1) (e.apply_symm_apply ⟨w, hwM⟩)
        obtain ⟨e8⟩ := rook3_erase_iso_g8915 p₀
        have him : ((Finset.univ : Finset (Fin 3 × Fin 3)).erase p₀).image (fun j => (e j).1) = M.erase w := by
          ext x
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨j, hjp, rfl⟩
            exact ⟨fun h => hjp (e.injective (Subtype.ext (h.trans hp₀_val.symm))), (e j).2⟩
          · rintro ⟨hxw, hxM⟩
            refine ⟨e.symm ⟨x, hxM⟩, fun h => hxw ?_, congrArg (fun z => z.1) (e.apply_symm_apply ⟨x, hxM⟩)⟩
            have := congrArg (fun q => (e q).1) h
            rw [hp₀_val] at this; simpa using this
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨(e8.trans (induceImageIso e _)).trans (castInduceIso him)⟩⟩,
          M, hML, Finset.erase_subset w M⟩, Finset.erase_subset w M⟩
    rw [hbij, Finset.card_image_of_injOn, hML.card_eq]
    intro w₁ _ w₂ hw₂ hEq
    by_contra hne
    have hm : w₂ ∈ M.erase w₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hw₂⟩
    rw [show M.erase w₁ = M.erase w₂ from hEq] at hm
    exact (Finset.mem_erase.mp hm).1 rfl
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_comm] at hdc
  exact hdc

open Classical in
private lemma card_l23Prisms_eq_six_mul (hG : IsConway99 G) :
    ((prismFinset G).filter fun K => ∃ M : Finset V, IsInducedL23 G M ∧ K ⊆ M).card =
      6 * (l23Finset G).card := by
  classical
  let l23Prisms := (prismFinset G).filter fun K => ∃ M : Finset V, IsInducedL23 G M ∧ K ⊆ M
  have hdc := double_count l23Prisms (l23Finset G) fun K M => K ⊆ M
  have hL : ∀ K ∈ l23Prisms, ((l23Finset G).filter fun M => K ⊆ M).card = 1 := by
    intro K hK
    obtain ⟨hKp, ⟨M, hML, hKM⟩⟩ := Finset.mem_filter.mp (show K ∈ l23Prisms from hK)
    obtain ⟨e⟩ := (Finset.mem_filter.mp hKp).2
    have hK6 : K.card = 6 := by have := Fintype.card_congr e.toEquiv; simpa using this.symm
    have heq : ((l23Finset G).filter fun M' => K ⊆ M') = {M} := by
      ext M'; simp only [Finset.mem_filter, l23Finset, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨hM'L, hKM'⟩ => ?_, fun h => h ▸ ⟨hML, hKM⟩⟩
      by_contra hne
      have hge6 : 6 ≤ (M' ∩ M).card := hK6 ▸ Finset.card_le_card (Finset.subset_inter hKM' hKM)
      rcases inducedL23_inter_law hG.srg hM'L hML hne with h | h | ⟨h, _⟩ <;> omega
    rw [heq, Finset.card_singleton]
  have hR : ∀ M ∈ l23Finset G, (l23Prisms.filter fun K => K ⊆ M).card = 6 := by
    intro M hM
    have hML := (Finset.mem_filter.mp hM).2
    have heq : (l23Prisms.filter fun K => K ⊆ M) = (prismFinset G).filter fun K => K ⊆ M := by
      ext K; simp only [Finset.mem_filter, l23Prisms]
      exact ⟨fun ⟨⟨hKp, _⟩, hKM⟩ => ⟨hKp, hKM⟩, fun ⟨hKp, hKM⟩ => ⟨⟨hKp, M, hML, hKM⟩, hKM⟩⟩
    rw [heq]; exact card_prism_in_l23 hML
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_comm] at hdc
  exact hdc

private lemma isoC4_prisms_check (hG : IsConway99 G) (D : C4Frame G) {Q₂ K : Finset V}
    (hKp : K ∈ prismFinset G) (hQ1K : D.verts ⊆ K) (hQ2_2 : Q₂ ∈ c4Class G 2) (hQ2K : Q₂ ⊆ K)
    (hne : D.verts ≠ Q₂) (hQ1_no : ∀ M : Finset V, IsInducedL23 G M → ¬ g8915OfC4 hG D.verts ⊆ M)
    (hKe : K = {D.x₀, D.x₁, D.y₀ hG, D.x₃, D.x₂, D.rot.rot.y₀ hG})
    (hy02 : G.Adj (D.y₀ hG) (D.rot.rot.y₀ hG))
    (hy13 : G.Adj (D.rot.y₀ hG) (D.rot.rot.rot.y₀ hG)) : False := by
  classical
  have p0' := D.y₀_props hG; have p2' := D.rot.rot.y₀_props hG
  dsimp only [C4Frame.rot] at p2'
  let y0 := D.y₀ hG
  let y2 := D.rot.rot.y₀ hG
  let Qa : C4Frame G :=
    { x₀ := D.x₀, x₁ := y0, x₂ := y2, x₃ := D.x₃,
      h02 := p2'.2.2.2.2.1.symm, h13 := p0'.2.2.2.2.2.1,
      hn02 := fun h => p2'.2.2.2.2.2.2.1 h.symm, hn13 := p0'.2.2.2.2.2.2.2,
      h01 := p0'.1, h12 := hy02, h23 := p2'.2.1.symm, h30 := D.h30 }
  let Qb : C4Frame G :=
    { x₀ := D.x₁, x₁ := y0, x₂ := y2, x₃ := D.x₂,
      h02 := p2'.2.2.2.2.2.1.symm, h13 := p0'.2.2.2.2.1,
      hn02 := fun h => p2'.2.2.2.2.2.2.2 h.symm, hn13 := p0'.2.2.2.2.2.2.1,
      h01 := p0'.2.1, h12 := hy02, h23 := p2'.1.symm, h30 := D.h12.symm }
  have hmem_c4 : ∀ E : C4Frame G, E.verts ∈ c4Finset G := fun E =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isC4Set_iff_cycle _).mpr
      ⟨E.x₀, E.x₁, E.x₂, E.x₃, E.h02, E.h13, E.hn02, E.hn13, E.h01, E.h12, E.h23, E.h30, rfl⟩⟩
  have h3c4 : (c4Finset G).filter (fun Q => Q ⊆ K) = {D.verts, Qa.verts, Qb.verts} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro Q hQ; simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hmem_c4 D, hQ1K⟩
      · exact Finset.mem_filter.mpr ⟨hmem_c4 Qa, fun w hw => by rw [hKe]; simp only [Qa, C4Frame.verts, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto⟩
      · exact Finset.mem_filter.mpr ⟨hmem_c4 Qb, fun w hw => by rw [hKe]; simp only [Qb, C4Frame.verts, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto⟩
    · rw [card_c4_in_prism hKp, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · refine Finset.notMem_singleton.mpr fun h => ?_
        have hm : D.x₀ ∈ Qb.verts := by rw [← h]; simp [Qa, C4Frame.verts]
        simp only [Qb, C4Frame.verts, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with e | e | e | e
        · exact G.ne_of_adj D.h01 e
        · exact p0'.2.2.1 e.symm
        · exact p2'.2.2.2.2.1 e.symm
        · exact D.h02 e
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor <;> intro h
        · have hm : D.x₁ ∈ Qa.verts := by rw [← h]; simp [C4Frame.verts]
          simp only [Qa, C4Frame.verts, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with e | e | e | e
          · exact G.ne_of_adj D.h01 e.symm
          · exact p0'.2.2.2.1 e.symm
          · exact p2'.2.2.2.2.2.1 e.symm
          · exact D.h13 e
        · have hm : D.x₀ ∈ Qb.verts := by rw [← h]; simp [C4Frame.verts]
          simp only [Qb, C4Frame.verts, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with e | e | e | e
          · exact G.ne_of_adj D.h01 e
          · exact p0'.2.2.1 e.symm
          · exact p2'.2.2.2.2.1 e.symm
          · exact D.h02 e
  have hQ2m : Q₂ ∈ ({D.verts, Qa.verts, Qb.verts} : Finset (Finset V)) :=
    h3c4 ▸ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hQ2_2).1, hQ2K⟩
  have hpm2 := (Finset.mem_filter.mp hQ2_2).2
  let z := triMate hG.srg y0 y2
  let eD := D.mkG8915Iso hG hy02 hy13
  have hv := D.mkG8915Iso_vals hG hy02 hy13
  have hv0 : (eD 0).1 = D.rot.rot.rot.y₀ hG := hv.1
  have hv1 : (eD 1).1 = D.rot.y₀ hG := hv.2.1
  have hv2 : (eD 2).1 = y0 := hv.2.2.1
  have hv5 : (eD 5).1 = y2 := hv.2.2.2.2.2.1
  have hz_not : z ∉ g8915OfC4 hG D.verts := by
    intro hm
    let k := eD.symm ⟨z, hm⟩
    have hzk : (eD k).1 = z := congrArg (fun p => p.1) (eD.apply_symm_apply ⟨z, hm⟩)
    have h2k : g8915.Adj 2 k := eD.map_rel_iff.mp (show G.Adj (eD 2).1 (eD k).1 by rw [hv2, hzk]; exact triMate_adj_left hG.srg hy02)
    have h5k : g8915.Adj 5 k := eD.map_rel_iff.mp (show G.Adj (eD 5).1 (eD k).1 by rw [hv5, hzk]; exact triMate_adj_right hG.srg hy02)
    have hdec : ∀ q : Fin 8, ¬ (g8915.Adj 2 q ∧ g8915.Adj 5 q) := by decide
    exact hdec k ⟨h2k, h5k⟩
  have hz_adj2 : G.Adj z (eD 2).1 := by rw [hv2]; exact (triMate_adj_left hG.srg hy02).symm
  have hz_adj5 : G.Adj z (eD 5).1 := by rw [hv5]; exact (triMate_adj_right hG.srg hy02).symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hQ2m
  rcases hQ2m with rfl | rfl | rfl
  · exact hne rfl
  · rw [Qa.prismCount_eq hG] at hpm2
    have hza : G.Adj (Qa.rot.y₀ hG) (Qa.rot.rot.rot.y₀ hG) := by
      by_contra hc; rw [ite_eq_right hc] at hpm2
      by_cases h1 : G.Adj (Qa.y₀ hG) (Qa.rot.rot.y₀ hG) <;> simp [h1] at hpm2
    have hz_adj0 : G.Adj z (eD 0).1 := by rw [hv0]; exact hza
    have hsub : ({0, 2, 5} : Finset (Fin 8)) ⊆ attachSet eD z := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hi with rfl | rfl | rfl <;> assumption
    exact hQ1_no (insert z (g8915OfC4 hG D.verts))
      (g8915_three_nb_extends_l23 hG eD hz_not (le_trans (by decide) (Finset.card_le_card hsub))).2
      (Finset.subset_insert _ _)
  · rw [Qb.prismCount_eq hG] at hpm2
    have hzb : G.Adj (Qb.rot.y₀ hG) (Qb.rot.rot.rot.y₀ hG) := by
      by_contra hc; rw [ite_eq_right hc] at hpm2
      by_cases h1 : G.Adj (Qb.y₀ hG) (Qb.rot.rot.y₀ hG) <;> simp [h1] at hpm2
    have hz_adj1 : G.Adj z (eD 1).1 := by
      have htc : Qb.rot.rot.rot.y₀ hG = D.rot.y₀ hG := triMate_comm hG D.h12.symm
      rw [hv1, ← htc]; exact hzb
    have hsub : ({1, 2, 5} : Finset (Fin 8)) ⊆ attachSet eD z := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hi with rfl | rfl | rfl <;> assumption
    exact hQ1_no (insert z (g8915OfC4 hG D.verts))
      (g8915_three_nb_extends_l23 hG eD hz_not (le_trans (by decide) (Finset.card_le_card hsub))).2
      (Finset.subset_insert _ _)

/-- **Exact `K₃` / `C₄` Counts, Prism-Multiplicity Partition, and `c₂ = 9 L + G₀`:**
In ANY Conway-99 graph `G = srg(99, 14, 1, 2)`:
1. `(trianglesFinset G).card = 231` and `(c4Finset G).card = 2079`;
2. `(c4Class G 0).card + (c4Class G 1).card + (c4Class G 2).card = 2079`;
3. `(c4Class G 1).card + 2 * (c4Class G 2).card = 3 * (prismFinset G).card`;
4. `(c4Class G 2).card = (g8915Finset G).card = 9 * (l23Finset G).card + (isoG8915Finset G).card`;
5. `6 * (l23Finset G).card + 2 * (isoG8915Finset G).card ≤ (prismFinset G).card`. -/
theorem conway99_c4_partition_and_prism_counts (hG : IsConway99 G) :
    (trianglesFinset G).card = 231 ∧
    (c4Finset G).card = 2079 ∧
    (c4Class G 0).card + (c4Class G 1).card + (c4Class G 2).card = 2079 ∧
    (c4Class G 1).card + 2 * (c4Class G 2).card = 3 * (prismFinset G).card ∧
    (c4Class G 2).card = (g8915Finset G).card ∧
    (c4Class G 2).card = 9 * (l23Finset G).card + (isoG8915Finset G).card ∧
    6 * (l23Finset G).card + 2 * (isoG8915Finset G).card ≤ (prismFinset G).card := by
  classical
  have htri := card_trianglesFinset hG
  have hc4 := card_c4Finset hG
  have hsum_c : (c4Class G 0).card + (c4Class G 1).card + (c4Class G 2).card = 2079 := by
    have hpt : ∀ Q ∈ c4Finset G, (1 : ℕ) =
        (if c4PrismCount G Q = 0 then 1 else 0) +
        (if c4PrismCount G Q = 1 then 1 else 0) +
        (if c4PrismCount G Q = 2 then 1 else 0) := fun Q hQ => by
      have := c4_prismCount_le_two hG hQ; interval_cases c4PrismCount G Q <;> simp
    have h := Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, smul_eq_mul,
      mul_one, hc4] at h
    exact h.symm
  have h3P : (c4Class G 1).card + 2 * (c4Class G 2).card = 3 * (prismFinset G).card := by
    have hdc := double_count (c4Finset G) (prismFinset G) fun Q K => Q ⊆ K
    have hR : ∑ K ∈ prismFinset G, ((c4Finset G).filter fun Q => Q ⊆ K).card =
        3 * (prismFinset G).card := by
      rw [Finset.sum_congr rfl fun K hK => card_c4_in_prism hK, Finset.sum_const, smul_eq_mul,
        mul_comm]
    have hL : ∑ Q ∈ c4Finset G, c4PrismCount G Q = (c4Class G 1).card + 2 * (c4Class G 2).card := by
      have hpt : ∀ Q ∈ c4Finset G, c4PrismCount G Q =
          (if c4PrismCount G Q = 1 then 1 else 0) +
          (if c4PrismCount G Q = 2 then 2 else 0) := fun Q hQ => by
        have := c4_prismCount_le_two hG hQ; interval_cases c4PrismCount G Q <;> simp
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        mul_one]
      change (c4Class G 1).card + (c4Class G 2).card * 2 = _
      omega
    dsimp only [c4PrismCount] at hL; omega
  obtain ⟨hiso_eq, hc2_eq⟩ := card_isoC4_eq hG
  -- Split `g8915Finset G = inL23 ⊔ isoG8915Finset G` and double-count `inL23` vs `l23Finset G`
  let inL23 := (g8915Finset G).filter fun H => ∃ M : Finset V, IsInducedL23 G M ∧ H ⊆ M
  have hg_split : inL23.card + (isoG8915Finset G).card = (g8915Finset G).card := by
    have h := Finset.card_filter_add_card_filter_not (s := g8915Finset G)
      (p := fun H => ∃ M : Finset V, IsInducedL23 G M ∧ H ⊆ M)
    have heq : (g8915Finset G).filter (fun H => ¬ ∃ M : Finset V, IsInducedL23 G M ∧ H ⊆ M) =
        isoG8915Finset G := by ext H; simp [isoG8915Finset]
    rw [heq] at h; exact h
  have hinL23_9L : inL23.card = 9 * (l23Finset G).card := card_inL23_eq_nine_mul hG
  let l23Prisms := (prismFinset G).filter fun K => ∃ M : Finset V, IsInducedL23 G M ∧ K ⊆ M
  have hl23P_card : l23Prisms.card = 6 * (l23Finset G).card := card_l23Prisms_eq_six_mul hG
  have hiso_no_l23 : ∀ Q ∈ isoC4Finset hG, ∀ K ∈ prismFinset G, Q ⊆ K → K ∉ l23Prisms := by
    intro Q hQ K _ hQK hKl
    obtain ⟨_, M, hML, hKM⟩ := Finset.mem_filter.mp hKl
    have hno := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).2).2 M hML
    apply hno
    intro z hz
    rcases Finset.mem_union.mp hz with hzQ | hzT
    · exact hKM (hQK hzQ)
    · obtain ⟨u, huQ, hzT'⟩ := Finset.mem_biUnion.mp hzT
      obtain ⟨v, hvQ, hzv⟩ := Finset.mem_biUnion.mp hzT'
      by_cases huv : G.Adj u v
      · rw [ite_eq_left huv, Finset.mem_singleton] at hzv; subst hzv
        exact commonNeighbors_subset_of_inducedL23 hG.srg hML (hKM (hQK huQ)) (hKM (hQK hvQ))
          (G.ne_of_adj huv) (Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (triMate_adj_left hG.srg huv),
             (SimpleGraph.mem_neighborFinset G _ _).mpr (triMate_adj_right hG.srg huv)⟩)
      · rw [ite_eq_right huv] at hzv; exact (Finset.notMem_empty z hzv).elim
  have hiso_pw : ((isoC4Finset hG : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
      (fun Q => (prismFinset G).filter fun K => Q ⊆ K) := by
    intro Q₁ h1 Q₂ h2 hne
    refine Finset.disjoint_left.mpr fun K hK1 hK2 => ?_
    obtain ⟨hKp, hQ1K⟩ := Finset.mem_filter.mp hK1
    obtain ⟨_, hQ2K⟩ := Finset.mem_filter.mp hK2
    obtain ⟨hQ1_2, hQ1_iso⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
    obtain ⟨hQ2_2, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
    obtain ⟨C, rfl⟩ := exists_c4Frame_of_mem (Finset.mem_filter.mp hQ1_2).1
    have hpm1 := (Finset.mem_filter.mp hQ1_2).2
    rw [C.prismCount_eq hG] at hpm1
    have h02 : G.Adj (C.y₀ hG) (C.rot.rot.y₀ hG) := by
      by_contra h; rw [ite_eq_right h] at hpm1
      by_cases h1 : G.Adj (C.rot.y₀ hG) (C.rot.rot.rot.y₀ hG) <;> simp [h1] at hpm1
    have h13 : G.Adj (C.rot.y₀ hG) (C.rot.rot.rot.y₀ hG) := by
      by_contra h; rw [ite_eq_right h] at hpm1
      by_cases h1 : G.Adj (C.y₀ hG) (C.rot.rot.y₀ hG) <;> simp [h1] at hpm1
    rcases (C.prisms_filter_eq hG).2.2.2 K hKp hQ1K with hK0 | hK1'
    · exact isoC4_prisms_check hG C hKp hQ1K hQ2_2 hQ2K hne (Finset.mem_filter.mp hQ1_iso).2 hK0 h02 h13
    · have hrv : C.rot.verts = C.verts := by ext z; simp [C4Frame.verts, C4Frame.rot]; tauto
      exact isoC4_prisms_check hG C.rot hKp (hrv ▸ hQ1K) hQ2_2 hQ2K (hrv ▸ hne) (hrv ▸ (Finset.mem_filter.mp hQ1_iso).2) hK1' h13 h02.symm
  let isoPrisms := (isoC4Finset hG).biUnion fun Q => (prismFinset G).filter fun K => Q ⊆ K
  have hisoP_card : isoPrisms.card = 2 * (isoG8915Finset G).card := by
    have hpt : ∀ Q ∈ isoC4Finset hG, ((prismFinset G).filter fun K => Q ⊆ K).card = 2 :=
      fun Q hQ => (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2
    rw [Finset.card_biUnion hiso_pw, Finset.sum_congr rfl hpt,
      Finset.sum_const, smul_eq_mul, hiso_eq, mul_comm]
  have hdisjP : Disjoint l23Prisms isoPrisms := Finset.disjoint_left.mpr fun K h1 h2 => by
    obtain ⟨Q, hQ, hKQ⟩ := Finset.mem_biUnion.mp h2
    exact hiso_no_l23 Q hQ K (Finset.mem_filter.mp hKQ).1 (Finset.mem_filter.mp hKQ).2 h1
  have hsubP : l23Prisms ∪ isoPrisms ⊆ prismFinset G := Finset.union_subset
    (Finset.filter_subset _ (prismFinset G))
    (Finset.biUnion_subset.mpr fun Q _ => Finset.filter_subset (fun K => Q ⊆ K) (prismFinset G))
  have hleP := Finset.card_le_card hsubP
  rw [Finset.card_union_of_disjoint hdisjP, hl23P_card, hisoP_card] at hleP
  exact ⟨htri, hc4, hsum_c, h3P, hc2_eq, by omega, hleP⟩

end C4AndPrism

/-! ### Section 3: Triangle-Edge `4×` Double-Count & Triangle-Shell `S₁₂` Gauge -/

section TriShellGauge

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma card_tri_touching_c4 (hG : IsConway99 G) {Q : Finset V} (hQ : Q ∈ c4Finset G) :
    ((trianglesFinset G).filter fun T => (T ∩ Q).card = 2).card = 4 := by
  classical
  obtain ⟨C, rfl⟩ := exists_c4Frame_of_mem hQ
  let T₀ : Finset V := {C.x₀, C.x₁, C.y₀ hG}
  let T₁ : Finset V := {C.x₁, C.x₂, C.rot.y₀ hG}
  let T₂ : Finset V := {C.x₂, C.x₃, C.rot.rot.y₀ hG}
  let T₃ : Finset V := {C.x₃, C.x₀, C.rot.rot.rot.y₀ hG}
  have hmkT : ∀ D : C4Frame G, D.verts = C.verts →
      ({D.x₀, D.x₁, D.y₀ hG} : Finset V) ∈ trianglesFinset G ∧
      (({D.x₀, D.x₁, D.y₀ hG} : Finset V) ∩ C.verts).card = 2 := by
    intro D hv
    have p := D.y₀_props hG
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun u hu v hv' huv => ?_⟩, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [p.2.2.2.1.symm]
      · simp [G.ne_of_adj D.h01, p.2.2.1.symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv'
      rcases hu with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
      all_goals first
        | exact (huv rfl).elim | exact D.h01 | exact D.h01.symm
        | exact p.1 | exact p.1.symm | exact p.2.1 | exact p.2.1.symm
    · rw [← hv]
      have hi : ({D.x₀, D.x₁, D.y₀ hG} : Finset V) ∩ D.verts = {D.x₀, D.x₁} := by
        ext w; simp only [C4Frame.verts, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h1 | h2 | h3 | h4⟩ <;> first
            | simp
            | exact (p.2.2.1 h1).elim | exact (p.2.2.2.1 h2).elim
            | exact (p.2.2.2.2.1 h3).elim | exact (p.2.2.2.2.2.1 h4).elim
        · rintro (rfl | rfl) <;> simp
      rw [hi, Finset.card_pair (G.ne_of_adj D.h01)]
  have heq : (trianglesFinset G).filter (fun T => (T ∩ C.verts).card = 2) = {T₀, T₁, T₂, T₃} := by
    ext T; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hT, h2⟩
      obtain ⟨hc3, hcl⟩ := (Finset.mem_filter.mp hT).2
      obtain ⟨u, v, huv, hi⟩ := Finset.card_eq_two.mp h2
      have hum : u ∈ T ∩ C.verts := by rw [hi]; simp
      have hvm : v ∈ T ∩ C.verts := by rw [hi]; simp
      have hadj : G.Adj u v := hcl u (Finset.mem_inter.mp hum).1 v (Finset.mem_inter.mp hvm).1 huv
      have hrem : (T \ {u, v}).card = 1 := by
        rw [Finset.card_sdiff_of_subset (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact (Finset.mem_inter.mp hum).1; exact (Finset.mem_inter.mp hvm).1),
          hc3, Finset.card_pair huv]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrem
      have hwm : w ∈ T \ {u, v} := by rw [hw]; simp
      have hwu : w ≠ u := (not_or.mp (by simpa using (Finset.mem_sdiff.mp hwm).2)).1
      have hwv : w ≠ v := (not_or.mp (by simpa using (Finset.mem_sdiff.mp hwm).2)).2
      have hwt : w = triMate hG.srg u v := triMate_eq_of_adj hG.srg hadj
        (hcl u (Finset.mem_inter.mp hum).1 w (Finset.mem_sdiff.mp hwm).1 hwu.symm)
        (hcl v (Finset.mem_inter.mp hvm).1 w (Finset.mem_sdiff.mp hwm).1 hwv.symm)
      have hTe : T = {u, v, triMate hG.srg u v} := by
        have := Finset.union_sdiff_of_subset (show ({u, v} : Finset V) ⊆ T from fun x hx => by simp at hx; rcases hx with rfl | rfl; exact (Finset.mem_inter.mp hum).1; exact (Finset.mem_inter.mp hvm).1)
        rw [hw, hwt] at this; rw [← this]; ext x; simp
      have huC := (Finset.mem_inter.mp hum).2
      have hvC := (Finset.mem_inter.mp hvm).2
      simp only [C4Frame.verts, Finset.mem_insert, Finset.mem_singleton] at huC hvC
      have hsw : ∀ {p q : V}, G.Adj p q → ({q, p, triMate hG.srg q p} : Finset V) = {p, q, triMate hG.srg p q} :=
        fun hpq => by rw [triMate_comm hG hpq.symm]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rcases huC with hu | hu | hu | hu <;> rcases hvC with hv | hv | hv | hv
      · exact (huv (hu.trans hv.symm)).elim
      · exact Or.inl (by rw [hTe, hu, hv]; rfl)
      · exact (C.hn02 (hu ▸ hv ▸ hadj)).elim
      · exact Or.inr (Or.inr (Or.inr (by rw [hTe, hu, hv]; exact hsw C.h30)))
      · exact Or.inl (by rw [hTe, hu, hv]; exact hsw C.h01)
      · exact (huv (hu.trans hv.symm)).elim
      · exact Or.inr (Or.inl (by rw [hTe, hu, hv]; rfl))
      · exact (C.hn13 (hu ▸ hv ▸ hadj)).elim
      · exact (C.hn02 (hu ▸ hv ▸ hadj).symm).elim
      · exact Or.inr (Or.inl (by rw [hTe, hu, hv]; exact hsw C.h12))
      · exact (huv (hu.trans hv.symm)).elim
      · exact Or.inr (Or.inr (Or.inl (by rw [hTe, hu, hv]; rfl)))
      · exact Or.inr (Or.inr (Or.inr (by rw [hTe, hu, hv]; rfl)))
      · exact (C.hn13 (hu ▸ hv ▸ hadj).symm).elim
      · exact Or.inr (Or.inr (Or.inl (by rw [hTe, hu, hv]; exact hsw C.h23)))
      · exact (huv (hu.trans hv.symm)).elim
    · rintro (rfl | rfl | rfl | rfl)
      · exact hmkT C rfl
      · exact hmkT C.rot (by ext z; simp [C4Frame.verts, C4Frame.rot]; tauto)
      · exact hmkT C.rot.rot (by ext z; simp [C4Frame.verts, C4Frame.rot]; tauto)
      · exact hmkT C.rot.rot.rot (by ext z; simp [C4Frame.verts, C4Frame.rot]; tauto)
  have hne : ∀ (D₁ D₂ : C4Frame G), D₁.y₀ hG ≠ D₂.y₀ hG → D₁.y₀ hG ∉ D₂.verts →
      ({D₁.x₀, D₁.x₁, D₁.y₀ hG} : Finset V) ≠ {D₂.x₀, D₂.x₁, D₂.y₀ hG} := by
    intro D₁ D₂ hy hnv h
    have hm : D₁.y₀ hG ∈ ({D₂.x₀, D₂.x₁, D₂.y₀ hG} : Finset V) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with e | e | e
    · exact hnv (by simp [C4Frame.verts, e])
    · exact hnv (by simp [C4Frame.verts, e])
    · exact hy e
  have hnv : ∀ D : C4Frame G, D.y₀ hG ∉ D.verts := fun D hm => by
    have p := D.y₀_props hG; simp [C4Frame.verts] at hm
    rcases hm with e | e | e | e
    · exact p.2.2.1 e
    · exact p.2.2.2.1 e
    · exact p.2.2.2.2.1 e
    · exact p.2.2.2.2.2.1 e
  have hrv : ∀ D : C4Frame G, D.rot.verts = D.verts := fun D => by
    ext z; simp [C4Frame.verts, C4Frame.rot]; tauto
  rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · exact Finset.notMem_singleton.mpr (hne C.rot.rot C.rot.rot.rot (C.rot.rot.y₀_nadj_y₁ hG).2.1 (by rw [hrv]; exact hnv _))
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne C.rot C.rot.rot (C.rot.y₀_nadj_y₁ hG).2.1 (by rw [hrv]; exact hnv _),
      hne C.rot C.rot.rot.rot (C.rot.y₀_nadj_y₁ hG).2.2.1 (by rw [hrv, hrv]; exact hnv _)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne C C.rot (C.y₀_nadj_y₁ hG).2.1 (by rw [hrv]; exact hnv _),
      hne C C.rot.rot (C.y₀_nadj_y₁ hG).2.2.1 (by rw [hrv, hrv]; exact hnv _),
      hne C C.rot.rot.rot (C.y₀_nadj_y₁ hG).2.2.2 (by rw [hrv, hrv, hrv]; exact hnv _)⟩

/-- **Triangle-Edge `4×` Double-Count (`conway99_triangle_edge_c4_double_count`):**
In ANY Conway-99 graph `G = srg(99, 14, 1, 2)`:
- `∑_T p_T = 2 P`, `∑_T ℓ_T = 6 L`, `∑_T g_T = 4 G₀`, `∑_T c_m(T) = 4 c_m` (`m = 0, 1, 2`);
- `c₂(T) ≤ 3 p_T` for every triangle `T` (so `6 p_T + c₀(T) - c₂(T)` never underflows);
- `∑_T (6 p_T + c₀(T) - c₂(T)) = 8316`. -/
theorem conway99_triangle_edge_c4_double_count (hG : IsConway99 G) :
    (∑ T ∈ trianglesFinset G, triPrismCount G T = 2 * (prismFinset G).card) ∧
    (∑ T ∈ trianglesFinset G, triL23Count G T = 6 * (l23Finset G).card) ∧
    (∑ T ∈ trianglesFinset G, triIsoG8915Count hG T = 4 * (isoG8915Finset G).card) ∧
    (∀ m : ℕ, ∑ T ∈ trianglesFinset G, triC4ClassCount G m T = 4 * (c4Class G m).card) ∧
    (∑ T ∈ trianglesFinset G, (6 * triPrismCount G T + triC4ClassCount G 0 T) =
      8316 + ∑ T ∈ trianglesFinset G, triC4ClassCount G 2 T) := by
  classical
  have hp : ∑ T ∈ trianglesFinset G, triPrismCount G T = 2 * (prismFinset G).card := by
    have hdc := double_count (trianglesFinset G) (prismFinset G) fun T K => T ⊆ K
    rw [Finset.sum_congr rfl fun K hK => card_tri_in_prism hK, Finset.sum_const, smul_eq_mul,
      mul_comm] at hdc
    exact hdc
  have hl : ∑ T ∈ trianglesFinset G, triL23Count G T = 6 * (l23Finset G).card := by
    have hdc := double_count (trianglesFinset G) (l23Finset G) fun T M => T ⊆ M
    have hR : ∀ M ∈ l23Finset G, ((trianglesFinset G).filter fun T => T ⊆ M).card = 6 :=
      fun M hM => card_tri_in_l23 (Finset.mem_filter.mp hM).2
    rw [Finset.sum_congr rfl hR, Finset.sum_const, smul_eq_mul, mul_comm] at hdc
    exact hdc
  have hsub_4x : ∀ S : Finset (Finset V), S ⊆ c4Finset G →
      ∑ T ∈ trianglesFinset G, (S.filter fun Q => (T ∩ Q).card = 2).card = 4 * S.card := by
    intro S hS
    have hdc := double_count (trianglesFinset G) S fun T Q => (T ∩ Q).card = 2
    rw [Finset.sum_congr rfl fun Q hQ => card_tri_touching_c4 hG (hS hQ),
      Finset.sum_const, smul_eq_mul, mul_comm] at hdc
    exact hdc
  have hg : ∑ T ∈ trianglesFinset G, triIsoG8915Count hG T = 4 * (isoG8915Finset G).card := by
    simp_rw [triIsoG8915Count]
    rw [← (card_isoC4_eq hG).1]
    exact hsub_4x _ ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  have hcm : ∀ m : ℕ, ∑ T ∈ trianglesFinset G, triC4ClassCount G m T = 4 * (c4Class G m).card :=
    fun m => hsub_4x _ (Finset.filter_subset _ _)
  obtain ⟨_, _, hsum_c, h3P, _, _, _⟩ := conway99_c4_partition_and_prism_counts hG
  refine ⟨hp, hl, hg, hcm, ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp, hcm 0, hcm 2]
  omega

/-- The `S₁₂` Triangle-Shell gauge around a triangle `{a, b, c}` in Conway-99. -/
private structure TriShell (G : SimpleGraph V) (a b c : V) where
  hab : G.Adj a b
  hbc : G.Adj b c
  hca : G.Adj c a
  va : Fin 12 → V
  vb : Fin 12 → V
  vc : Fin 12 → V
  π : Fin 12 ≃ Fin 12
  αa : Fin 12 → Fin 12
  αb : Fin 12 → Fin 12
  αc : Fin 12 → Fin 12
  va_adj : ∀ i, G.Adj a (va i)
  vb_adj : ∀ i, G.Adj b (vb i)
  vc_adj : ∀ i, G.Adj c (vc i)
  va_ne : ∀ i, va i ≠ b ∧ va i ≠ c
  vb_ne : ∀ i, vb i ≠ c ∧ vb i ≠ a
  vc_ne : ∀ i, vc i ≠ a ∧ vc i ≠ b
  va_inj : Function.Injective va
  vb_inj : Function.Injective vb
  vc_inj : Function.Injective vc
  va_surj : ∀ x, G.Adj a x → x ≠ b → x ≠ c → ∃ i, va i = x
  vb_surj : ∀ x, G.Adj b x → x ≠ c → x ≠ a → ∃ i, vb i = x
  vc_surj : ∀ x, G.Adj c x → x ≠ a → x ≠ b → ∃ i, vc i = x
  ab_adj : ∀ i, G.Adj (va i) (vb i)
  bc_adj : ∀ i, G.Adj (vb i) (vc i)
  ca_adj : ∀ i, G.Adj (vc i) (va (π i))
  αa_invol : ∀ i, αa (αa i) = i
  αb_invol : ∀ i, αb (αb i) = i
  αc_invol : ∀ i, αc (αc i) = i
  αa_fpf : ∀ i, αa i ≠ i
  αb_fpf : ∀ i, αb i ≠ i
  αc_fpf : ∀ i, αc i ≠ i
  αa_adj : ∀ i, G.Adj (va i) (va (αa i))
  αb_adj : ∀ i, G.Adj (vb i) (vb (αb i))
  αc_adj : ∀ i, G.Adj (vc i) (vc (αc i))

/-- Cyclic `3`-fold rotation `(a, b, c) ↦ (b, c, a)` preserving `π`, `F`, and `N`. -/
private def TriShell.rot {a b c : V} (S : TriShell G a b c) : TriShell G b c a where
  hab := S.hbc; hbc := S.hca; hca := S.hab
  va := S.vb; vb := S.vc; vc := fun i => S.va (S.π i)
  π := S.π
  αa := S.αb; αb := S.αc; αc := fun i => S.π.symm (S.αa (S.π i))
  va_adj := S.vb_adj; vb_adj := S.vc_adj; vc_adj := fun i => S.va_adj (S.π i)
  va_ne := S.vb_ne; vb_ne := S.vc_ne; vc_ne := fun i => ⟨(S.va_ne _).1, (S.va_ne _).2⟩
  va_inj := S.vb_inj; vb_inj := S.vc_inj; vc_inj := S.va_inj.comp S.π.injective
  va_surj := S.vb_surj; vb_surj := S.vc_surj
  vc_surj := fun x hx hxa hxb => by
    obtain ⟨j, hj⟩ := S.va_surj x hx hxa hxb
    exact ⟨S.π.symm j, by simpa using hj⟩
  ab_adj := S.bc_adj; bc_adj := S.ca_adj; ca_adj := fun i => S.ab_adj (S.π i)
  αa_invol := S.αb_invol; αb_invol := S.αc_invol
  αc_invol := fun i => by simp [S.αa_invol]
  αa_fpf := S.αb_fpf; αb_fpf := S.αc_fpf
  αc_fpf := fun i h => S.αa_fpf (S.π i) (by have := congrArg S.π h; simpa using this)
  αa_adj := S.αb_adj; αb_adj := S.αc_adj
  αc_adj := fun i => by simpa using S.αa_adj (S.π i)

private def TriShell.F {a b c : V} (S : TriShell G a b c) : Finset (Fin 12) :=
  Finset.univ.filter fun i => S.π i = i

private def TriShell.N {a b c : V} (S : TriShell G a b c) : Finset (Fin 12) :=
  Finset.univ.filter fun i => S.π i ≠ i

private def TriShell.sa {a b c : V} (S : TriShell G a b c) : Finset (Fin 12) :=
  S.N.filter fun j => S.π (S.αa j) ≠ S.αa j

private def TriShell.fab {a b c : V} (S : TriShell G a b c) : Finset (Fin 12) :=
  S.F.filter fun i => S.αa i = S.αb i ∧ S.π (S.αa i) ≠ S.αa i

private def TriShell.eab {a b c : V} (S : TriShell G a b c) : Finset (Fin 12) :=
  S.N.filter fun j => S.αa j = S.αb j ∧ S.π (S.αa j) ≠ S.αa j

private lemma TriShell.va_nadj_bc (hG : IsConway99 G) {a b c : V} (S : TriShell G a b c) (i : Fin 12) :
    ¬ G.Adj (S.va i) b ∧ ¬ G.Adj (S.va i) c ∧ S.va i ≠ a :=
  ⟨fun h => (S.va_ne i).2 (Finset.card_le_one.mp (by rw [hG.srg.adj_common S.hab])
      (S.va i) (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (S.va_adj i),
        (SimpleGraph.mem_neighborFinset G _ _).mpr h.symm⟩)
      c (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr S.hca.symm,
        (SimpleGraph.mem_neighborFinset G _ _).mpr S.hbc⟩)),
   fun h => (S.va_ne i).1 (Finset.card_le_one.mp (by rw [hG.srg.adj_common S.hca.symm])
      (S.va i) (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (S.va_adj i),
        (SimpleGraph.mem_neighborFinset G _ _).mpr h.symm⟩)
      b (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr S.hab,
        (SimpleGraph.mem_neighborFinset G _ _).mpr S.hbc.symm⟩)),
   (G.ne_of_adj (S.va_adj i)).symm⟩

private lemma TriShell.va_ne_vb (hG : IsConway99 G) {a b c : V} (S : TriShell G a b c) (i j : Fin 12) :
    S.va i ≠ S.vb j := fun h => (S.va_nadj_bc hG i).1 (h ▸ (S.vb_adj j).symm)

private lemma TriShell.ab_adj_iff (hG : IsConway99 G) {a b c : V} (S : TriShell G a b c) (i j : Fin 12) :
    G.Adj (S.va i) (S.vb j) ↔ j = i := by
  refine ⟨fun h => ?_, fun h => h ▸ S.ab_adj i⟩
  have h2 := hG.srg.nonadj_common (S.va_ne i).1 (S.va_nadj_bc hG i).1
  have heq : G.neighborFinset (S.va i) ∩ G.neighborFinset b = {a, S.vb i} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw; simp at hw; rcases hw with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (S.va_adj i).symm,
          (SimpleGraph.mem_neighborFinset G _ _).mpr S.hab.symm⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (S.ab_adj i),
          (SimpleGraph.mem_neighborFinset G _ _).mpr (S.vb_adj i)⟩
    · rw [h2, Finset.card_pair (S.vb_ne i).2.symm]
  have hm : S.vb j ∈ ({a, S.vb i} : Finset V) := heq ▸ Finset.mem_inter.mpr
    ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h, (SimpleGraph.mem_neighborFinset G _ _).mpr (S.vb_adj j)⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  exact hm.elim (fun ha => ((S.vb_ne j).2 ha).elim) (fun hb => S.vb_inj hb)

private lemma TriShell.aa_adj_iff (hG : IsConway99 G) {a b c : V} (S : TriShell G a b c) (i j : Fin 12) :
    G.Adj (S.va i) (S.va j) ↔ j = S.αa i := by
  refine ⟨fun h => S.va_inj ?_, fun h => h ▸ S.αa_adj i⟩
  exact Finset.card_le_one.mp (by rw [hG.srg.adj_common (S.va_adj i)])
    (S.va j) (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (S.va_adj j),
      (SimpleGraph.mem_neighborFinset G _ _).mpr h⟩)
    (S.va (S.αa i)) (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (S.va_adj _),
      (SimpleGraph.mem_neighborFinset G _ _).mpr (S.αa_adj i)⟩)

private def TriShell.qAB (hG : IsConway99 G) {a b c : V} (S : TriShell G a b c) (i : Fin 12) :
    C4Frame G where
  x₀ := a; x₁ := b; x₂ := S.vb i; x₃ := S.va i
  h02 := (S.vb_ne i).2.symm; h13 := (S.va_ne i).1.symm
  hn02 := fun h => (S.rot.va_nadj_bc hG i).2.1 h.symm
  hn13 := fun h => (S.va_nadj_bc hG i).1 h.symm
  h01 := S.hab; h12 := S.vb_adj i; h23 := (S.ab_adj i).symm; h30 := (S.va_adj i).symm

private lemma TriShell.qAB_triMates (hG : IsConway99 G) {a b c : V} (S : TriShell G a b c)
    (i : Fin 12) :
    (S.qAB hG i).y₀ hG = c ∧
    (S.qAB hG i).rot.y₀ hG = S.vb (S.αb i) ∧
    (S.qAB hG i).rot.rot.rot.y₀ hG = S.va (S.αa i) ∧
    (G.Adj ((S.qAB hG i).y₀ hG) ((S.qAB hG i).rot.rot.y₀ hG) ↔ S.π i = i) ∧
    (G.Adj ((S.qAB hG i).rot.y₀ hG) ((S.qAB hG i).rot.rot.rot.y₀ hG) ↔ S.αa i = S.αb i) := by
  have hy0 : (S.qAB hG i).y₀ hG = c :=
    (triMate_eq_of_adj hG.srg S.hab S.hca.symm S.hbc).symm
  have hy1 : (S.qAB hG i).rot.y₀ hG = S.vb (S.αb i) :=
    (triMate_eq_of_adj hG.srg (S.vb_adj i) (S.vb_adj _) (S.αb_adj i)).symm
  have hy3 : (S.qAB hG i).rot.rot.rot.y₀ hG = S.va (S.αa i) :=
    (triMate_eq_of_adj hG.srg (S.va_adj i).symm (S.αa_adj i) (S.va_adj _)).symm
  refine ⟨hy0, hy1, hy3, ?_, ?_⟩
  · rw [hy0]
    set y2 := (S.qAB hG i).rot.rot.y₀ hG
    constructor
    · intro hcy2
      have hne_a : y2 ≠ a := (S.qAB hG i).rot.rot.y₀_props hG |>.2.2.2.2.1
      have hne_b : y2 ≠ b := (S.qAB hG i).rot.rot.y₀_props hG |>.2.2.2.2.2.1
      obtain ⟨j, hj⟩ := S.vc_surj y2 hcy2 hne_a hne_b
      have hbv : G.Adj (S.vb i) (S.vc j) := hj ▸ ((S.qAB hG i).rot.rot.y₀_props hG).1
      have hav : G.Adj (S.va i) (S.vc j) := hj ▸ ((S.qAB hG i).rot.rot.y₀_props hG).2.1
      have hji : j = i := (S.rot.ab_adj_iff hG i j).mp hbv
      rw [hji] at hav
      have hpi_s := (S.rot.rot.ab_adj_iff hG i (S.π.symm i)).mp (by simpa [TriShell.rot] using hav.symm)
      have h' := congrArg S.π hpi_s
      simpa using h'.symm
    · intro hpi
      have hy2e : y2 = S.vc i := (triMate_eq_of_adj hG.srg (S.ab_adj i).symm (S.bc_adj i)
        (by simpa [hpi] using (S.ca_adj i).symm)).symm
      rw [hy2e]; exact S.vc_adj i
  · rw [hy1, hy3, G.adj_comm]; exact (S.ab_adj_iff hG (S.αa i) (S.αb i)).trans eq_comm

private lemma TriShell.qAB_prismCount (hG : IsConway99 G) {a b c : V} (S : TriShell G a b c)
    (i : Fin 12) :
    c4PrismCount G (S.qAB hG i).verts =
      (if S.π i = i then 1 else 0) + (if S.αa i = S.αb i then 1 else 0) := by
  have ht := S.qAB_triMates hG i
  rw [(S.qAB hG i).prismCount_eq hG]
  simp only [ht.2.2.2.1, ht.2.2.2.2]

private lemma TriShell.qAB_mem_c4 (hG : IsConway99 G) {a b c : V} (S : TriShell G a b c)
    (i : Fin 12) : (S.qAB hG i).verts ∈ c4Finset G := by
  classical
  let C := S.qAB hG i
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isC4Set_iff_cycle _).mpr
    ⟨C.x₀, C.x₁, C.x₂, C.x₃, C.h02, C.h13, C.hn02, C.hn13, C.h01, C.h12, C.h23, C.h30, rfl⟩⟩

private lemma TriShell.qAB_iso_iff (hG : IsConway99 G) {a b c : V} (S : TriShell G a b c)
    {i : Fin 12} (hpi : S.π i = i) (hab : S.αa i = S.αb i) :
    (S.qAB hG i).verts ∈ isoC4Finset hG ↔ S.π (S.αa i) ≠ S.αa i := by
  classical
  have ht := S.qAB_triMates hG i
  have h02 := ht.2.2.2.1.mpr hpi
  have h13 := ht.2.2.2.2.mpr hab
  have h2m : (S.qAB hG i).verts ∈ c4Class G 2 := Finset.mem_filter.mpr
    ⟨S.qAB_mem_c4 hG i, by rw [S.qAB_prismCount hG i, ite_eq_left hpi, ite_eq_left hab]⟩
  have hy2 : (S.qAB hG i).rot.rot.y₀ hG = S.vc i :=
    (triMate_eq_of_adj hG.srg (S.ab_adj i).symm (S.bc_adj i) (by simpa [hpi] using (S.ca_adj i).symm)).symm
  let e := (S.qAB hG i).mkG8915Iso hG h02 h13
  set j := S.αa i
  have hne_ji : j ≠ i := S.αa_fpf i
  constructor
  · intro hiso hpj
    have hno := (Finset.mem_filter.mp (Finset.mem_filter.mp hiso).2).2
    have hnot : S.vc j ∉ g8915OfC4 hG (S.qAB hG i).verts := by
      rw [(S.qAB hG i).g8915OfC4_eq hG, ht.1, ht.2.1, hy2, ht.2.2.1]
      dsimp only [TriShell.qAB]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => S.rot.rot.va_ne_vb hG j (S.π.symm (S.αa i)) (by simpa [TriShell.rot] using h),
        (S.rot.va_ne_vb hG (S.αb i) j).symm, (S.rot.rot.va_nadj_bc hG j).2.2,
        (S.vc_ne j).1, (S.vc_ne j).2, fun h => hne_ji (S.vc_inj h),
        fun h => S.rot.rot.va_ne_vb hG j (S.π.symm i) (by simpa [TriShell.rot] using h),
        (S.rot.va_ne_vb hG i j).symm⟩
    have hsub : ({0, 1, 2} : Finset (Fin 8)) ⊆ attachSet e (S.vc j) := by
      intro k hk; simp at hk; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hv := (S.qAB hG i).mkG8915Iso_vals hG h02 h13
      rcases hk with rfl | rfl | rfl
      · show G.Adj (S.vc j) (e 0).1; rw [show (e 0).1 = _ from hv.1, ht.2.2.1]; simpa [hpj] using S.ca_adj j
      · show G.Adj (S.vc j) (e 1).1; rw [show (e 1).1 = _ from hv.2.1, ht.2.1, ← hab]; exact (S.bc_adj j).symm
      · show G.Adj (S.vc j) (e 2).1; rw [show (e 2).1 = _ from hv.2.2.1, ht.1]; exact (S.vc_adj j).symm
    exact hno _ (g8915_three_nb_extends_l23 hG e hnot (le_trans (by decide) (Finset.card_le_card hsub))).2
      (Finset.subset_insert _ _)
  · intro hpj
    refine Finset.mem_filter.mpr ⟨h2m, Finset.mem_filter.mpr
      ⟨(c4Class2_g8915_bij hG).1 _ h2m |>.1, fun M hML hHM => ?_⟩⟩
    have hM9 := hML.card_eq
    have hH8 : (g8915OfC4 hG (S.qAB hG i).verts).card = 8 := by
      have := Fintype.card_congr e.toEquiv; simpa using this.symm
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hHM, hM9, hH8] : (M \ _).card = 1)
    have hwm : w ∈ M \ g8915OfC4 hG (S.qAB hG i).verts := by rw [hw]; simp
    have hwM : w ∈ M := (Finset.mem_sdiff.mp hwm).1
    have hwNot : w ∉ g8915OfC4 hG (S.qAB hG i).verts := (Finset.mem_sdiff.mp hwm).2
    have hM_eq : insert w (g8915OfC4 hG (S.qAB hG i).verts) = M := by
      have := Finset.union_sdiff_of_subset hHM; rw [hw] at this; simpa [Finset.union_comm] using this
    have hdeg4 : (G.neighborFinset w ∩ g8915OfC4 hG (S.qAB hG i).verts).card = 4 := by
      have hd := hML.deg w hwM
      rw [← hM_eq] at hd
      have heq : G.neighborFinset w ∩ insert w (g8915OfC4 hG (S.qAB hG i).verts) =
          G.neighborFinset w ∩ g8915OfC4 hG (S.qAB hG i).verts := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨hx, h⟩ => h.elim (fun r => (G.loopless.irrefl w (r ▸ hx)).elim) (fun h' => ⟨hx, h'⟩),
          fun ⟨hx, h'⟩ => ⟨hx, Or.inr h'⟩⟩
      rwa [heq] at hd
    have hcard_att : (attachSet e w).card = 4 := by
      rw [← hdeg4]
      refine Finset.card_bij (fun k _ => (e k).1)
        (fun k hk => Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hk).2, (e k).2⟩)
        (fun _ _ _ _ h => e.injective (Subtype.ext h))
        (fun x hx => ⟨e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hx).1⟩,
          congrArg Subtype.val (e.apply_symm_apply ⟨x, (Finset.mem_inter.mp hx).2⟩)⟩)
    have hrim := (g8915_three_nb_extends_l23 hG e hwNot (by omega)).1
    have hv := (S.qAB hG i).mkG8915Iso_vals hG h02 h13
    have hw_c : G.Adj c w := by
      have ha : G.Adj w (e 2).1 := (Finset.mem_filter.mp (by rw [hrim]; decide : (2 : Fin 8) ∈ attachSet e w)).2
      rw [show (e 2).1 = _ from hv.2.2.1, ht.1] at ha; exact ha.symm
    have hw_vbj : G.Adj (S.vb j) w := by
      have ha : G.Adj w (e 1).1 := (Finset.mem_filter.mp (by rw [hrim]; decide : (1 : Fin 8) ∈ attachSet e w)).2
      rw [show (e 1).1 = _ from hv.2.1, ht.2.1, ← hab] at ha; exact ha.symm
    have hw_vaj : G.Adj w (S.va j) := by
      have ha : G.Adj w (e 0).1 := (Finset.mem_filter.mp (by rw [hrim]; decide : (0 : Fin 8) ∈ attachSet e w)).2
      rwa [show (e 0).1 = _ from hv.1, ht.2.2.1] at ha
    have hw_na : w ≠ a := fun h => by
      subst h; rw [(S.qAB hG i).g8915OfC4_eq hG] at hwNot; exact hwNot (by simp [TriShell.qAB])
    have hw_nb : w ≠ b := fun h => by
      subst h; rw [(S.qAB hG i).g8915OfC4_eq hG] at hwNot; exact hwNot (by simp [TriShell.qAB])
    obtain ⟨k, hk⟩ := S.vc_surj w hw_c hw_na hw_nb
    rw [← hk] at hw_vbj hw_vaj
    have hkj : k = j := (S.rot.ab_adj_iff hG j k).mp hw_vbj
    rw [hkj] at hw_vaj
    have hpi_j := (S.rot.rot.ab_adj_iff hG j (S.π.symm j)).mp (by simpa [TriShell.rot] using hw_vaj)
    have := congrArg S.π hpi_j; exact hpj (by simpa using this.symm)

private lemma TriShell.fab_disj_rot (hG : IsConway99 G) {a b c : V} (S : TriShell G a b c) :
    Disjoint S.fab S.rot.fab := by
  classical
  rw [Finset.disjoint_left]; intro i h1 h2
  obtain ⟨hiF, hab, hpj⟩ := Finset.mem_filter.mp h1
  obtain ⟨_, hbc, _⟩ := Finset.mem_filter.mp h2
  have hpi : S.π i = i := (Finset.mem_filter.mp hiF).2
  have hiso := (S.qAB_iso_iff hG hpi hab).mpr hpj
  have ht := S.qAB_triMates hG i
  have h02 := ht.2.2.2.1.mpr hpi
  have h13 := ht.2.2.2.2.mpr hab
  have hy2 : (S.qAB hG i).rot.rot.y₀ hG = S.vc i :=
    (triMate_eq_of_adj hG.srg (S.ab_adj i).symm (S.bc_adj i) (by simpa [hpi] using (S.ca_adj i).symm)).symm
  let e := (S.qAB hG i).mkG8915Iso hG h02 h13
  set j := S.αb i
  have hne_ji : j ≠ i := S.αb_fpf i
  have hnot : S.vc j ∉ g8915OfC4 hG (S.qAB hG i).verts := by
    rw [(S.qAB hG i).g8915OfC4_eq hG, ht.1, ht.2.1, hy2, ht.2.2.1]
    dsimp only [TriShell.qAB]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => S.rot.rot.va_ne_vb hG j (S.π.symm (S.αa i)) (by simpa [TriShell.rot] using h),
      (S.rot.va_ne_vb hG (S.αb i) j).symm, (S.rot.rot.va_nadj_bc hG j).2.2,
      (S.vc_ne j).1, (S.vc_ne j).2, fun h => hne_ji (S.vc_inj h),
      fun h => S.rot.rot.va_ne_vb hG j (S.π.symm i) (by simpa [TriShell.rot] using h),
      (S.rot.va_ne_vb hG i j).symm⟩
  have hsub : ({1, 2, 5} : Finset (Fin 8)) ⊆ attachSet e (S.vc j) := by
    intro k hk; simp at hk; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hv := (S.qAB hG i).mkG8915Iso_vals hG h02 h13
    rcases hk with rfl | rfl | rfl
    · show G.Adj (S.vc j) (e 1).1; rw [show (e 1).1 = _ from hv.2.1, ht.2.1]; exact (S.bc_adj j).symm
    · show G.Adj (S.vc j) (e 2).1; rw [show (e 2).1 = _ from hv.2.2.1, ht.1]; exact (S.vc_adj j).symm
    · show G.Adj (S.vc j) (e 5).1; rw [show (e 5).1 = _ from hv.2.2.2.2.2.1, hy2, show j = S.αc i from hbc]; exact (S.αc_adj i).symm
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hiso).2).2 _
    (g8915_three_nb_extends_l23 hG e hnot (le_trans (by decide) (Finset.card_le_card hsub))).2
    (Finset.subset_insert _ _)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma TriShell.sa_even {a b c : V} (S : TriShell G a b c) :
    ∃ k : ℕ, S.sa.card = 2 * k :=
  card_even_of_fpf_invol S.sa.card S.sa rfl S.αa
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hj).2⟩, by rw [S.αa_invol]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2⟩)
    (fun j _ => S.αa_invol j) (fun j _ => S.αa_fpf j)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma TriShell.rot3_fab {a b c : V} (S : TriShell G a b c) :
    S.rot.rot.rot.fab = S.fab := by
  ext i
  constructor
  · intro hm
    obtain ⟨hiF, heq, hne⟩ := Finset.mem_filter.mp hm
    have hpi : S.π i = i := (Finset.mem_filter.mp hiF).2
    dsimp only [TriShell.rot] at heq hne
    rw [hpi] at heq hne
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩,
      S.π.symm.injective heq,
      fun h => hne (by rw [S.π.apply_symm_apply]; exact (S.π.symm_apply_eq.mpr h.symm).symm)⟩
  · intro hm
    obtain ⟨hiF, heq, hne⟩ := Finset.mem_filter.mp hm
    have hpi : S.π i = i := (Finset.mem_filter.mp hiF).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩, ?_, ?_⟩
    · dsimp only [TriShell.rot]; rw [hpi, heq]
    · dsimp only [TriShell.rot]; intro h
      rw [hpi, S.π.apply_symm_apply] at h
      exact hne (S.π.symm_apply_eq.mp h.symm).symm

private lemma TriShell.sa_add_fab_le_N (hG : IsConway99 G) {a b c : V} (S : TriShell G a b c) :
    S.sa.card + S.fab.card + S.rot.rot.fab.card ≤ S.N.card := by
  have hd_ab_ca : Disjoint S.fab S.rot.rot.fab := by
    have h := S.rot.rot.fab_disj_rot hG
    rw [S.rot3_fab] at h; exact h.symm
  have hpi_N : ∀ {x : Fin 12}, S.π x ≠ x → S.π (S.π x) ≠ S.π x :=
    fun hx h => hx (S.π.injective h)
  have hca_N : ∀ i ∈ S.rot.rot.fab, S.αa i ∈ S.N := by
    intro i hi
    obtain ⟨hiF, heq, hne⟩ := Finset.mem_filter.mp hi
    have hpi : S.π i = i := (Finset.mem_filter.mp hiF).2
    dsimp only [TriShell.rot] at heq hne
    rw [hpi] at heq
    have hα : S.αa i = S.π (S.αc i) := (S.π.symm_apply_eq.mp heq.symm)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα ▸ hpi_N hne⟩
  have hα_inj : Function.Injective S.αa := fun x y h => by
    have := congrArg S.αa h; rwa [S.αa_invol, S.αa_invol] at this
  let A := (S.fab ∪ S.rot.rot.fab).image S.αa
  have hA_sub : A ⊆ S.N := by
    intro j hj; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rcases Finset.mem_union.mp hi with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩
    · exact hca_N i h
  have hA_disj : Disjoint S.sa A := Finset.disjoint_left.mpr fun j hjs hjA => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hjA
    have hF : S.π i = i := by
      rcases Finset.mem_union.mp hi with h | h
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    exact (Finset.mem_filter.mp hjs).2 (by rw [S.αa_invol, hF])
  have hle : (S.sa ∪ A).card ≤ S.N.card := Finset.card_le_card (Finset.union_subset (fun _ hj => (Finset.mem_filter.mp hj).1) hA_sub)
  rw [Finset.card_union_of_disjoint hA_disj, Finset.card_image_of_injective _ hα_inj,
    Finset.card_union_of_disjoint hd_ab_ca] at hle
  omega

private lemma TriShell.c0AB_eq (hG : IsConway99 G) {a b c : V} (S : TriShell G a b c) :
    (Finset.univ.filter fun i : Fin 12 => c4PrismCount G (S.qAB hG i).verts = 0).card +
      S.fab.card + S.eab.card = S.N.card := by
  let C0 := S.N.filter fun j => S.αa j ≠ S.αb j
  let C1 := S.N.filter fun j => S.αa j = S.αb j
  let M1 := S.N.filter fun j => S.αa j = S.αb j ∧ S.π (S.αa j) = S.αa j
  have hC0_eq : (Finset.univ.filter fun i : Fin 12 => c4PrismCount G (S.qAB hG i).verts = 0) = C0 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, C0, TriShell.N, S.qAB_prismCount hG i]
    by_cases h1 : S.π i = i <;> by_cases h2 : S.αa i = S.αb i <;> simp [h1, h2]
  have hM1_eq : M1.card = S.fab.card := by
    refine Finset.card_bij (fun j _ => S.αa j)
      (fun j hj => by
        obtain ⟨hjN, heq, hF⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩, ?_, ?_⟩
        · rw [S.αa_invol, heq, S.αb_invol]
        · rw [S.αa_invol]; exact (Finset.mem_filter.mp hjN).2)
      (fun _ _ _ _ h => by have := congrArg S.αa h; rwa [S.αa_invol, S.αa_invol] at this)
      (fun i hi => by
        obtain ⟨hiF, heq, hN⟩ := Finset.mem_filter.mp hi
        refine ⟨S.αa i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩, ?_, ?_⟩,
          S.αa_invol i⟩
        · rw [S.αa_invol, heq, S.αb_invol]
        · rw [S.αa_invol]; exact (Finset.mem_filter.mp hiF).2)
  have h1 := Finset.card_filter_add_card_filter_not (s := S.N) (p := fun j => S.αa j = S.αb j)
  have h2 := Finset.card_filter_add_card_filter_not (s := C1) (p := fun j => S.π (S.αa j) = S.αa j)
  have hM1f : C1.filter (fun j => S.π (S.αa j) = S.αa j) = M1 := by ext j; simp [C1, M1, and_assoc]
  have heabf : C1.filter (fun j => ¬ S.π (S.αa j) = S.αa j) = S.eab := by ext j; simp [C1, TriShell.eab, and_assoc]
  rw [hM1f, heabf, hM1_eq] at h2
  rw [hC0_eq]; change C1.card + C0.card = S.N.card at h1; omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma TriShell.eab_sub {a b c : V} (S : TriShell G a b c) :
    S.eab ⊆ S.sa ∧ S.eab ⊆ S.rot.sa :=
  ⟨fun _ hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.2⟩,
   fun _ hj => by
     obtain ⟨hjN, heq, hne⟩ := Finset.mem_filter.mp hj
     exact Finset.mem_filter.mpr ⟨hjN, by dsimp [TriShell.rot]; rwa [← heq]⟩⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma TriShell.rot3_sa_card {a b c : V} (S : TriShell G a b c) :
    S.rot.rot.rot.sa.card = S.sa.card := by
  refine Finset.card_bij (fun j _ => S.π j)
    (fun j hj => by
      obtain ⟨hjN, hne⟩ := Finset.mem_filter.mp hj
      have hjN' : S.π j ≠ j := (Finset.mem_filter.mp hjN).2
      dsimp only [TriShell.rot] at hne
      rw [S.π.apply_symm_apply] at hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => hjN' (S.π.injective h)⟩,
        fun h => hne (S.π.symm_apply_eq.mpr h.symm |>.symm)⟩)
    (fun _ _ _ _ h => S.π.injective h)
    (fun i hi => by
      obtain ⟨hiN, hne⟩ := Finset.mem_filter.mp hi
      refine ⟨S.π.symm i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩,
        S.π.apply_symm_apply i⟩
      · dsimp only [TriShell.rot]
        rw [S.π.apply_symm_apply]
        intro h; exact (Finset.mem_filter.mp hiN).2 (S.π.symm_apply_eq.mp h.symm).symm
      · dsimp only [TriShell.rot]
        rw [S.π.apply_symm_apply, S.π.apply_symm_apply]
        intro h; exact hne (S.π.symm_apply_eq.mp h.symm).symm)

private lemma TriShell.no_triple_two (hG : IsConway99 G) {a b c : V} (S : TriShell G a b c) :
    ¬ (S.sa.card = 2 ∧ S.rot.sa.card = 2 ∧ S.rot.rot.sa.card = 2 ∧
       S.eab.card = 2 ∧ S.rot.eab.card = 2 ∧ S.rot.rot.eab.card = 2) := by
  rintro ⟨hsa, hsb, hsc, heab, hebc, heca⟩
  have hsa'_card : S.rot.rot.rot.sa.card = 2 := S.rot3_sa_card.trans hsa
  have h1 : S.eab = S.sa := Finset.eq_of_subset_of_card_le (S.eab_sub).1 (by omega)
  have h2 : S.eab = S.rot.sa := Finset.eq_of_subset_of_card_le (S.eab_sub).2 (by omega)
  have h3 : S.rot.eab = S.rot.sa := Finset.eq_of_subset_of_card_le S.rot.eab_sub.1 (by omega)
  have h4 : S.rot.eab = S.rot.rot.sa := Finset.eq_of_subset_of_card_le S.rot.eab_sub.2 (by omega)
  have h5 : S.rot.rot.eab = S.rot.rot.sa := Finset.eq_of_subset_of_card_le S.rot.rot.eab_sub.1 (by omega)
  have h6 : S.rot.rot.eab = S.rot.rot.rot.sa := Finset.eq_of_subset_of_card_le S.rot.rot.eab_sub.2 (by omega)
  obtain ⟨r₁, r₂, hne, hR⟩ := Finset.card_eq_two.mp hsa
  have hmem : ∀ {X : Finset (Fin 12)} {x : Fin 12}, X = S.sa → x ∈ X → x = r₁ ∨ x = r₂ := by
    intro X x hX hx; rw [hX, hR, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx
  have hr1 : r₁ ∈ S.sa := by rw [hR]; simp
  have hr2 : r₂ ∈ S.sa := by rw [hR]; simp
  have hαa1 : S.αa r₁ = r₂ := by
    have hm : S.αa r₁ ∈ S.sa := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hr1).2⟩, by rw [S.αa_invol]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr1).1).2⟩
    exact (hmem rfl hm).resolve_left (S.αa_fpf r₁)
  have hαb1 : S.αb r₁ = r₂ := by
    have hm : r₁ ∈ S.eab := h1 ▸ hr1
    rw [← (Finset.mem_filter.mp hm).2.1, hαa1]
  have hpi2 : S.π r₂ = r₁ := by
    have hsa'_eq : S.rot.rot.rot.sa = S.sa := h6.symm.trans (h5.trans (h4.symm.trans (h3.trans (h2.symm.trans h1))))
    have hr2' : r₂ ∈ S.rot.rot.rot.sa := hsa'_eq ▸ hr2
    have hπm : S.π r₂ ∈ S.sa := by
      obtain ⟨hjN, hnp⟩ := Finset.mem_filter.mp hr2'
      have hjN' : S.π r₂ ≠ r₂ := (Finset.mem_filter.mp hjN).2
      dsimp only [TriShell.rot] at hnp
      rw [S.π.apply_symm_apply] at hnp
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => hjN' (S.π.injective h)⟩,
        fun h => hnp (S.π.symm_apply_eq.mpr h.symm |>.symm)⟩
    exact (hmem rfl hπm).resolve_right (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).2
  -- Three distinct common neighbors `{va r₂, vb r₁, vc r₂}` of non-adjacent `(va r₁, vb r₂)`
  have hsub : ({S.va r₂, S.vb r₁, S.vc r₂} : Finset V) ⊆
      G.neighborFinset (S.va r₁) ∩ G.neighborFinset (S.vb r₂) := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (hαa1 ▸ S.αa_adj r₁),
        (SimpleGraph.mem_neighborFinset G _ _).mpr (S.ab_adj r₂).symm⟩
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (S.ab_adj r₁),
        (SimpleGraph.mem_neighborFinset G _ _).mpr (hαb1 ▸ S.αb_adj r₁).symm⟩
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (hpi2 ▸ (S.ca_adj r₂).symm),
        (SimpleGraph.mem_neighborFinset G _ _).mpr (S.bc_adj r₂)⟩
  have hna : ¬ G.Adj (S.va r₁) (S.vb r₂) := fun h => hne ((S.ab_adj_iff hG r₁ r₂).mp h).symm
  have hle := Finset.card_le_card hsub
  rw [hG.srg.nonadj_common (S.va_ne_vb hG r₁ r₂) hna, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] at hle
  · omega
  · simp only [Finset.mem_singleton]; exact S.rot.va_ne_vb hG r₁ r₂
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨S.va_ne_vb hG r₂ r₁, fun h => S.rot.rot.va_ne_vb hG r₂ (S.π.symm r₂) (by simpa [TriShell.rot] using h.symm)⟩

private lemma triShell_extN_card (hG : IsConway99 G) {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : y ≠ z) :
    (((G.neighborFinset x).erase y).erase z).card = 12 := by
  have hy : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G _ _).mpr hxy
  have hz : z ∈ (G.neighborFinset x).erase y := Finset.mem_erase.mpr
    ⟨hyz.symm, (SimpleGraph.mem_neighborFinset G _ _).mpr hxz⟩
  rw [Finset.card_erase_of_mem hz, Finset.card_erase_of_mem hy, hG.srg.deg x]

private lemma triShell_extN_swap {x y z u : V}
    (h : u ∈ ((G.neighborFinset x).erase y).erase z) :
    u ∈ ((G.neighborFinset x).erase z).erase y := by
  have h1 := Finset.mem_erase.mp h
  have h2 := Finset.mem_erase.mp h1.2
  exact Finset.mem_erase.mpr ⟨h2.1, Finset.mem_erase.mpr ⟨h1.1, h2.2⟩⟩

private lemma triShell_step (hG : IsConway99 G) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    {u : V} (hu : u ∈ ((G.neighborFinset x).erase y).erase z) :
    ∃! v : V, v ∈ ((G.neighborFinset y).erase z).erase x ∧ G.Adj u v := by
  have h1 := Finset.mem_erase.mp hu
  have h2 := Finset.mem_erase.mp h1.2
  have huz : u ≠ z := h1.1
  have huy : u ≠ y := h2.1
  have hux : G.Adj x u := (SimpleGraph.mem_neighborFinset G _ _).mp h2.2
  have hna : ¬ G.Adj u y := fun h => huz (Finset.card_le_one.mp (by rw [hG.srg.adj_common hxy])
    u (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hux,
      (SimpleGraph.mem_neighborFinset G _ _).mpr h.symm⟩)
    z (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hzx.symm,
      (SimpleGraph.mem_neighborFinset G _ _).mpr hyz⟩))
  obtain ⟨v, ⟨hvx, huv, hyv⟩, huniq⟩ := existsUnique_otherCommonNeighbor hG.srg huy hna hux.symm hxy.symm
  have hvz : v ≠ z := fun h => by
    subst h
    exact huy (Finset.card_le_one.mp (by rw [hG.srg.adj_common hzx.symm])
      u (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hux,
        (SimpleGraph.mem_neighborFinset G _ _).mpr huv.symm⟩)
      y (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxy,
        (SimpleGraph.mem_neighborFinset G _ _).mpr hyz.symm⟩))
  exact ⟨v, ⟨Finset.mem_erase.mpr ⟨hvx, Finset.mem_erase.mpr ⟨hvz,
    (SimpleGraph.mem_neighborFinset G _ _).mpr hyv⟩⟩, huv⟩,
    fun w ⟨hwm, huw⟩ => huniq w ⟨(Finset.mem_erase.mp hwm).1, huw,
      (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hwm).2).2⟩⟩

omit [Fintype V] [DecidableRel G.Adj] in
private lemma triShell_fin12_surj (f : Fin 12 → V) {S : Finset V} (hS : S.card = 12)
    (hfm : ∀ i, f i ∈ S) (hfi : Function.Injective f) : ∀ x ∈ S, ∃ i, f i = x := by
  have him : Finset.univ.image f = S :=
    Finset.eq_of_subset_of_card_le (fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hfm i)
      (by rw [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_fin, hS])
  intro x hx; rw [← him] at hx; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx; exact ⟨i, hi⟩

private lemma triShell_mkAlpha (hG : IsConway99 G) {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (f : Fin 12 → V) (hfm : ∀ i, f i ∈ ((G.neighborFinset x).erase y).erase z)
    (hfi : Function.Injective f) :
    ∃ α : Fin 12 → Fin 12, (∀ i, α (α i) = i) ∧ (∀ i, α i ≠ i) ∧ (∀ i, G.Adj (f i) (f (α i))) := by
  have hsurj := triShell_fin12_surj f (triShell_extN_card hG hxy hxz (G.ne_of_adj hyz)) hfm hfi
  let eS : Fin 12 ≃ {u // u ∈ ((G.neighborFinset x).erase y).erase z} :=
    Equiv.ofBijective (fun i => ⟨f i, hfm i⟩)
      ⟨fun _ _ h => hfi (congrArg Subtype.val h), fun ⟨u, hu⟩ => by obtain ⟨i, hi⟩ := hsurj u hu; exact ⟨i, Subtype.ext hi⟩⟩
  have hxf : ∀ i, G.Adj x (f i) := fun i =>
    (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp (hfm i)).2).2
  have htm_mem : ∀ i, triMate hG.srg x (f i) ∈ ((G.neighborFinset x).erase y).erase z := fun i => by
    have hfne_z : f i ≠ z := (Finset.mem_erase.mp (hfm i)).1
    have hfne_y : f i ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp (hfm i)).2).1
    refine Finset.mem_erase.mpr ⟨fun h => hfne_y ?_, Finset.mem_erase.mpr ⟨fun h => hfne_z ?_,
      (SimpleGraph.mem_neighborFinset G _ _).mpr (triMate_adj_left hG.srg (hxf i))⟩⟩
    · have h1 := h ▸ triMate_adj_right hG.srg (hxf i)
      exact Finset.card_le_one.mp (by rw [hG.srg.adj_common hxz])
        (f i) (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (hxf i),
          (SimpleGraph.mem_neighborFinset G _ _).mpr h1.symm⟩)
        y (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxy,
          (SimpleGraph.mem_neighborFinset G _ _).mpr hyz.symm⟩)
    · have h1 := h ▸ triMate_adj_right hG.srg (hxf i)
      exact Finset.card_le_one.mp (by rw [hG.srg.adj_common hxy])
        (f i) (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (hxf i),
          (SimpleGraph.mem_neighborFinset G _ _).mpr h1.symm⟩)
        z (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hxz,
          (SimpleGraph.mem_neighborFinset G _ _).mpr hyz⟩)
  let α : Fin 12 → Fin 12 := fun i => eS.symm ⟨triMate hG.srg x (f i), htm_mem i⟩
  have hα_val : ∀ i, f (α i) = triMate hG.srg x (f i) := fun i =>
    congrArg Subtype.val (eS.apply_symm_apply ⟨triMate hG.srg x (f i), htm_mem i⟩)
  exact ⟨α, fun i => hfi (by rw [hα_val, hα_val, triMate_invol hG.srg (hxf i)]),
    fun i h => triMate_ne_right hG.srg (hxf i) (by rw [← hα_val, h]),
    fun i => by rw [hα_val]; exact triMate_adj_right hG.srg (hxf i)⟩

private lemma exists_triShell (hG : IsConway99 G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    Nonempty (TriShell G a b c) := by
  let ea : Fin 12 ≃ {x // x ∈ ((G.neighborFinset a).erase b).erase c} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact triShell_extN_card hG hab hca.symm (G.ne_of_adj hbc))).symm
  let va : Fin 12 → V := fun i => (ea i).1
  let vb : Fin 12 → V := fun i => (triShell_step hG hab hbc hca (ea i).2).choose
  have hvb_sp : ∀ i, vb i ∈ ((G.neighborFinset b).erase c).erase a ∧ G.Adj (va i) (vb i) :=
    fun i => (triShell_step hG hab hbc hca (ea i).2).choose_spec.1
  let vc : Fin 12 → V := fun i => (triShell_step hG hbc hca hab (hvb_sp i).1).choose
  have hvc_sp : ∀ i, vc i ∈ ((G.neighborFinset c).erase a).erase b ∧ G.Adj (vb i) (vc i) :=
    fun i => (triShell_step hG hbc hca hab (hvb_sp i).1).choose_spec.1
  let piV : Fin 12 → V := fun i => (triShell_step hG hca hab hbc (hvc_sp i).1).choose
  have hpi_sp : ∀ i, piV i ∈ ((G.neighborFinset a).erase b).erase c ∧ G.Adj (vc i) (piV i) :=
    fun i => (triShell_step hG hca hab hbc (hvc_sp i).1).choose_spec.1
  let πFun : Fin 12 → Fin 12 := fun i => ea.symm ⟨piV i, (hpi_sp i).1⟩
  have hvb_inj : Function.Injective vb := fun i j h => by
    obtain ⟨_, _, hu⟩ := triShell_step hG hab.symm hca.symm hbc.symm (triShell_extN_swap (hvb_sp i).1)
    exact ea.injective (Subtype.ext ((hu _ ⟨triShell_extN_swap (ea i).2, (hvb_sp i).2.symm⟩).trans
      (hu _ ⟨triShell_extN_swap (ea j).2, (h ▸ (hvb_sp j).2).symm⟩).symm))
  have hvc_inj : Function.Injective vc := fun i j h => by
    obtain ⟨_, _, hu⟩ := triShell_step hG hbc.symm hab.symm hca.symm (triShell_extN_swap (hvc_sp i).1)
    exact hvb_inj ((hu _ ⟨triShell_extN_swap (hvb_sp i).1, (hvc_sp i).2.symm⟩).trans
      (hu _ ⟨triShell_extN_swap (hvb_sp j).1, (h ▸ (hvc_sp j).2).symm⟩).symm)
  have hπ_inj : Function.Injective πFun := fun i j h => by
    have hpe : piV i = piV j := congrArg Subtype.val (ea.symm.injective h)
    obtain ⟨_, _, hu⟩ := triShell_step hG hca.symm hbc.symm hab.symm (triShell_extN_swap (hpi_sp i).1)
    exact hvc_inj ((hu _ ⟨triShell_extN_swap (hvc_sp i).1, (hpi_sp i).2.symm⟩).trans
      (hu _ ⟨triShell_extN_swap (hvc_sp j).1, (hpe ▸ (hpi_sp j).2).symm⟩).symm)
  obtain ⟨αa, ha1, ha2, ha3⟩ := triShell_mkAlpha hG hab hca.symm hbc va (fun i => (ea i).2) (fun _ _ h => ea.injective (Subtype.ext h))
  obtain ⟨αb, hb1, hb2, hb3⟩ := triShell_mkAlpha hG hbc hab.symm hca vb (fun i => (hvb_sp i).1) hvb_inj
  obtain ⟨αc, hc1, hc2, hc3⟩ := triShell_mkAlpha hG hca hbc.symm hab vc (fun i => (hvc_sp i).1) hvc_inj
  exact ⟨{
    hab, hbc, hca, va, vb, vc,
    π := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπ_inj),
    αa, αb, αc,
    va_adj := fun i => (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp (ea i).2).2).2,
    vb_adj := fun i => (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp (hvb_sp i).1).2).2,
    vc_adj := fun i => (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp (hvc_sp i).1).2).2,
    va_ne := fun i => ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (ea i).2).2).1, (Finset.mem_erase.mp (ea i).2).1⟩,
    vb_ne := fun i => ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (hvb_sp i).1).2).1, (Finset.mem_erase.mp (hvb_sp i).1).1⟩,
    vc_ne := fun i => ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (hvc_sp i).1).2).1, (Finset.mem_erase.mp (hvc_sp i).1).1⟩,
    va_inj := fun _ _ h => ea.injective (Subtype.ext h),
    vb_inj := hvb_inj, vc_inj := hvc_inj,
    va_surj := fun x hx h1 h2 => ⟨ea.symm ⟨x, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, (SimpleGraph.mem_neighborFinset G _ _).mpr hx⟩⟩⟩,
      congrArg Subtype.val (ea.apply_symm_apply _)⟩,
    vb_surj := fun x hx h1 h2 => triShell_fin12_surj vb (triShell_extN_card hG hbc hab.symm (G.ne_of_adj hca)) (fun i => (hvb_sp i).1) hvb_inj x
      (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, (SimpleGraph.mem_neighborFinset G _ _).mpr hx⟩⟩),
    vc_surj := fun x hx h1 h2 => triShell_fin12_surj vc (triShell_extN_card hG hca hbc.symm (G.ne_of_adj hab)) (fun i => (hvc_sp i).1) hvc_inj x
      (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, (SimpleGraph.mem_neighborFinset G _ _).mpr hx⟩⟩),
    ab_adj := fun i => (hvb_sp i).2,
    bc_adj := fun i => (hvc_sp i).2,
    ca_adj := fun i => by
      change G.Adj (vc i) (ea (ea.symm ⟨piV i, (hpi_sp i).1⟩)).1
      simpa using (hpi_sp i).2,
    αa_invol := ha1, αb_invol := hb1, αc_invol := hc1,
    αa_fpf := ha2, αb_fpf := hb2, αc_fpf := hc2,
    αa_adj := ha3, αb_adj := hb3, αc_adj := hc3 }⟩

private lemma prismGraph_tri_mate_mem :
    ∀ r ∈ ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))), ∀ u ∈ r,
      (⟨(u.val + 3) % 6, by omega⟩ : Fin 6) ∉ r ∧
      prismGraph.Adj u ⟨(u.val + 3) % 6, by omega⟩ := by decide

private lemma prismGraph_tri_mate_spec (u₁ u₂ u₃ w₁ : Fin 6)
    (hR : ({u₁, u₂, u₃} : Finset (Fin 6)) = {0, 1, 2} ∨
          ({u₁, u₂, u₃} : Finset (Fin 6)) = {3, 4, 5})
    (hw₁ : w₁ ∉ ({u₁, u₂, u₃} : Finset (Fin 6))) (hadj : prismGraph.Adj u₁ w₁) :
    let m : Fin 6 → Fin 6 := fun x => ⟨(x.val + 3) % 6, by omega⟩
    w₁ = m u₁ ∧
    m u₂ ∉ ({u₁, u₂, u₃} : Finset (Fin 6)) ∧
    m u₃ ∉ ({u₁, u₂, u₃} : Finset (Fin 6)) ∧
    prismGraph.Adj u₂ (m u₂) ∧ prismGraph.Adj u₃ (m u₃) ∧
    prismGraph.Adj (m u₁) (m u₂) ∧ prismGraph.Adj (m u₂) (m u₃) ∧ prismGraph.Adj (m u₃) (m u₁) ∧
    (Finset.univ : Finset (Fin 6)) = {u₁, u₂, u₃, m u₁, m u₂, m u₃} := by
  intro m
  have hmem : ∀ R ∈ ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))), ∀ x ∈ R,
      m x ∉ R ∧ prismGraph.Adj x (m x) ∧
      (∀ y : Fin 6, y ∉ R → prismGraph.Adj x y → y = m x) ∧
      (∀ y ∈ R, y ≠ x → prismGraph.Adj (m x) (m y)) := by decide
  have hRm : ({u₁, u₂, u₃} : Finset (Fin 6)) ∈ ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))) := by
    simp [hR]
  have h1 := hmem _ hRm u₁ (by simp)
  have h2 := hmem _ hRm u₂ (by simp)
  have h3 := hmem _ hRm u₃ (by simp)
  have hcard : ({u₁, u₂, u₃} : Finset (Fin 6)).card = 3 := by
    rcases hR with h | h <;> rw [h] <;> decide
  have hne12 : u₁ ≠ u₂ := fun h => by subst h; have hs : ({u₁, u₁, u₃} : Finset (Fin 6)) = {u₁, u₃} := by ext q; simp
                                      rw [hs] at hcard; have := card_pair_le_two u₁ u₃; omega
  have hne23 : u₂ ≠ u₃ := fun h => by subst h; have hs : ({u₁, u₂, u₂} : Finset (Fin 6)) = {u₁, u₂} := by ext q; simp
                                      rw [hs] at hcard; have := card_pair_le_two u₁ u₂; omega
  have hne31 : u₃ ≠ u₁ := fun h => by subst h; have hs : ({u₃, u₂, u₃} : Finset (Fin 6)) = {u₃, u₂} := by ext q; simp; tauto
                                      rw [hs] at hcard; have := card_pair_le_two u₃ u₂; omega
  refine ⟨h1.2.2.1 w₁ hw₁ hadj, h2.1, h3.1, h2.2.1, h3.2.1,
    h1.2.2.2 u₂ (by simp) hne12.symm, h2.2.2.2 u₃ (by simp) hne23.symm,
    h3.2.2.2 u₁ (by simp) hne31.symm, ?_⟩
  ext z
  have hm_cov : ∀ R ∈ ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))), ∀ q : Fin 6,
      q ∈ R ∨ m q ∈ R := by decide
  have hm_inv : ∀ q : Fin 6, m (m q) = q := by decide
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases hm_cov _ hRm z with hz | hmz
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz; tauto
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmz
    rcases hmz with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hm_inv z, h]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hm_inv z, h])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [← hm_inv z, h])))))

private lemma triPrismCount_eq_F_card (hG : IsConway99 G) {T : Finset V} {a b c : V}
    (S : TriShell G a b c) (hT_eq : T = {a, b, c}) (hc3 : T.card = 3)
    (hcl : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v) :
    triPrismCount G T = S.F.card := by
  classical
  refine (Finset.card_bij (fun i _ => ({a, b, c, S.va i, S.vb i, S.vc i} : Finset V)) ?_ ?_ ?_).symm
  · intro i hi
    have hpi : S.π i = i := (Finset.mem_filter.mp hi).2
    have ht := S.qAB_triMates hG i
    have hy2 : (S.qAB hG i).rot.rot.y₀ hG = S.vc i :=
      (triMate_eq_of_adj hG.srg (S.ab_adj i).symm (S.bc_adj i) (by simpa [hpi] using (S.ca_adj i).symm)).symm
    have hKp := ((S.qAB hG i).prisms_filter_eq hG).2.1.mpr (ht.2.2.2.1.mpr hpi)
    rw [ht.1, hy2] at hKp
    dsimp only [TriShell.qAB] at hKp
    exact Finset.mem_filter.mpr ⟨hKp, fun z hz => by rw [hT_eq] at hz; simp at hz ⊢; tauto⟩
  · intro i _ j _ hEq
    have hm : S.va i ∈ ({a, b, c, S.va j, S.vb j, S.vc j} : Finset V) := by rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h | h
    · exact ((S.va_nadj_bc hG i).2.2 h).elim
    · exact ((S.va_ne i).1 h).elim
    · exact ((S.va_ne i).2 h).elim
    · exact S.va_inj h
    · exact (S.va_ne_vb hG i j h).elim
    · exact (S.rot.rot.va_ne_vb hG j (S.π.symm i) (by simpa [TriShell.rot] using h.symm)).elim
  · intro K hK
    obtain ⟨hKp, hTK⟩ := Finset.mem_filter.mp hK
    obtain ⟨e⟩ := (Finset.mem_filter.mp hKp).2
    obtain ⟨R, hR⟩ := exists_preimage_subset e hTK
    have hRm : R ∈ ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))) := by
      rw [← card_prismGraph_tri, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (card_image_sub e R).symm.trans (hR ▸ hc3),
        fun u hu v hv huv => e.map_rel_iff.mp (hcl _ (hR ▸ Finset.mem_image_of_mem _ hu) _
          (hR ▸ Finset.mem_image_of_mem _ hv) (fun h => huv (e.injective (Subtype.ext h))))⟩
    have ha_k : a ∈ K := hTK (by rw [hT_eq]; simp)
    let ia := e.symm ⟨a, ha_k⟩
    let ib := e.symm ⟨b, hTK (by rw [hT_eq]; simp)⟩
    let ic := e.symm ⟨c, hTK (by rw [hT_eq]; simp)⟩
    have hpre : ∀ (x : V) (hx : x ∈ K), x ∈ T → e.symm ⟨x, hx⟩ ∈ R := by
      intro x hx hxT
      obtain ⟨q, hq, hqx⟩ := Finset.mem_image.mp (hR ▸ hxT)
      have hev : (e (e.symm ⟨x, hx⟩)).1 = x := congrArg (fun p => p.1) (e.apply_symm_apply ⟨x, hx⟩)
      rwa [e.injective (Subtype.ext (hqx.trans hev.symm))] at hq
    have hia_R : ia ∈ R := hpre a ha_k (by rw [hT_eq]; simp)
    have htri_r : R = {ia, ib, ic} := by
      have hsub : ({ia, ib, ic} : Finset (Fin 6)) ⊆ R := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · exact hia_R
        · exact hpre b _ (by rw [hT_eq]; simp)
        · exact hpre c _ (by rw [hT_eq]; simp)
      have hR3 : R.card = 3 := (card_image_sub e R).symm.trans (hR ▸ hc3)
      have hne_bc : ib ≠ ic := fun h => G.ne_of_adj S.hbc (by have := congrArg (fun q => (e q).1) h; simpa [ib, ic] using this)
      have hne_ab : ia ≠ ib := fun h => G.ne_of_adj S.hab (by have := congrArg (fun q => (e q).1) h; simpa [ia, ib] using this)
      have hne_ac : ia ≠ ic := fun h => G.ne_of_adj S.hca.symm (by have := congrArg (fun q => (e q).1) h; simpa [ia, ic] using this)
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [hR3, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · exact Finset.notMem_singleton.mpr hne_bc
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_ab, hne_ac⟩)).symm
    have hR_or : ({ia, ib, ic} : Finset (Fin 6)) = {0, 1, 2} ∨ ({ia, ib, ic} : Finset (Fin 6)) = {3, 4, 5} := by
      rw [htri_r] at hRm; simpa using hRm
    let m : Fin 6 → Fin 6 := fun x => ⟨(x.val + 3) % 6, by omega⟩
    let w₁ := m ia; let w₂ := m ib; let w₃ := m ic
    have h1m : w₁ ∉ ({ia, ib, ic} : Finset (Fin 6)) ∧ prismGraph.Adj ia w₁ := by
      have h := prismGraph_tri_mate_mem R hRm ia hia_R
      rwa [htri_r] at h
    have hia_v : (e ia).1 = a := congrArg (fun p => p.1) (e.apply_symm_apply ⟨a, ha_k⟩)
    have hib_v : (e ib).1 = b := congrArg (fun p => p.1) (e.apply_symm_apply ⟨b, hTK (by rw [hT_eq]; simp)⟩)
    have hic_v : (e ic).1 = c := congrArg (fun p => p.1) (e.apply_symm_apply ⟨c, hTK (by rw [hT_eq]; simp)⟩)
    obtain ⟨_, hw2R, hw3R, hbw2, hcw3, h12, h23, h31, huniv6⟩ :=
      prismGraph_tri_mate_spec ia ib ic w₁ hR_or h1m.1 h1m.2
    have hnw1 : (e w₁).1 ≠ b ∧ (e w₁).1 ≠ c := by
      constructor <;> intro h <;> apply h1m.1
      · have he : w₁ = ib := e.injective (Subtype.ext (h.trans hib_v.symm)); rw [he]; simp
      · have he : w₁ = ic := e.injective (Subtype.ext (h.trans hic_v.symm)); rw [he]; simp
    obtain ⟨i, hi⟩ := S.va_surj (e w₁).1 (by rw [← hia_v]; exact e.map_rel_iff.mpr h1m.2) hnw1.1 hnw1.2
    have hev2 : (e w₂).1 = S.vb i := by
      have hnw : (e w₂).1 ≠ c ∧ (e w₂).1 ≠ a := by
        constructor <;> intro h <;> apply hw2R
        · have he : w₂ = ic := e.injective (Subtype.ext (h.trans hic_v.symm)); change w₂ ∈ _; rw [he]; simp
        · have he : w₂ = ia := e.injective (Subtype.ext (h.trans hia_v.symm)); change w₂ ∈ _; rw [he]; simp
      obtain ⟨j, hj⟩ := S.vb_surj (e w₂).1 (by rw [← hib_v]; exact e.map_rel_iff.mpr hbw2) hnw.1 hnw.2
      have hji : j = i := (S.ab_adj_iff hG i j).mp (by rw [hi, hj]; exact e.map_rel_iff.mpr h12)
      rw [← hj, hji]
    have hev3 : (e w₃).1 = S.vc i := by
      have hnw : (e w₃).1 ≠ a ∧ (e w₃).1 ≠ b := by
        constructor <;> intro h <;> apply hw3R
        · have he : w₃ = ia := e.injective (Subtype.ext (h.trans hia_v.symm)); change w₃ ∈ _; rw [he]; simp
        · have he : w₃ = ib := e.injective (Subtype.ext (h.trans hib_v.symm)); change w₃ ∈ _; rw [he]; simp
      obtain ⟨j, hj⟩ := S.vc_surj (e w₃).1 (by simpa [ic] using e.map_rel_iff.mpr hcw3) hnw.1 hnw.2
      have hji : j = i := (S.rot.ab_adj_iff hG i j).mp
        (show G.Adj (S.vb i) (S.vc j) by rw [← hev2, hj]; exact e.map_rel_iff.mpr h23)
      rw [← hj, hji]
    have hpi : S.π i = i := by
      have hadj : G.Adj (S.vc i) (S.va i) := by rw [← hev3, hi]; exact e.map_rel_iff.mpr h31
      have h' := (S.rot.rot.ab_adj_iff hG i (S.π.symm i)).mp (by simpa [TriShell.rot] using hadj)
      have h'' := congrArg S.π h'; simpa using h''.symm
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi⟩, ?_⟩
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ha_k
      · exact hTK (by rw [hT_eq]; simp)
      · exact hTK (by rw [hT_eq]; simp)
      · rw [hi]; exact (e w₁).2
      · rw [← hev2]; exact (e w₂).2
      · rw [← hev3]; exact (e w₃).2
    · intro hz
      have hm : e.symm ⟨z, hz⟩ ∈ (Finset.univ : Finset (Fin 6)) := Finset.mem_univ _
      rw [huniv6] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h
      · left; have := congrArg (fun q => (e q).1) h; simpa [ia] using this
      · right; left; have := congrArg (fun q => (e q).1) h; simpa [ib] using this
      · right; right; left; have := congrArg (fun q => (e q).1) h; simpa [ic] using this
      · right; right; right; left; rw [hi]; have := congrArg (fun q => (e q).1) h; simpa [w₁, m] using this
      · right; right; right; right; left; rw [← hev2]; have := congrArg (fun q => (e q).1) h; simpa [w₂, m] using this
      · right; right; right; right; right; rw [← hev3]; have := congrArg (fun q => (e q).1) h; simpa [w₃, m] using this

private lemma two_mul_triL23Count_le_triPrismCount (hG : IsConway99 G) {T : Finset V}
    (hc3 : T.card = 3) (hcl : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v) :
    2 * triL23Count G T ≤ triPrismCount G T := by
  classical
  let Pof : Finset V → Finset (Finset V) := fun M => (prismFinset G).filter fun K => T ⊆ K ∧ K ⊆ M
  have h2r : ∀ R₀ : Finset (Fin 3 × Fin 3),
      ((∃ r : Fin 3, R₀ = {(r, 0), (r, 1), (r, 2)}) ∨ (∃ c : Fin 3, R₀ = {(0, c), (1, c), (2, c)})) →
      (Finset.univ.filter fun K₀ : Finset (Fin 3 × Fin 3) =>
        R₀ ⊆ Finset.univ \ K₀ ∧ (K₀.card = 3 ∧ ∀ u ∈ K₀, ∀ v ∈ K₀, u ≠ v → rook3.Adj u v)).card = 2 := by
    rintro R₀ (⟨r, rfl⟩ | ⟨c, rfl⟩)
    · let p : Fin 2 → Finset (Fin 3 × Fin 3) := fun k =>
        match r.val, k.val with
        | 0, 0 => {(1,0),(1,1),(1,2)} | 0, _ => {(2,0),(2,1),(2,2)}
        | 1, 0 => {(0,0),(0,1),(0,2)} | 1, _ => {(2,0),(2,1),(2,2)}
        | _, 0 => {(0,0),(0,1),(0,2)} | _, _ => {(1,0),(1,1),(1,2)}
      have heq : (Finset.univ.filter fun K₀ : Finset (Fin 3 × Fin 3) =>
          {(r,0),(r,1),(r,2)} ⊆ Finset.univ \ K₀ ∧
          (K₀.card = 3 ∧ ∀ u ∈ K₀, ∀ v ∈ K₀, u ≠ v → rook3.Adj u v)) = {p 0, p 1} := by
        ext K₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rook3_tri_iff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hd, ⟨r', rfl⟩ | ⟨c', rfl⟩⟩
          · fin_cases r <;> fin_cases r' <;> simp_all [p]
          · exfalso
            have hm0 : (r, c') ∈ ({(r, 0), (r, 1), (r, 2)} : Finset (Fin 3 × Fin 3)) := by
              fin_cases c' <;> simp
            have := hd hm0
            fin_cases r <;> fin_cases c' <;> simp at this
        · rintro (rfl | rfl) <;> fin_cases r <;> decide
      rw [heq, Finset.card_pair (by fin_cases r <;> decide)]
    · let p : Fin 2 → Finset (Fin 3 × Fin 3) := fun k =>
        match c.val, k.val with
        | 0, 0 => {(0,1),(1,1),(2,1)} | 0, _ => {(0,2),(1,2),(2,2)}
        | 1, 0 => {(0,0),(1,0),(2,0)} | 1, _ => {(0,2),(1,2),(2,2)}
        | _, 0 => {(0,0),(1,0),(2,0)} | _, _ => {(0,1),(1,1),(2,1)}
      have heq : (Finset.univ.filter fun K₀ : Finset (Fin 3 × Fin 3) =>
          {(0,c),(1,c),(2,c)} ⊆ Finset.univ \ K₀ ∧
          (K₀.card = 3 ∧ ∀ u ∈ K₀, ∀ v ∈ K₀, u ≠ v → rook3.Adj u v)) = {p 0, p 1} := by
        ext K₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rook3_tri_iff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hd, ⟨r', rfl⟩ | ⟨c', rfl⟩⟩
          · exfalso
            have hm0 : (r', c) ∈ ({(0, c), (1, c), (2, c)} : Finset (Fin 3 × Fin 3)) := by
              fin_cases r' <;> simp
            have := hd hm0
            fin_cases c <;> fin_cases r' <;> simp at this
          · fin_cases c <;> fin_cases c' <;> simp_all [p]
        · rintro (rfl | rfl) <;> fin_cases c <;> decide
      rw [heq, Finset.card_pair (by fin_cases c <;> decide)]
  have hcard2 : ∀ M ∈ (l23Finset G).filter (fun M => T ⊆ M), (Pof M).card = 2 := by
    intro M hM
    obtain ⟨hML', hTM⟩ := Finset.mem_filter.mp hM
    obtain ⟨e⟩ := inducedL23_iso_rook3 (Finset.mem_filter.mp hML').2
    obtain ⟨R, hR⟩ := exists_preimage_subset e hTM
    have hR_tri := (rook3_tri_iff R).mp
      ⟨(card_image_sub e R).symm.trans (hR ▸ hc3),
       fun u hu v hv huv => e.map_rel_iff.mp (hcl _ (hR ▸ Finset.mem_image_of_mem _ hu) _
         (hR ▸ Finset.mem_image_of_mem _ hv) (fun h => huv (e.injective (Subtype.ext h))))⟩
    rw [← h2r R hR_tri]
    refine (Finset.card_bij (fun K₀ _ => (Finset.univ \ K₀).image fun j => (e j).1) ?_ ?_ ?_).symm
    · intro K₀ hK₀
      obtain ⟨hRK, hKt⟩ := (Finset.mem_filter.mp hK₀).2
      obtain ⟨ψ⟩ := (rook3_prism_iff (Finset.univ \ K₀)).mpr
        (by simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ K₀)] using hKt)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ψ.trans (induceImageIso e _)⟩⟩,
        hR ▸ Finset.image_subset_image hRK,
        fun w hw => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw; exact (e j).2⟩
    · intro K₁ _ K₂ _ hEq
      ext p
      have hm : (e p).1 ∈ (Finset.univ \ K₁).image (fun j => (e j).1) ↔
          (e p).1 ∈ (Finset.univ \ K₂).image (fun j => (e j).1) := by rw [hEq]
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and] at hm
      constructor <;> intro hp <;> by_contra hp'
      · obtain ⟨q, hq, heq⟩ := hm.mpr ⟨p, hp', rfl⟩
        exact hq (e.injective (Subtype.ext heq) ▸ hp)
      · obtain ⟨q, hq, heq⟩ := hm.mp ⟨p, hp', rfl⟩
        exact hq (e.injective (Subtype.ext heq) ▸ hp)
    · intro K hK
      obtain ⟨hKp, hTK, hKM⟩ := Finset.mem_filter.mp hK
      obtain ⟨U, rfl⟩ := exists_preimage_subset e hKM
      obtain ⟨ψ⟩ := (Finset.mem_filter.mp hKp).2
      refine ⟨Finset.univ \ U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
        (rook3_prism_iff U).mp ⟨ψ.trans (induceImageIso e U).symm⟩⟩,
        by rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ U)]⟩
      rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ U)]
      intro p hp
      obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp (hTK (hR ▸ Finset.mem_image_of_mem _ hp))
      rwa [e.injective (Subtype.ext heq)] at hq
  have hpw : (((l23Finset G).filter fun M => T ⊆ M : Finset (Finset V)) : Set _).PairwiseDisjoint Pof := by
    intro M₁ h1 M₂ h2 hne
    refine Finset.disjoint_left.mpr fun K hK1 hK2 => hne ?_
    obtain ⟨hKp, _, hKM1⟩ := Finset.mem_filter.mp hK1
    obtain ⟨_, _, hKM2⟩ := Finset.mem_filter.mp hK2
    obtain ⟨eK⟩ := (Finset.mem_filter.mp hKp).2
    have hK6 : K.card = 6 := by have := Fintype.card_congr eK.toEquiv; simpa using this.symm
    by_contra h
    have hge6 : 6 ≤ (M₁ ∩ M₂).card := hK6 ▸ Finset.card_le_card (Finset.subset_inter hKM1 hKM2)
    rcases inducedL23_inter_law hG.srg
      (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 h with hc | hc | ⟨hc, _⟩ <;> omega
  have hle : (((l23Finset G).filter fun M => T ⊆ M).biUnion Pof).card ≤
      ((prismFinset G).filter fun K => T ⊆ K).card :=
    Finset.card_le_card (Finset.biUnion_subset.mpr fun M _ =>
      fun K (hK : K ∈ Pof M) => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hK).1, (Finset.mem_filter.mp hK).2.1⟩)
  rw [Finset.card_biUnion hpw, Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul,
    mul_comm] at hle
  exact hle

private lemma c4Frame_nonadj_common_card (hG : IsConway99 G) (C : C4Frame G) {y v : V}
    (hy : y ∈ C.verts) (hv : v ∈ C.verts) (hne : y ≠ v) (hna : ¬ G.Adj y v) :
    (G.neighborFinset y ∩ G.neighborFinset v ∩ C.verts).card = 2 := by
  have hmk : ∀ {a b c d : V}, a ≠ c → b ≠ d → ¬ G.Adj a c →
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      b ∈ C.verts → d ∈ C.verts →
      (G.neighborFinset a ∩ G.neighborFinset c ∩ C.verts).card = 2 := by
    intro a b c d hac hbd hnac hab hbc hcd hda hbC hdC
    refine le_antisymm ((Finset.card_le_card Finset.inter_subset_left).trans (hG.srg.nonadj_common hac hnac).le) ?_
    exact (Finset.card_pair hbd).symm.le.trans (Finset.card_le_card fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [SimpleGraph.mem_neighborFinset, hab, hbc.symm, hcd, hda.symm, hbC, hdC])
  simp only [C4Frame.verts, Finset.mem_insert, Finset.mem_singleton] at hy hv
  have hx0 : C.x₀ ∈ C.verts := by simp [C4Frame.verts]
  have hx1 : C.x₁ ∈ C.verts := by simp [C4Frame.verts]
  have hx2 : C.x₂ ∈ C.verts := by simp [C4Frame.verts]
  have hx3 : C.x₃ ∈ C.verts := by simp [C4Frame.verts]
  rcases hy with rfl | rfl | rfl | rfl <;> rcases hv with h | h | h | h
  · exact (hne h.symm).elim
  · exact (hna (h ▸ C.h01)).elim
  · exact h ▸ hmk C.h02 C.h13 C.hn02 C.h01 C.h12 C.h23 C.h30 hx1 hx3
  · exact (hna (h ▸ C.h30.symm)).elim
  · exact (hna (h ▸ C.h01.symm)).elim
  · exact (hne h.symm).elim
  · exact (hna (h ▸ C.h12)).elim
  · exact h ▸ hmk C.h13 C.h02.symm C.hn13 C.h12 C.h23 C.h30 C.h01 hx2 hx0
  · exact h ▸ hmk C.h02.symm C.h13.symm (fun k => C.hn02 k.symm) C.h23 C.h30 C.h01 C.h12 hx3 hx1
  · exact (hna (h ▸ C.h12.symm)).elim
  · exact (hne h.symm).elim
  · exact (hna (h ▸ C.h23)).elim
  · exact (hna (h ▸ C.h30)).elim
  · exact h ▸ hmk C.h13.symm C.h02 (fun k => C.hn13 k.symm) C.h30 C.h01 C.h12 C.h23 hx0 hx2
  · exact (hna (h ▸ C.h23.symm)).elim
  · exact (hne h.symm).elim

private lemma triC4_touching_split (hG : IsConway99 G) {T : Finset V} {a b c : V}
    (S : TriShell G a b c) (hT_eq : T = {a, b, c}) (hc3 : T.card = 3)
    (P : Finset V → Prop) [DecidablePred P] :
    (((c4Finset G).filter P).filter fun Q => (T ∩ Q).card = 2).card =
      (Finset.univ.filter fun i : Fin 12 => P (S.qAB hG i).verts).card +
      (Finset.univ.filter fun i : Fin 12 => P (S.rot.qAB hG i).verts).card +
      (Finset.univ.filter fun i : Fin 12 => P (S.rot.rot.qAB hG i).verts).card := by
  classical
  let qMap : Fin 3 × Fin 12 → Finset V := fun s => match s.1.val with
    | 0 => (S.qAB hG s.2).verts
    | 1 => (S.rot.qAB hG s.2).verts
    | _ => (S.rot.rot.qAB hG s.2).verts
  have hQ_all : ∀ Q ∈ c4Finset G, (T ∩ Q).card = 2 ↔ ∃ s : Fin 3 × Fin 12, Q = qMap s := by
    intro Q hQ
    constructor
    · intro h2
      obtain ⟨u, v, huv, hi⟩ := Finset.card_eq_two.mp h2
      have huT : u ∈ T := (Finset.mem_inter.mp (by rw [hi]; simp : u ∈ T ∩ Q)).1
      have hvT : v ∈ T := (Finset.mem_inter.mp (by rw [hi]; simp : v ∈ T ∩ Q)).1
      have huQ : u ∈ Q := (Finset.mem_inter.mp (by rw [hi]; simp : u ∈ T ∩ Q)).2
      have hvQ : v ∈ Q := (Finset.mem_inter.mp (by rw [hi]; simp : v ∈ T ∩ Q)).2
      have hfind : ∀ {x y z : V} (R : TriShell G x y z), ({x, y, z} : Finset V) = T →
          x ∈ Q → y ∈ Q → ∃ i : Fin 12, Q = (R.qAB hG i).verts := by
        intro x y z R hRT hxQ hyQ
        obtain ⟨h4, hreg⟩ := (Finset.mem_filter.mp hQ).2
        have hnbx : y ∈ G.neighborFinset x ∩ Q :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr R.hab, hyQ⟩
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hnbx, hreg x hxQ] :
          ((G.neighborFinset x ∩ Q).erase y).card = 1)
        have hwm : w ∈ (G.neighborFinset x ∩ Q).erase y := by rw [hw]; simp
        have hwy : w ≠ y := (Finset.mem_erase.mp hwm).1
        have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hwm).2).1
        have hwQ : w ∈ Q := (Finset.mem_inter.mp (Finset.mem_erase.mp hwm).2).2
        have hwz : w ≠ z := fun h => by
          subst h
          have hsub3 : ({x, y, w} : Finset V) ⊆ T ∩ Q := fun p hp =>
            Finset.mem_inter.mpr ⟨hRT ▸ hp, by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption⟩
          have hle := Finset.card_le_card hsub3
          rw [hRT, hc3, h2] at hle; omega
        obtain ⟨i, hi_eq⟩ := R.va_surj w hxw hwy hwz
        have hviQ : R.va i ∈ Q := hi_eq.symm ▸ hwQ
        obtain ⟨C, rfl⟩ := exists_c4Frame_of_mem hQ
        have hna : ¬ G.Adj y (R.va i) := fun h => (R.va_nadj_bc hG i).1 h.symm
        have hne_yv : y ≠ R.va i := (R.va_ne i).1.symm
        have hcnQ := c4Frame_nonadj_common_card hG C hyQ hviQ hne_yv hna
        have heq_cn : G.neighborFinset y ∩ G.neighborFinset (R.va i) ∩ C.verts =
            G.neighborFinset y ∩ G.neighborFinset (R.va i) :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [hcnQ, hG.srg.nonadj_common hne_yv hna])
        have hvbiQ : R.vb i ∈ C.verts := (Finset.mem_inter.mp (heq_cn.symm ▸
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (R.vb_adj i),
            (SimpleGraph.mem_neighborFinset G _ _).mpr (R.ab_adj i)⟩)).2
        have hsub4 : (R.qAB hG i).verts ⊆ C.verts := fun p hp => by
          simp only [TriShell.qAB, C4Frame.verts, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> assumption
        have hc4' : (R.qAB hG i).verts.card = 4 := (Finset.mem_filter.mp (R.qAB_mem_c4 hG i)).2.1
        exact ⟨i, (Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm⟩
      have hT1 : ({b, c, a} : Finset V) = T := by rw [hT_eq]; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hT2 : ({c, a, b} : Finset V) = T := by rw [hT_eq]; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hT_eq] at huT hvT; simp only [Finset.mem_insert, Finset.mem_singleton] at huT hvT
      rcases huT with rfl | rfl | rfl <;> rcases hvT with rfl | rfl | rfl
      · exact (huv rfl).elim
      · obtain ⟨i, hi'⟩ := hfind S hT_eq.symm huQ hvQ; exact ⟨(0, i), hi'⟩
      · obtain ⟨i, hi'⟩ := hfind S.rot.rot hT2 hvQ huQ; exact ⟨(2, i), hi'⟩
      · obtain ⟨i, hi'⟩ := hfind S hT_eq.symm hvQ huQ; exact ⟨(0, i), hi'⟩
      · exact (huv rfl).elim
      · obtain ⟨i, hi'⟩ := hfind S.rot hT1 huQ hvQ; exact ⟨(1, i), hi'⟩
      · obtain ⟨i, hi'⟩ := hfind S.rot.rot hT2 huQ hvQ; exact ⟨(2, i), hi'⟩
      · obtain ⟨i, hi'⟩ := hfind S.rot hT1 hvQ huQ; exact ⟨(1, i), hi'⟩
      · exact (huv rfl).elim
    · rintro ⟨⟨k, i⟩, rfl⟩
      have htouch : ∀ {x y z : V} (R : TriShell G x y z), ({x, y, z} : Finset V) = T →
          (T ∩ (R.qAB hG i).verts).card = 2 := by
        intro x y z R hRT
        have hi_eq : T ∩ (R.qAB hG i).verts = {x, y} := by
          rw [← hRT]; ext p; simp only [TriShell.qAB, C4Frame.verts, Finset.mem_inter,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, h1 | h2 | h3 | h4⟩
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact (G.ne_of_adj R.hca h1).elim
            · exact (G.ne_of_adj R.hbc.symm h2).elim
            · exact ((R.vb_ne i).1 h3.symm).elim
            · exact ((R.va_ne i).2 h4.symm).elim
          · rintro (rfl | rfl) <;> simp
        rw [hi_eq, Finset.card_pair (G.ne_of_adj R.hab)]
      fin_cases k
      · exact htouch S hT_eq.symm
      · exact htouch S.rot (by rw [hT_eq]; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      · exact htouch S.rot.rot (by rw [hT_eq]; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hqMap_inj : Function.Injective qMap := by
    have hkey : ∀ {x y z : V} (R : TriShell G x y z) (i : Fin 12),
        R.va i ∈ (R.qAB hG i).verts ∧ z ∉ (R.qAB hG i).verts := fun R i => by
      simp only [TriShell.qAB, C4Frame.verts, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by simp, G.ne_of_adj R.hca, G.ne_of_adj R.hbc.symm, (R.vb_ne i).1.symm, (R.va_ne i).2.symm⟩
    have hsame : ∀ {x y z : V} (R : TriShell G x y z) {i j : Fin 12},
        (R.qAB hG i).verts = (R.qAB hG j).verts → i = j := by
      intro x y z R i j hEq
      have hm : R.va i ∈ (R.qAB hG j).verts := hEq ▸ (hkey R i).1
      simp only [TriShell.qAB, C4Frame.verts, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h
      · exact ((R.va_nadj_bc hG i).2.2 h).elim
      · exact ((R.va_ne i).1 h).elim
      · exact (R.va_ne_vb hG i j h).elim
      · exact R.va_inj h
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hEq
    fin_cases k₁ <;> fin_cases k₂ <;> simp only [qMap] at hEq
    · exact Prod.ext rfl (hsame S hEq)
    · exfalso; exact (hkey S i₁).2 (hEq ▸ by simp [TriShell.qAB, C4Frame.verts, TriShell.rot])
    · exfalso; exact (hkey S i₁).2 (hEq ▸ by simp [TriShell.qAB, C4Frame.verts, TriShell.rot])
    · exfalso; exact (hkey S.rot i₁).2 (hEq ▸ by simp [TriShell.qAB, C4Frame.verts])
    · exact Prod.ext rfl (hsame S.rot hEq)
    · exfalso; exact (hkey S.rot i₁).2 (hEq ▸ by simp [TriShell.qAB, C4Frame.verts, TriShell.rot])
    · exfalso; exact (hkey S.rot.rot i₁).2 (hEq ▸ by simp [TriShell.qAB, C4Frame.verts])
    · exfalso; exact (hkey S.rot.rot i₁).2 (hEq ▸ by simp [TriShell.qAB, C4Frame.verts, TriShell.rot])
    · exact Prod.ext rfl (hsame S.rot.rot hEq)
  have hbij : (((c4Finset G).filter P).filter fun Q => (T ∩ Q).card = 2).card =
      ((Finset.univ : Finset (Fin 3 × Fin 12)).filter fun s => P (qMap s)).card := by
    refine (Finset.card_bij (fun s _ => qMap s) ?_ (fun _ _ _ _ h => hqMap_inj h) ?_).symm
    · intro s hs
      have hQc4 : qMap s ∈ c4Finset G := by
        rcases s with ⟨k, i⟩; fin_cases k
        · exact S.qAB_mem_c4 hG i
        · exact S.rot.qAB_mem_c4 hG i
        · exact S.rot.rot.qAB_mem_c4 hG i
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hQc4, (Finset.mem_filter.mp hs).2⟩,
        (hQ_all _ hQc4).mpr ⟨s, rfl⟩⟩
    · intro Q hQ
      obtain ⟨hQP, h2⟩ := Finset.mem_filter.mp hQ
      obtain ⟨hQc4, hPQ⟩ := Finset.mem_filter.mp hQP
      obtain ⟨s, rfl⟩ := (hQ_all Q hQc4).mp h2
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPQ⟩, rfl⟩
  rw [hbij, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [qMap, Finset.card_filter, Fin.val_zero, Fin.val_one, Fin.val_two, add_assoc]

private lemma shell_cut_nonfull {M g s : ℕ}
    (hgp : g + M ≤ 12) (hs : 2 * g + 2 * s ≤ 3 * M) :
    18 * g + 14 * s ≤ 43 + 18 * M := by
  by_cases hM : M ≤ 4
  · linarith only [hs, hM]
  · linarith only [hgp, hs, hM]

private lemma shell_cut_full {M g q : ℕ}
    (hgp : g + M ≤ 12) (hs : 2 * g + 6 * q ≤ 3 * M)
    (hnot : ¬ (q = 1 ∧ M = 6 ∧ g = 6)) :
    18 * g + 42 * q ≤ 36 + 18 * M := by
  by_cases hq0 : q = 0
  · subst hq0
    by_cases hM : M ≤ 4
    · linarith only [hs, hM]
    · linarith only [hgp, hM]
  · by_cases hq1 : q = 1
    · subst hq1
      by_cases hM5 : M ≤ 4
      · linarith only [hs, hM5]
      · by_cases hM5' : M = 5
        · subst hM5'; omega
        · by_cases hM6 : M = 6
          · subst hM6
            have hg6 : g ≠ 6 := fun h => hnot ⟨rfl, rfl, h⟩
            omega
          · have hM7 : 7 ≤ M := by omega
            linarith only [hgp, hM7]
    · have hM_le : M ≤ 12 := Nat.le_of_add_left_le hgp
      have hq2 : 2 ≤ q := by omega
      clear hq0 hq1 hnot
      interval_cases M <;> omega

private lemma shell_cut_arith {p M g c0 c0a c0b c0c fab fbc fca qa qb qc eab ebc eca : ℕ}
    (hpM : p + M = 12)
    (hg : g = fab + fbc + fca) (hgp : g ≤ p)
    (hc0 : c0 = c0a + c0b + c0c)
    (hc0a : c0a + fab + eab = M) (hc0b : c0b + fbc + ebc = M) (hc0c : c0c + fca + eca = M)
    (ha : 2 * qa + fab + fca ≤ M) (hb : 2 * qb + fbc + fab ≤ M) (hc : 2 * qc + fca + fbc ≤ M)
    (heab1 : eab ≤ 2 * qa) (heab2 : eab ≤ 2 * qb)
    (hebc1 : ebc ≤ 2 * qb) (hebc2 : ebc ≤ 2 * qc)
    (heca1 : eca ≤ 2 * qc) (heca2 : eca ≤ 2 * qa)
    (hnot : ¬ (2 * qa = 2 ∧ 2 * qb = 2 ∧ 2 * qc = 2 ∧ eab = 2 ∧ ebc = 2 ∧ eca = 2)) :
    g ≤ c0 ∧ 11 * g ≤ 3 * p + 7 * c0 := by
  have hs : 2 * g + 2 * (qa + qb + qc) ≤ 3 * M := by linarith only [ha, hb, hc, hg]
  have he : eab + ebc + eca ≤ 2 * (qa + qb + qc) := by linarith only [heab1, hebc1, heca1]
  have hc0_sum : c0 + g + (eab + ebc + eca) = 3 * M := by linarith only [hc0, hc0a, hc0b, hc0c, hg]
  refine ⟨by linarith only [hs, he, hc0_sum], ?_⟩
  have hgpM : g + M ≤ 12 := by linarith only [hpM, hgp]
  have hmain : 18 * g + 7 * (eab + ebc + eca) ≤ 36 + 18 * M := by
    by_cases hfull : eab + ebc + eca = 2 * (qa + qb + qc)
    · have hab_eq : eab = 2 * qa := by linarith only [hfull, heab1, hebc1, heca1]
      have hbc_eq : ebc = 2 * qb := by linarith only [hfull, heab1, hebc1, heca1]
      have hca_eq : eca = 2 * qc := by linarith only [hfull, heab1, hebc1, heca1]
      have hqab : qa = qb := by linarith only [hab_eq, heab2, hbc_eq, hebc2, hca_eq, heca2]
      have hqbc : qb = qc := by linarith only [hab_eq, heab2, hbc_eq, hebc2, hca_eq, heca2]
      have hs' : 2 * g + 6 * qa ≤ 3 * M := by linarith only [hs, hqab, hqbc]
      have hbad : ¬ (qa = 1 ∧ M = 6 ∧ g = 6) := by
        rintro ⟨h1, -, -⟩
        exact hnot ⟨by linarith only [h1], by linarith only [h1, hqab],
          by linarith only [h1, hqab, hqbc], by linarith only [h1, hab_eq],
          by linarith only [h1, hqab, hbc_eq], by linarith only [h1, hqab, hqbc, hca_eq]⟩
      have h := shell_cut_full hgpM hs' hbad
      linarith only [h, hfull, hqab, hqbc]
    · have hlt : eab + ebc + eca + 1 ≤ 2 * (qa + qb + qc) :=
        Nat.succ_le_of_lt (Nat.lt_of_le_of_ne he hfull)
      have h := shell_cut_nonfull hgpM hs
      linarith only [h, hlt]
  linarith only [hmain, hpM, hc0_sum]

private lemma shell_cut_sub {p l g c0 : ℕ}
    (h1 : 2 * l ≤ p) (h2 : g ≤ c0) (h3 : 11 * g ≤ 3 * p + 7 * c0) :
    4 * g ≤ 3 * (p - 2 * l) + 7 * (c0 - g) + 6 * l := by
  omega

/-- **Per-Triangle `S₁₂` Shell Cut (`conway99_triangle_shell_per_triangle_cut`):**
For every triangle `T ∈ trianglesFinset G` of ANY Conway-99 graph `G`:
- `triPrismCount G T ≤ 12` and `triPrismCount G T ≠ 11`;
- `2 * triL23Count G T ≤ triPrismCount G T`;
- `triIsoG8915Count hG T ≤ triC4ClassCount G 0 T`;
- `11 * triIsoG8915Count hG T ≤ 3 * triPrismCount G T + 7 * triC4ClassCount G 0 T`;
- equivalently `4 * g_T ≤ 3 * (p_T - 2 * ℓ_T) + 7 * (c₀(T) - g_T) + 6 * ℓ_T`. -/
theorem conway99_triangle_shell_per_triangle_cut (hG : IsConway99 G) {T : Finset V}
    (hT : T ∈ trianglesFinset G) :
    triPrismCount G T ≤ 12 ∧
    triPrismCount G T ≠ 11 ∧
    2 * triL23Count G T ≤ triPrismCount G T ∧
    triIsoG8915Count hG T ≤ triC4ClassCount G 0 T ∧
    11 * triIsoG8915Count hG T ≤ 3 * triPrismCount G T + 7 * triC4ClassCount G 0 T ∧
    4 * triIsoG8915Count hG T ≤
      3 * (triPrismCount G T - 2 * triL23Count G T) +
      7 * (triC4ClassCount G 0 T - triIsoG8915Count hG T) +
      6 * triL23Count G T := by
  classical
  obtain ⟨hc3, hcl⟩ := (Finset.mem_filter.mp hT).2
  obtain ⟨a, haT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨b, c, hbc_ne, her⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem haT, hc3] : (T.erase a).card = 2)
  have hb_e : b ∈ T.erase a := by rw [her]; simp
  have hc_e : c ∈ T.erase a := by rw [her]; simp
  have hT_eq : T = {a, b, c} := by have := Finset.insert_erase haT; rw [her] at this; exact this.symm
  obtain ⟨S⟩ := exists_triShell hG
    (hcl a haT b (Finset.mem_of_mem_erase hb_e) (Finset.mem_erase.mp hb_e).1.symm)
    (hcl b (Finset.mem_of_mem_erase hb_e) c (Finset.mem_of_mem_erase hc_e) hbc_ne)
    (hcl c (Finset.mem_of_mem_erase hc_e) a haT (Finset.mem_erase.mp hc_e).1)
  have hFN : S.F.card + S.N.card = 12 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 12)))
      (p := fun i => S.π i = i)
    simpa [TriShell.F, TriShell.N] using this
  have hN_ne1 : S.N.card ≠ 1 := by
    intro h1; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have him : i ∈ S.N := by rw [hi]; simp
    have hpi : S.π i ≠ i := (Finset.mem_filter.mp him).2
    have hpim : S.π i ∈ S.N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hpi (S.π.injective h)⟩
    rw [hi, Finset.mem_singleton] at hpim; exact hpi hpim
  have hp_eq : triPrismCount G T = S.F.card := triPrismCount_eq_F_card hG S hT_eq hc3 hcl
  have hl_le : 2 * triL23Count G T ≤ triPrismCount G T :=
    two_mul_triL23Count_le_triPrismCount hG hc3 hcl
  have hcount_split := fun (P : Finset V → Prop) [DecidablePred P] => triC4_touching_split hG S hT_eq hc3 P
  have hc0_eq : triC4ClassCount G 0 T =
      (Finset.univ.filter fun i : Fin 12 => c4PrismCount G (S.qAB hG i).verts = 0).card +
      (Finset.univ.filter fun i : Fin 12 => c4PrismCount G (S.rot.qAB hG i).verts = 0).card +
      (Finset.univ.filter fun i : Fin 12 => c4PrismCount G (S.rot.rot.qAB hG i).verts = 0).card :=
    hcount_split (fun Q => c4PrismCount G Q = 0)
  have hg_arm : ∀ {x y z : V} (R : TriShell G x y z),
      (Finset.univ.filter fun i : Fin 12 => (R.qAB hG i).verts ∈ isoC4Finset hG) = R.fab := by
    intro x y z R; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, TriShell.fab, TriShell.F]
    constructor
    · intro hi
      have hpm := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      rw [R.qAB_prismCount hG i] at hpm
      have hpi : R.π i = i := by
        by_contra h; rw [ite_eq_right h] at hpm
        by_cases h1 : R.αa i = R.αb i <;> simp [h1] at hpm
      have hab : R.αa i = R.αb i := by
        by_contra h; rw [ite_eq_right h] at hpm
        by_cases h1 : R.π i = i <;> simp [h1] at hpm
      exact ⟨hpi, hab, (R.qAB_iso_iff hG hpi hab).mp hi⟩
    · rintro ⟨hpi, hab, hne⟩; exact (R.qAB_iso_iff hG hpi hab).mpr hne
  have hg_eq : triIsoG8915Count hG T = S.fab.card + S.rot.fab.card + S.rot.rot.fab.card := by
    have hf : isoC4Finset hG = (c4Finset G).filter fun Q => Q ∈ isoC4Finset hG := by
      ext Q; simp only [Finset.mem_filter]
      exact ⟨fun hQ => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1, hQ⟩, And.right⟩
    rw [triIsoG8915Count, hf, hcount_split, hg_arm S, hg_arm S.rot, hg_arm S.rot.rot]
  have hd_ab_bc := S.fab_disj_rot hG
  have hd_bc_ca := S.rot.fab_disj_rot hG
  have hd_ca_ab : Disjoint S.rot.rot.fab S.fab := S.rot3_fab ▸ S.rot.rot.fab_disj_rot hG
  have hg_le_p : triIsoG8915Count hG T ≤ S.F.card := by
    have hsub : (S.fab ∪ S.rot.fab) ∪ S.rot.rot.fab ⊆ S.F := Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_ca_ab.symm, hd_bc_ca⟩),
      Finset.card_union_of_disjoint hd_ab_bc] at hle
    omega
  have hsa_le := S.sa_add_fab_le_N hG
  have hsb_le := S.rot.sa_add_fab_le_N hG
  have hsc_le := S.rot.rot.sa_add_fab_le_N hG
  rw [S.rot3_fab] at hsb_le
  rw [S.rot.rot3_fab] at hsc_le
  obtain ⟨qa, hqa⟩ := S.sa_even
  obtain ⟨qb, hqb⟩ := S.rot.sa_even
  obtain ⟨qc, hqc⟩ := S.rot.rot.sa_even
  have hsa'_eq : S.rot.rot.rot.sa.card = S.sa.card := S.rot3_sa_card
  have hc0_0 := S.c0AB_eq hG
  have hc0_1 := S.rot.c0AB_eq hG
  have hc0_2 := S.rot.rot.c0AB_eq hG
  have heab_1 := Finset.card_le_card S.eab_sub.1
  have heab_2 := Finset.card_le_card S.eab_sub.2
  have hebc_1 := Finset.card_le_card S.rot.eab_sub.1
  have hebc_2 := Finset.card_le_card S.rot.eab_sub.2
  have heca_1 := Finset.card_le_card S.rot.rot.eab_sub.1
  have heca_2 : S.rot.rot.eab.card ≤ S.sa.card := hsa'_eq ▸ Finset.card_le_card S.rot.rot.eab_sub.2
  have hnot222 := S.no_triple_two hG
  have hN_rot : S.rot.N = S.N ∧ S.rot.rot.N = S.N := ⟨rfl, rfl⟩
  rw [hN_rot.1] at hsb_le hc0_1
  rw [hN_rot.2] at hsc_le hc0_2
  have hkey := shell_cut_arith
    (hp_eq.symm ▸ hFN) hg_eq (hp_eq.symm ▸ hg_le_p) hc0_eq hc0_0 hc0_1 hc0_2
    (hqa ▸ hsa_le) (hqb ▸ hsb_le) (hqc ▸ hsc_le)
    (hqa ▸ heab_1) (hqb ▸ heab_2) (hqb ▸ hebc_1) (hqc ▸ hebc_2) (hqc ▸ heca_1) (hqa ▸ heca_2)
    (by rwa [hqa, hqb, hqc] at hnot222)
  exact ⟨by linarith only [hp_eq, hFN],
    fun h => hN_ne1 (by linarith only [h, hp_eq, hFN]),
    hl_le, hkey.1, hkey.2, shell_cut_sub hl_le hkey.1 hkey.2⟩

end TriShellGauge

/-! ### Section 4: Unconditional Global Pareto Cut & `#g8[915] ≤ 338` -/

section GlobalParetoCut

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Unconditional Global Prism / `g8[915]` Pareto Cut (`conway99_prism_g8915_pareto_cut`):**
In **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)` (zero symmetry, zero `#L₂(3) = 0`), with
`P = (prismFinset G).card`, `L = (l23Finset G).card`, `G_tot = inducedSubgraphCount G g8915`,
and `G₀ = (isoG8915Finset G).card`:
1. **`39 * P + 8 * G₀ ≤ 29106 + 126 * L`**;
2. **`43 * G₀ + 54 * L ≤ 14553`** and `G₀ ≤ (14553 - 54 * L) / 43`;
3. `G_tot = (g8915Finset G).card`;
4. If `#L₂(3) = 0` (`∀ M : Finset V, ¬ IsInducedL23 G M`), then:
   - `L = 0` and `G₀ = G_tot`;
   - **`39 * P + 8 * G_tot ≤ 29106`**;
   - **`G_tot ≤ 338`** (unconditionally breaking the `346.5` saturation wall);
   - **`P = 693 → G_tot ≤ 259`** (refuting both saturated Wave-37 points). -/
theorem conway99_prism_g8915_pareto_cut (hG : IsConway99 G) :
    let P := (prismFinset G).card
    let L := (l23Finset G).card
    let G0 := (isoG8915Finset G).card
    let Gtot := inducedSubgraphCount G g8915
    Gtot = (g8915Finset G).card ∧
    39 * P + 8 * G0 ≤ 29106 + 126 * L ∧
    43 * G0 + 54 * L ≤ 14553 ∧
    G0 ≤ (14553 - 54 * L) / 43 ∧
    ((∀ M : Finset V, ¬ IsInducedL23 G M) →
      L = 0 ∧ G0 = Gtot ∧
      39 * P + 8 * Gtot ≤ 29106 ∧
      Gtot ≤ 338 ∧
      (P = 693 → Gtot ≤ 259)) := by
  classical
  intro P L G0 Gtot
  have hGtot : Gtot = (g8915Finset G).card := rfl
  obtain ⟨_, _, hsum_c, h3P, hc2_eq, hc2_9L, hP_lb⟩ := conway99_c4_partition_and_prism_counts hG
  obtain ⟨hsum_p, _, hsum_g, hsum_cm, _⟩ := conway99_triangle_edge_c4_double_count hG
  have hsum_cut : ∑ T ∈ trianglesFinset G, 11 * triIsoG8915Count hG T ≤
      ∑ T ∈ trianglesFinset G, (3 * triPrismCount G T + 7 * triC4ClassCount G 0 T) :=
    Finset.sum_le_sum fun T hT => (conway99_triangle_shell_per_triangle_cut hG hT).2.2.2.2.1
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsum_g, hsum_p, hsum_cm 0] at hsum_cut
  have hpareto : 39 * P + 8 * G0 ≤ 29106 + 126 * L := by
    dsimp only [P, L, G0]; linarith only [hsum_cut, hsum_c, h3P, hc2_9L]
  have h43 : 43 * G0 + 54 * L ≤ 14553 := by
    dsimp only [P, L, G0] at hpareto ⊢; linarith only [hpareto, hP_lb]
  have hdiv : G0 ≤ (14553 - 54 * L) / 43 := by omega
  refine ⟨hGtot, hpareto, h43, hdiv, fun hnoL => ?_⟩
  have hL0 : L = 0 := by
    dsimp only [L, l23Finset]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro M hM; exact hnoL M (Finset.mem_filter.mp hM).2
  have hG0_eq : G0 = Gtot := by
    rw [hGtot]; dsimp only [G0]
    omega
  refine ⟨hL0, hG0_eq, by omega, by omega, fun hP => by omega⟩

end GlobalParetoCut

end Graphs.Conway99
