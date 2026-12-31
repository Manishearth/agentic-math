import Graphs.Conway99.L23Order3
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Unique Outer-Vertex Profile `[40, 6, 32, 13]` of `g8[915] = L₂(3) − v` under `#L₂(3) = 0`

Building on `Graphs.Conway99.Basic`, `Graphs.Conway99.L23Structure`, and
`Graphs.Conway99.L23Order3`, this module formalizes the Wave-24 `[A6]` zero-computer theorem
(`c99_wave24_asym/a6_g8_915_proof.py` + `FINDINGS.md`):

**In ANY Conway-99 graph `G = srg(99, 14, 1, 2)` containing NO induced `L₂(3)` subgraph
(`#L₂(3) = 0`) — with ZERO automorphism-group assumption — every induced `H ≅ g8[915] = L₂(3) − v`
satisfies:**
1. **`|N(w) ∩ H| ≤ 2` for every outer vertex `w ∈ V(G) \ H`** (`conway99_g8915_outer_deg_le_two`),
   unconditionally eliminating Profile 2 (`[40, 1, 3, 35, 12]`), and
2. **Exact unique outer-vertex profile `[40, 6, 32, 13]`** across all `91` outer vertices
   (`conway99_g8915_unique_profile`, `conway99_g8915_outer_deg_histogram`), pinning exact
   cardinalities on all `19` valid `#L₂(3) = 0` attachment types:
   - `13` non-neighbors (`S = ∅`),
   - `40` core singletons (`10` each on the `4` degree-`4` vertices `{3, 4, 6, 7}`),
   - `32` rim singletons (`8` each on the `4` degree-`3` vertices `{0, 1, 2, 5}`),
   - `6` rim pairs (`1` each on the `6` pairs of `{0, 1, 2, 5}`), and
   - `0` triples (`0` on all `4` triples of `{0, 1, 2, 5}`).

Proof structure (zero `sorry`, zero `native_decide`, zero floating-point/RREF approximations,
pure elementary `Finset` double-counting, standard axioms only):
1. **Valid extensions (`g8915_valid_ext_cards`, `g8915_attachSet_mem_valid20`,
   `g8915_rim_attach_gives_inducedL23`, `g8915_attachSet_mem_valid19_of_no_l23`):**
   A subset `S ⊆ Fin 8` is a valid Conway-local `1`-vertex extension iff `|S| ≤ 1 ∨ S ⊆ R₄`
   (`20` subsets total); `S = R₄` completes an induced `L₂(3)` subgraph `insert w H`, leaving
   exact `19` valid attachment types under `#L₂(3) = 0`.
2. **Profile dichotomy (`g8915_outer_profile_dichotomy`):**
   The exact degree and codegree equations on `H` force `n({3}) = n({4}) = n({6}) = n({7}) = 10`
   and `n({u, v}) + t_a + t_b = 1` on every pair `{u, v} ⊆ R₄`, forcing `t₀ + t₁ + t₂ + t₅ ≤ 1`.
   By transitivity of `Aut(g8[915])` on the `4` rim triples, either Profile 1 (`[40, 6, 32, 13]`)
   holds, or Profile 2 (`[40, 1, 3, 35, 12]` with unique triple `{0, 1, 2}`) holds after relabeling.
3. **Zero-computer Profile 2 refutation (`g8915_profile2_w0_inner_edge_sum`,
   `g8915_profile2_impossible`):**
   Direct `1`-vertex `λ/μ` sums at `w₀₁₂, w₀₅, w₁₅, w₂₅` and every `x ∈ W₀` yield
   `|N(w₀₁₂) ∩ W₀| = 7`, `w₀₁₂ ≁ w₀₅, w₁₅`, `|N(w₀₅) ∩ W₀| = |N(w₁₅) ∩ W₀| = 4 + z`,
   `|N(w₂₅) ∩ W₀| = 4`, and `∑_{x ∈ W₀} |N(x) ∩ W₀| = 2 + 2 z` where `z = 1_{w₀₅ ~ w₁₅} ∈ {0, 1}`:
   - **Case 2b (`z = 1`):** `w₀₅ ~ w₁₅` share `5 ∈ H ⇒ A ∩ B = ∅` (`|A| = |B| = 5`);
     `w₀₁₂ ≁ w₀₅` share `0` and `w₀₁₂ ≁ w₁₅` share `1 ⇒ |W₀' ∩ A|, |W₀' ∩ B| ≤ 1`,
     forcing `|W₀ \ W₀'| ≥ (5 - 1) + (5 - 1) = 8 > 5 = 12 - 7`, contradiction.
   - **Case 2a (`z = 0`):** `∑_{x ∈ W₀} |N(x) ∩ W₀| = 2`, whereas inside `N(w₀₁₂) ≅ 7 K₂`
     vertices `h 0 ~ h 1` and `h 2 ~ v₂` are already paired, leaving only `3` unpaired outside
     neighbors to match `7` vertices of `W₀'`, forcing at least `7 - 3 = 4` vertices of `W₀'` to
     pair inside `W₀' ⊆ W₀`, contradicting `4 ≤ 2`.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section G8915Defs

/-! ### Section 1: `g8[915] = L₂(3) − v` and Exact `20 / 19` Valid Extensions -/

/-- Canonical embedding of `g8[915] = L₂(3) \ {(0, 0)}` into `Fin 3 × Fin 3`, matching
`a6_g8_915_proof.py`:
- Rim `R₄ = {0, 1, 2, 5}` (`2 K₂`, degree `3` in `g8[915]`),
- Core `C₄ = {3, 4, 6, 7}` (`C₄`, degree `4` in `g8[915]`). -/
def g8915Pt : Fin 8 → Fin 3 × Fin 3
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (1, 0)
  | 3 => (1, 1)
  | 4 => (1, 2)
  | 5 => (2, 0)
  | 6 => (2, 1)
  | 7 => (2, 2)

/-- The `8`-vertex graph `g8[915] = L₂(3) − v` on `Fin 8` (`14` edges). -/
def g8915 : SimpleGraph (Fin 8) where
  Adj i j := i ≠ j ∧ ((g8915Pt i).1 = (g8915Pt j).1 ∨ (g8915Pt i).2 = (g8915Pt j).2)
  symm := ⟨fun _ _ ⟨hne, hrc⟩ => ⟨hne.symm, hrc.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel g8915.Adj := fun i j => by
  unfold g8915; infer_instance

/-- Rim `R₄ = {0, 1, 2, 5}`: the four degree-`3` vertices of `g8[915]` (neighbors of the deleted
vertex `(0, 0)` in `L₂(3)`). -/
def g8915Rim : Finset (Fin 8) := {0, 1, 2, 5}

/-- Core `C₄ = {3, 4, 6, 7}`: the four degree-`4` vertices of `g8[915]`. -/
def g8915Core : Finset (Fin 8) := {3, 4, 6, 7}

/-- Conway-local `1`-vertex extension validity for an attachment subset `S ⊆ Fin 8`:
every pair of distinct vertices in `S` admits at least one outer common neighbor without
exceeding `(λ, μ) = (1, 2)`. -/
def IsValidG8915Ext (S : Finset (Fin 8)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
    (g8915.neighborFinset u ∩ g8915.neighborFinset v).card + 1 ≤
      if g8915.Adj u v then 1 else 2

instance (S : Finset (Fin 8)) : Decidable (IsValidG8915Ext S) := by
  unfold IsValidG8915Ext; infer_instance

/-- All Conway-local `1`-vertex extensions of `g8[915]` (`20` subsets of `Fin 8`). -/
def validG8915Ext20 : Finset (Finset (Fin 8)) :=
  Finset.univ.filter IsValidG8915Ext

/-- All `#L₂(3) = 0` Conway-local `1`-vertex extensions of `g8[915]` (`19` subsets of `Fin 8`,
excluding `g8915Rim = {0, 1, 2, 5}`). -/
def validG8915Ext19 : Finset (Finset (Fin 8)) :=
  validG8915Ext20.erase g8915Rim

private lemma g8915_pair_valid_iff (u v : Fin 8) (huv : u ≠ v) :
    ((g8915.neighborFinset u ∩ g8915.neighborFinset v).card + 1 ≤
      if g8915.Adj u v then 1 else 2) ↔ (u ∈ g8915Rim ∧ v ∈ g8915Rim) := by
  revert u v huv; decide

private lemma isValidG8915Ext_iff (S : Finset (Fin 8)) :
    IsValidG8915Ext S ↔ S.card ≤ 1 ∨ S ⊆ g8915Rim := by
  constructor
  · intro hS
    by_cases h1 : S.card ≤ 1
    · exact Or.inl h1
    · right
      have hgt : 1 < S.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
      intro u hu
      by_cases hua : u = a
      · subst hua
        exact ((g8915_pair_valid_iff u b hab).mp (hS u hu b hb hab)).1
      · exact ((g8915_pair_valid_iff u a hua).mp (hS u hu a ha hua)).1
  · rintro (h1 | hsub) u hu v hv huv
    · exfalso
      have h2 : 2 ≤ S.card := by
        have hpair : ({u, v} : Finset (Fin 8)) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := Finset.card_le_card hpair
        rwa [Finset.card_pair huv] at hle
      omega
    · exact (g8915_pair_valid_iff u v huv).mpr ⟨hsub hu, hsub hv⟩

private lemma validG8915Ext20_eq :
    validG8915Ext20 = g8915Rim.powerset ∪ g8915Core.image (fun c : Fin 8 => ({c} : Finset (Fin 8))) := by
  ext S
  simp only [validG8915Ext20, Finset.mem_filter, Finset.mem_univ, true_and, isValidG8915Ext_iff,
    Finset.mem_union, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro (h1 | hsub)
    · by_cases h0 : S.card = 0
      · left; rw [Finset.card_eq_zero.mp h0]; exact Finset.empty_subset _
      · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
        have hcov : c ∈ g8915Rim ∨ c ∈ g8915Core := by revert c; decide
        rcases hcov with hr | hc
        · left; intro x hx; rw [Finset.mem_singleton.mp hx]; exact hr
        · right; exact ⟨c, hc, rfl⟩
    · exact Or.inl hsub
  · rintro (hsub | ⟨c, _, rfl⟩)
    · exact Or.inr hsub
    · exact Or.inl (by simp)

/-- Exact counts of valid Conway-local `1`-vertex extensions of `g8[915]`:
`20` in total (`16` rim subsets + `4` core singletons), and `19` under `#L₂(3) = 0`. -/
theorem g8915_valid_ext_cards :
    validG8915Ext20.card = 20 ∧ validG8915Ext19.card = 19 := by
  have hdisj : Disjoint g8915Rim.powerset
      (g8915Core.image (fun c : Fin 8 => ({c} : Finset (Fin 8)))) := by
    refine Finset.disjoint_left.mpr fun S hS1 hS2 => ?_
    obtain ⟨c, hcCore, rfl⟩ := Finset.mem_image.mp hS2
    have hcRim : c ∈ g8915Rim := (Finset.mem_powerset.mp hS1) (Finset.mem_singleton_self c)
    exact (by decide : ∀ x : Fin 8, x ∈ g8915Rim → x ∈ g8915Core → False) c hcRim hcCore
  have hcard20 : validG8915Ext20.card = 20 := by
    rw [validG8915Ext20_eq, Finset.card_union_of_disjoint hdisj, Finset.card_powerset,
      Finset.card_image_of_injective _ Finset.singleton_injective]
    have h4a : g8915Rim.card = 4 := by decide
    have h4b : g8915Core.card = 4 := by decide
    rw [h4a, h4b]
    rfl
  have hrim_mem : g8915Rim ∈ validG8915Ext20 := by
    rw [validG8915Ext20_eq]
    exact Finset.mem_union_left _ (Finset.mem_powerset.mpr (Finset.Subset.refl _))
  refine ⟨hcard20, ?_⟩
  rw [validG8915Ext19, Finset.card_erase_of_mem hrim_mem, hcard20]

/-- Canonical `Fin 19` enumeration of the `19` valid `#L₂(3) = 0` attachment subsets of `g8[915]`. -/
private def ext19Set (k : Fin 19) : Finset (Fin 8) :=
  match k.val with
  | 0 => ∅
  | 1 => {0}
  | 2 => {1}
  | 3 => {2}
  | 4 => {5}
  | 5 => {3}
  | 6 => {4}
  | 7 => {6}
  | 8 => {7}
  | 9 => {0, 1}
  | 10 => {0, 2}
  | 11 => {1, 2}
  | 12 => {0, 5}
  | 13 => {1, 5}
  | 14 => {2, 5}
  | 15 => {0, 1, 2}
  | 16 => {0, 1, 5}
  | 17 => {0, 2, 5}
  | _ => {1, 2, 5}

/-- Explicit inverse index map `Finset (Fin 8) → Fin 19` on `validG8915Ext19` (avoids nested
`Finset (Finset (Fin 8))` kernel reduction). -/
private def ext19Idx (S : Finset (Fin 8)) : Fin 19 :=
  if (3 : Fin 8) ∈ S then 5
  else if (4 : Fin 8) ∈ S then 6
  else if (6 : Fin 8) ∈ S then 7
  else if (7 : Fin 8) ∈ S then 8
  else match decide ((0 : Fin 8) ∈ S), decide ((1 : Fin 8) ∈ S),
             decide ((2 : Fin 8) ∈ S), decide ((5 : Fin 8) ∈ S) with
    | false, false, false, false => 0
    | true,  false, false, false => 1
    | false, true,  false, false => 2
    | false, false, true,  false => 3
    | false, false, false, true  => 4
    | true,  true,  false, false => 9
    | true,  false, true,  false => 10
    | false, true,  true,  false => 11
    | true,  false, false, true  => 12
    | false, true,  false, true  => 13
    | false, false, true,  true  => 14
    | true,  true,  true,  false => 15
    | true,  true,  false, true  => 16
    | true,  false, true,  true  => 17
    | false, true,  true,  true  => 18
    | true,  true,  true,  true  => 0

private lemma ext19Set_0 : ext19Set 0 = ∅ := rfl
private lemma ext19Set_1 : ext19Set 1 = {0} := rfl
private lemma ext19Set_2 : ext19Set 2 = {1} := rfl
private lemma ext19Set_3 : ext19Set 3 = {2} := rfl
private lemma ext19Set_4 : ext19Set 4 = {5} := rfl
private lemma ext19Set_5 : ext19Set 5 = {3} := rfl
private lemma ext19Set_6 : ext19Set 6 = {4} := rfl
private lemma ext19Set_7 : ext19Set 7 = {6} := rfl
private lemma ext19Set_8 : ext19Set 8 = {7} := rfl
private lemma ext19Set_9 : ext19Set 9 = {0, 1} := rfl
private lemma ext19Set_10 : ext19Set 10 = {0, 2} := rfl
private lemma ext19Set_11 : ext19Set 11 = {1, 2} := rfl
private lemma ext19Set_12 : ext19Set 12 = {0, 5} := rfl
private lemma ext19Set_13 : ext19Set 13 = {1, 5} := rfl
private lemma ext19Set_14 : ext19Set 14 = {2, 5} := rfl
private lemma ext19Set_15 : ext19Set 15 = {0, 1, 2} := rfl
private lemma ext19Set_16 : ext19Set 16 = {0, 1, 5} := rfl
private lemma ext19Set_17 : ext19Set 17 = {0, 2, 5} := rfl
private lemma ext19Set_18 : ext19Set 18 = {1, 2, 5} := rfl

private def rimSubset (b0 b1 b2 b5 : Bool) : Finset (Fin 8) :=
  (if b0 then {0} else ∅) ∪ (if b1 then {1} else ∅) ∪
  (if b2 then {2} else ∅) ∪ (if b5 then {5} else ∅)

private lemma ext19Idx_ext19Set (k : Fin 19) : ext19Idx (ext19Set k) = k := by
  revert k; decide

private lemma ext19Set_ext19Idx_of_mem {S : Finset (Fin 8)} (hS : S ∈ validG8915Ext19) :
    ext19Set (ext19Idx S) = S := by
  have hne : S ≠ g8915Rim := (Finset.mem_erase.mp hS).1
  have h20 : S ∈ validG8915Ext20 := (Finset.mem_erase.mp hS).2
  rw [validG8915Ext20_eq, Finset.mem_union, Finset.mem_powerset, Finset.mem_image] at h20
  rcases h20 with hsub | ⟨c, hc, rfl⟩
  · have h3 : (3 : Fin 8) ∉ S := fun h => (by decide : (3 : Fin 8) ∉ g8915Rim) (hsub h)
    have h4 : (4 : Fin 8) ∉ S := fun h => (by decide : (4 : Fin 8) ∉ g8915Rim) (hsub h)
    have h6 : (6 : Fin 8) ∉ S := fun h => (by decide : (6 : Fin 8) ∉ g8915Rim) (hsub h)
    have h7 : (7 : Fin 8) ∉ S := fun h => (by decide : (7 : Fin 8) ∉ g8915Rim) (hsub h)
    have hmem_ite : ∀ (x a : Fin 8) (p : Prop) [Decidable p],
        x ∈ (if p then ({a} : Finset (Fin 8)) else ∅) ↔ p ∧ x = a := fun x a p _ => by
      by_cases hp : p <;> simp [hp]
    have hS_eq : S = rimSubset (decide ((0 : Fin 8) ∈ S)) (decide ((1 : Fin 8) ∈ S))
                               (decide ((2 : Fin 8) ∈ S)) (decide ((5 : Fin 8) ∈ S)) := by
      ext x; fin_cases x <;> simp [rimSubset, hmem_ite, h3, h4, h6, h7]
    have hdec : ∀ b0 b1 b2 b5 : Bool, rimSubset b0 b1 b2 b5 ≠ g8915Rim →
        ext19Set (ext19Idx (rimSubset b0 b1 b2 b5)) = rimSubset b0 b1 b2 b5 := by decide
    rw [hS_eq]
    exact hdec _ _ _ _ (hS_eq ▸ hne)
  · simp only [g8915Core, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide

/-- Four explicit automorphisms of `g8[915]` mapping `{0, 1, 2}` to each of the four rim triples
`{0, 1, 2}`, `{0, 1, 5}`, `{0, 2, 5}`, `{1, 2, 5}`. -/
private def g8915AutSwapRow : g8915 ≃g g8915 where
  toFun x := match x.val with
    | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 2 | 6 => 3 | _ => 4
  invFun x := match x.val with
    | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 2 | 6 => 3 | _ => 4
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide
  map_rel_iff' := by intro a b; revert a b; decide

private def g8915AutTransp : g8915 ≃g g8915 where
  toFun x := match x.val with
    | 0 => 2 | 1 => 5 | 2 => 0 | 3 => 3 | 4 => 6 | 5 => 1 | 6 => 4 | _ => 7
  invFun x := match x.val with
    | 0 => 2 | 1 => 5 | 2 => 0 | 3 => 3 | 4 => 6 | 5 => 1 | 6 => 4 | _ => 7
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide
  map_rel_iff' := by intro a b; revert a b; decide

private def g8915AutRot : g8915 ≃g g8915 where
  toFun x := match x.val with
    | 0 => 2 | 1 => 5 | 2 => 1 | 3 => 4 | 4 => 7 | 5 => 0 | 6 => 3 | _ => 6
  invFun x := match x.val with
    | 0 => 5 | 1 => 2 | 2 => 0 | 3 => 6 | 4 => 3 | 5 => 1 | 6 => 7 | _ => 4
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide
  map_rel_iff' := by intro a b; revert a b; decide

end G8915Defs

section G8915ProfileTheory

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An `8`-vertex subset `H` of `V` induces `g8[915] = L₂(3) − v` in `G`. -/
def IsInducedG8915 (G : SimpleGraph V) (H : Finset V) : Prop :=
  Nonempty (g8915 ≃g G.induce (H : Set V))

/-- Pullback attachment subset `S(w) ⊆ Fin 8` of an outer vertex `w` onto a coordinatized
`H ≅ g8[915]`. -/
def attachSet {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) (w : V) : Finset (Fin 8) :=
  Finset.univ.filter fun i : Fin 8 => G.Adj w (e i).1

/-- Outer vertices `w ∈ V \ H` with exact attachment subset `S ⊆ Fin 8`. -/
def attachClass (H : Finset V) (e : g8915 ≃g G.induce (H : Set V))
    (S : Finset (Fin 8)) : Finset V :=
  (Finset.univ \ H).filter fun w => attachSet e w = S

/-- Exact Profile 1 (`[40, 6, 32, 13]`): exact cardinalities on all `19` valid `#L₂(3) = 0`
attachment types. -/
def G8915Profile1 (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) : Prop :=
  (attachClass H e ∅).card = 13 ∧
  (attachClass H e {0}).card = 8 ∧ (attachClass H e {1}).card = 8 ∧
  (attachClass H e {2}).card = 8 ∧ (attachClass H e {5}).card = 8 ∧
  (attachClass H e {3}).card = 10 ∧ (attachClass H e {4}).card = 10 ∧
  (attachClass H e {6}).card = 10 ∧ (attachClass H e {7}).card = 10 ∧
  (attachClass H e {0, 1}).card = 1 ∧ (attachClass H e {0, 2}).card = 1 ∧
  (attachClass H e {1, 2}).card = 1 ∧ (attachClass H e {0, 5}).card = 1 ∧
  (attachClass H e {1, 5}).card = 1 ∧ (attachClass H e {2, 5}).card = 1 ∧
  (attachClass H e {0, 1, 2}).card = 0 ∧ (attachClass H e {0, 1, 5}).card = 0 ∧
  (attachClass H e {0, 2, 5}).card = 0 ∧ (attachClass H e {1, 2, 5}).card = 0

/-- Exact Profile 2 (`[40, 1, 3, 35, 12]` with unique triple `{0, 1, 2}`): exact cardinalities on
all `19` valid `#L₂(3) = 0` attachment types. -/
def G8915Profile2 (H : Finset V) (e : g8915 ≃g G.induce (H : Set V)) : Prop :=
  (attachClass H e ∅).card = 12 ∧
  (attachClass H e {0}).card = 9 ∧ (attachClass H e {1}).card = 9 ∧
  (attachClass H e {2}).card = 9 ∧ (attachClass H e {5}).card = 8 ∧
  (attachClass H e {3}).card = 10 ∧ (attachClass H e {4}).card = 10 ∧
  (attachClass H e {6}).card = 10 ∧ (attachClass H e {7}).card = 10 ∧
  (attachClass H e {0, 1}).card = 0 ∧ (attachClass H e {0, 2}).card = 0 ∧
  (attachClass H e {1, 2}).card = 0 ∧ (attachClass H e {0, 5}).card = 1 ∧
  (attachClass H e {1, 5}).card = 1 ∧ (attachClass H e {2, 5}).card = 1 ∧
  (attachClass H e {0, 1, 2}).card = 1 ∧ (attachClass H e {0, 1, 5}).card = 0 ∧
  (attachClass H e {0, 2, 5}).card = 0 ∧ (attachClass H e {1, 2, 5}).card = 0

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma card_H_of_iso {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    H.card = 8 := by
  have h := Fintype.card_congr e.toEquiv
  rw [Fintype.card_fin] at h
  change 8 = Fintype.card H at h
  rw [Fintype.card_coe] at h
  exact h.symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma mem_H_iff_exists_e {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) (x : V) :
    x ∈ H ↔ ∃ i : Fin 8, (e i).1 = x := by
  constructor
  · intro hx
    exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  · rintro ⟨i, rfl⟩; exact (e i).2

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma e_val_inj {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    Function.Injective (fun i : Fin 8 => (e i).1) := fun _ _ h =>
  e.injective (Subtype.ext h)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma e_adj_iff {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) (i j : Fin 8) :
    G.Adj (e i).1 (e j).1 ↔ g8915.Adj i j :=
  e.map_rel_iff

private lemma card_attachSet_eq {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) (w : V) :
    (attachSet e w).card = (G.neighborFinset w ∩ H).card := by
  refine Finset.card_bij (fun i _ => (e i).1) ?_ (fun _ _ _ _ h => e_val_inj e h) ?_
  · intro i hi
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2, (e i).2⟩
  · intro x hx
    obtain ⟨hAdj, hxH⟩ := Finset.mem_inter.mp hx
    obtain ⟨i, rfl⟩ := (mem_H_iff_exists_e e x).mp hxH
    exact ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G _ _).mp hAdj⟩, rfl⟩

private lemma card_H_nbhd_eq {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) (i : Fin 8) :
    (G.neighborFinset (e i).1 ∩ H).card = (g8915.neighborFinset i).card := by
  refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hadj, hxH⟩ := Finset.mem_inter.mp hx
    have hadj' : G.Adj (e i).1 (e (e.symm ⟨x, hxH⟩)).1 := by
      simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hadj
    exact (SimpleGraph.mem_neighborFinset g8915 _ _).mpr ((e_adj_iff e _ _).mp hadj')
  · intro _ _ _ _ h
    exact congrArg Subtype.val (e.symm.injective h)
  · intro j hj
    have hadj : G.Adj (e i).1 (e j).1 :=
      (e_adj_iff e i j).mpr ((SimpleGraph.mem_neighborFinset g8915 _ _).mp hj)
    refine ⟨(e j).1, Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, (e j).2⟩, ?_⟩
    exact e.symm_apply_apply j

private lemma card_H_cn_eq {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) (i j : Fin 8) :
    (G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1 ∩ H).card =
      (g8915.neighborFinset i ∩ g8915.neighborFinset j).card := by
  refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
  · intro x hx
    obtain ⟨h12, hxH⟩ := Finset.mem_inter.mp hx
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h12
    have h1' : G.Adj (e i).1 (e (e.symm ⟨x, hxH⟩)).1 := by
      simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h1
    have h2' : G.Adj (e j).1 (e (e.symm ⟨x, hxH⟩)).1 := by
      simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h2
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset g8915 _ _).mpr ((e_adj_iff e _ _).mp h1'),
       (SimpleGraph.mem_neighborFinset g8915 _ _).mpr ((e_adj_iff e _ _).mp h2')⟩
  · intro _ _ _ _ h
    exact congrArg Subtype.val (e.symm.injective h)
  · intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hk
    have h1' : G.Adj (e i).1 (e k).1 :=
      (e_adj_iff e i k).mpr ((SimpleGraph.mem_neighborFinset g8915 _ _).mp h1)
    have h2' : G.Adj (e j).1 (e k).1 :=
      (e_adj_iff e j k).mpr ((SimpleGraph.mem_neighborFinset g8915 _ _).mp h2)
    refine ⟨(e k).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h1',
       (SimpleGraph.mem_neighborFinset G _ _).mpr h2'⟩, (e k).2⟩, ?_⟩
    exact e.symm_apply_apply k

/-- Every outer vertex `w ∉ H` of a Conway-99 graph has attachment set in `validG8915Ext20`. -/
theorem g8915_attachSet_mem_valid20 (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) {w : V} (hw : w ∉ H) :
    attachSet e w ∈ validG8915Ext20 := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu v hv huv => ?_⟩
  have hwu : G.Adj w (e u).1 := (Finset.mem_filter.mp hu).2
  have hwv : G.Adj w (e v).1 := (Finset.mem_filter.mp hv).2
  have hne : (e u).1 ≠ (e v).1 := (e_val_inj e).ne huv
  have hsub : insert w (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1 ∩ H) ⊆
      G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxH
    · exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwu.symm,
         (SimpleGraph.mem_neighborFinset G _ _).mpr hwv.symm⟩
    · exact (Finset.mem_inter.mp hxH).1
  have hw_not : w ∉ G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1 ∩ H := fun h =>
    hw (Finset.mem_inter.mp h).2
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hw_not, card_H_cn_eq e u v] at hle
  by_cases hadj : g8915.Adj u v
  · simp only [hadj, ↓reduceIte]
    have h1 := hG.srg.adj_common ((e_adj_iff e u v).mpr hadj)
    omega
  · simp only [hadj, ↓reduceIte]
    have h2 := hG.srg.nonadj_common hne (mt (e_adj_iff e u v).mp hadj)
    omega

/-- Any outer vertex `w ∉ H` attached to the full rim `g8915Rim = {0, 1, 2, 5}` completes `H`
to an induced `L₂(3)` subgraph `insert w H`. -/
theorem g8915_rim_attach_gives_inducedL23 {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) {w : V} (hw : w ∉ H)
    (hRim : attachSet e w = g8915Rim) :
    IsInducedL23 G (insert w H) := by
  let ptInv : Fin 3 × Fin 3 → Option (Fin 8) := fun p =>
    match p.1.val, p.2.val with
    | 0, 0 => none
    | 0, 1 => some 0
    | 0, 2 => some 1
    | 1, 0 => some 2
    | 1, 1 => some 3
    | 1, 2 => some 4
    | 2, 0 => some 5
    | 2, 1 => some 6
    | _, _ => some 7
  have hpt_left : ∀ i : Fin 8, ptInv (g8915Pt i) = some i := by decide
  have hpt_right : ∀ p : Fin 3 × Fin 3, ∀ i : Fin 8, ptInv p = some i → g8915Pt i = p := by decide
  have hpt_none : ∀ p : Fin 3 × Fin 3, ptInv p = none ↔ p = (0, 0) := by decide
  have hrim_adj : ∀ i : Fin 8, rook3.Adj (0, 0) (g8915Pt i) ↔ i ∈ g8915Rim := by decide
  have hpt_adj : ∀ i j : Fin 8, rook3.Adj (g8915Pt i) (g8915Pt j) ↔ g8915.Adj i j := by decide
  have hpt0 : ptInv (0, 0) = none := rfl
  let toF : Fin 3 × Fin 3 → ↥((insert w H : Finset V) : Set V) := fun p =>
    match ptInv p with
    | none => ⟨w, Finset.mem_insert_self w H⟩
    | some i => ⟨(e i).1, Finset.mem_insert_of_mem (e i).2⟩
  let invF : ↥((insert w H : Finset V) : Set V) → Fin 3 × Fin 3 := fun x =>
    if hx : x.1 = w then (0, 0)
    else g8915Pt (e.symm ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩)
  have hto0 : toF (0, 0) = ⟨w, Finset.mem_insert_self w H⟩ := by
    dsimp only [toF]; rw [hpt0]
  have hto_pt : ∀ i : Fin 8, toF (g8915Pt i) = ⟨(e i).1, Finset.mem_insert_of_mem (e i).2⟩ := by
    intro i; dsimp only [toF]; rw [hpt_left i]
  have hto_left : ∀ p : Fin 3 × Fin 3, invF (toF p) = p := by
    intro p
    cases hp : ptInv p with
    | none =>
      have hp0 : p = (0, 0) := (hpt_none p).mp hp
      subst hp0; rw [hto0]; simp [invF]
    | some i =>
      have hne : (e i).1 ≠ w := fun h => hw (h ▸ (e i).2)
      have h1 : toF p = ⟨(e i).1, Finset.mem_insert_of_mem (e i).2⟩ := by
        dsimp only [toF]; rw [hp]
      rw [h1]
      dsimp only [invF]
      simp only [hne, ↓reduceDIte]
      rw [e.symm_apply_apply]
      exact hpt_right p i hp
  have hto_right : ∀ x : ↥((insert w H : Finset V) : Set V), toF (invF x) = x := by
    rintro ⟨x, hx⟩
    by_cases hxw : x = w
    · subst hxw
      have hinv : invF ⟨x, hx⟩ = (0, 0) := by dsimp only [invF]; simp
      rw [hinv, hto0]
    · have hxH : x ∈ H := (Finset.mem_insert.mp hx).resolve_left hxw
      have hinv : invF ⟨x, hx⟩ = g8915Pt (e.symm ⟨x, hxH⟩) := by
        dsimp only [invF]; simp only [hxw, ↓reduceDIte]
      rw [hinv, hto_pt]
      exact Subtype.ext (congrArg (Subtype.val : ↥(H : Set V) → V) (e.apply_symm_apply ⟨x, hxH⟩))
  have hw_adj_e : ∀ i : Fin 8, G.Adj w (e i).1 ↔ i ∈ g8915Rim := fun i => by
    have h1 : i ∈ attachSet e w ↔ G.Adj w (e i).1 := by simp [attachSet]
    rw [← h1, hRim]
  let iso : rook3 ≃g G.induce ((insert w H : Finset V) : Set V) :=
    { toFun := toF
      invFun := invF
      left_inv := hto_left
      right_inv := hto_right
      map_rel_iff' := by
        intro p q
        cases hp : ptInv p with
        | none =>
          have hp0 : p = (0, 0) := (hpt_none p).mp hp
          subst hp0
          cases hq : ptInv q with
          | none =>
            have hq0 : q = (0, 0) := (hpt_none q).mp hq
            subst hq0; simp
          | some j =>
            have hqj : g8915Pt j = q := hpt_right q j hq
            subst hqj
            change G.Adj (toF (0, 0)).1 (toF (g8915Pt j)).1 ↔ rook3.Adj (0, 0) (g8915Pt j)
            rw [hto0, hto_pt j, hw_adj_e j, hrim_adj j]
        | some i =>
          have hpi : g8915Pt i = p := hpt_right p i hp
          subst hpi
          cases hq : ptInv q with
          | none =>
            have hq0 : q = (0, 0) := (hpt_none q).mp hq
            subst hq0
            change G.Adj (toF (g8915Pt i)).1 (toF (0, 0)).1 ↔ rook3.Adj (g8915Pt i) (0, 0)
            rw [hto_pt i, hto0, G.adj_comm, hw_adj_e i, rook3.adj_comm, hrim_adj i]
          | some j =>
            have hqj : g8915Pt j = q := hpt_right q j hq
            subst hqj
            change G.Adj (toF (g8915Pt i)).1 (toF (g8915Pt j)).1 ↔
              rook3.Adj (g8915Pt i) (g8915Pt j)
            rw [hto_pt i, hto_pt j, e_adj_iff e i j, hpt_adj i j] }
  have hrook_adj_cn : ∀ p q : Fin 3 × Fin 3, rook3.Adj p q →
      (rook3.neighborFinset p ∩ rook3.neighborFinset q).card = 1 := by decide
  have hrook_nadj_cn : ∀ p q : Fin 3 × Fin 3, p ≠ q → ¬ rook3.Adj p q →
      (rook3.neighborFinset p ∩ rook3.neighborFinset q).card = 2 := by decide
  have hcn_bij : ∀ {x y : V} (hx : x ∈ insert w H) (hy : y ∈ insert w H),
      (G.neighborFinset x ∩ G.neighborFinset y ∩ insert w H).card =
        (rook3.neighborFinset (iso.symm ⟨x, hx⟩) ∩ rook3.neighborFinset (iso.symm ⟨y, hy⟩)).card := by
    intro x y hx hy
    set p := iso.symm ⟨x, hx⟩
    set q := iso.symm ⟨y, hy⟩
    refine Finset.card_bij (fun z hz => iso.symm ⟨z, (Finset.mem_inter.mp hz).2⟩) ?_ ?_ ?_
    · intro z hz
      obtain ⟨h12, hzI⟩ := Finset.mem_inter.mp hz
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h12
      have h1' : G.Adj (iso p).1 (iso (iso.symm ⟨z, hzI⟩)).1 := by
        simpa [p] using (SimpleGraph.mem_neighborFinset G _ _).mp h1
      have h2' : G.Adj (iso q).1 (iso (iso.symm ⟨z, hzI⟩)).1 := by
        simpa [q] using (SimpleGraph.mem_neighborFinset G _ _).mp h2
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset rook3 _ _).mpr (iso.map_rel_iff.mp h1'),
         (SimpleGraph.mem_neighborFinset rook3 _ _).mpr (iso.map_rel_iff.mp h2')⟩
    · intro _ _ _ _ h; exact congrArg Subtype.val (iso.symm.injective h)
    · intro r hr
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hr
      have h1' : G.Adj x (iso r).1 := by
        have := iso.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset rook3 _ _).mp h1)
        simpa [p] using this
      have h2' : G.Adj y (iso r).1 := by
        have := iso.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset rook3 _ _).mp h2)
        simpa [q] using this
      exact ⟨(iso r).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h1',
         (SimpleGraph.mem_neighborFinset G _ _).mpr h2'⟩, (iso r).2⟩, iso.symm_apply_apply r⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hw, card_H_of_iso e]
  · intro x hx
    set p := iso.symm ⟨x, hx⟩
    have hbij : (G.neighborFinset x ∩ insert w H).card = (rook3.neighborFinset p).card := by
      refine Finset.card_bij (fun y hy => iso.symm ⟨y, (Finset.mem_inter.mp hy).2⟩) ?_ ?_ ?_
      · intro y hy
        obtain ⟨hadj, hyI⟩ := Finset.mem_inter.mp hy
        have h' : G.Adj (iso p).1 (iso (iso.symm ⟨y, hyI⟩)).1 := by
          simpa [p] using (SimpleGraph.mem_neighborFinset G _ _).mp hadj
        exact (SimpleGraph.mem_neighborFinset rook3 _ _).mpr (iso.map_rel_iff.mp h')
      · intro _ _ _ _ h; exact congrArg Subtype.val (iso.symm.injective h)
      · intro q hq
        have h' : G.Adj x (iso q).1 := by
          have := iso.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset rook3 _ _).mp hq)
          simpa [p] using this
        exact ⟨(iso q).1, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h', (iso q).2⟩, iso.symm_apply_apply q⟩
    rw [hbij, card_rook3_neighbor]
  · intro x hx y hy hxy
    rw [hcn_bij hx hy]
    refine hrook_adj_cn _ _ ?_
    have h' : G.Adj (iso (iso.symm ⟨x, hx⟩)).1 (iso (iso.symm ⟨y, hy⟩)).1 := by simpa using hxy
    exact iso.map_rel_iff.mp h'
  · intro x hx y hy hne hnxy
    rw [hcn_bij hx hy]
    refine hrook_nadj_cn _ _ (fun h => hne (congrArg Subtype.val (iso.symm.injective h))) ?_
    intro h
    exact hnxy (by simpa using iso.map_rel_iff.mpr h)

/-- Under `#L₂(3) = 0`, every outer vertex `w ∉ H` of `H ≅ g8[915]` lies in one of the exact `19`
attachment types `validG8915Ext19`. -/
theorem g8915_attachSet_mem_valid19_of_no_l23 (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) {w : V} (hw : w ∉ H) :
    attachSet e w ∈ validG8915Ext19 := by
  refine Finset.mem_erase.mpr ⟨fun hRim => ?_, g8915_attachSet_mem_valid20 hG e hw⟩
  exact hNoL23 (insert w H) (g8915_rim_attach_gives_inducedL23 e hw hRim)

/-! ### Section 2: Exact Degree/Codegree Equations & Profile 1 / Profile 2 Dichotomy -/

private lemma card_outer_eq_91 (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) : (Finset.univ \ H).card = 91 := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
  rw [Finset.card_univ, hG.card_eq, card_H_of_iso e] at h
  omega

private lemma card_outer_nbhd (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) (i : Fin 8) :
    (G.neighborFinset (e i).1 \ H).card = 14 - (g8915.neighborFinset i).card := by
  have hsub : G.neighborFinset (e i).1 ∩ H ⊆ G.neighborFinset (e i).1 := Finset.inter_subset_left
  have h := Finset.card_sdiff_add_card_eq_card hsub
  have hsdiff : G.neighborFinset (e i).1 \ (G.neighborFinset (e i).1 ∩ H) =
      G.neighborFinset (e i).1 \ H := by ext x; simp
  rw [hsdiff, card_H_nbhd_eq e i, hG.srg.deg (e i).1] at h
  omega

private lemma card_outer_cn_rim (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) {i j : Fin 8}
    (hi : i ∈ g8915Rim) (hj : j ∈ g8915Rim) (hij : i ≠ j) :
    ((G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1) \ H).card = 1 := by
  have hsub : G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1 ∩ H ⊆
      G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1 := Finset.inter_subset_left
  have h := Finset.card_sdiff_add_card_eq_card hsub
  have hsdiff : (G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1) \
      (G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1 ∩ H) =
      (G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1) \ H := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [hsdiff, card_H_cn_eq e i j] at h
  have hcn_rim : ∀ a b : Fin 8, a ∈ g8915Rim → b ∈ g8915Rim → a ≠ b →
      (g8915.neighborFinset a ∩ g8915.neighborFinset b).card + 1 =
        if g8915.Adj a b then 1 else 2 := by decide
  have hcr := hcn_rim i j hi hj hij
  by_cases hadj : g8915.Adj i j
  · simp only [hadj, ↓reduceIte] at hcr
    rw [hG.srg.adj_common ((e_adj_iff e i j).mpr hadj)] at h
    omega
  · simp only [hadj, ↓reduceIte] at hcr
    rw [hG.srg.nonadj_common ((e_val_inj e).ne hij) (mt (e_adj_iff e i j).mp hadj)] at h
    omega

/-- Fiberwise outer-vertex sum indexed cleanly by `Fin 19` (`ext19Set`), avoiding nested
`Finset (Finset (Fin 8))` kernel reduction. -/
private lemma outer_partition_sum_fin19 (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V))
    (P : Finset (Fin 8) → Prop) [DecidablePred P] :
    ((Finset.univ \ H).filter fun w => P (attachSet e w)).card =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 19 => P (ext19Set k)),
        (attachClass H e (ext19Set k)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w => ext19Idx (attachSet e w))
    (t := Finset.univ.filter (fun k : Fin 19 => P (ext19Set k))) (by
    intro w hw
    obtain ⟨hwOut, hPw⟩ := Finset.mem_filter.mp hw
    have hwH : w ∉ H := (Finset.mem_sdiff.mp hwOut).2
    have h19 := g8915_attachSet_mem_valid19_of_no_l23 hG hNoL23 e hwH
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [ext19Set_ext19Idx_of_mem h19]; exact hPw)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hPk : P (ext19Set k) := (Finset.mem_filter.mp hk).2
  congr 1; ext w
  simp only [attachClass, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hwOut, _⟩, hidx⟩
    have h19 := g8915_attachSet_mem_valid19_of_no_l23 hG hNoL23 e (Finset.mem_sdiff.mp hwOut).2
    refine ⟨hwOut, ?_⟩
    rw [← ext19Set_ext19Idx_of_mem h19, hidx]
  · rintro ⟨hwOut, hEq⟩
    exact ⟨⟨hwOut, hEq ▸ hPk⟩, by rw [hEq, ext19Idx_ext19Set]⟩

omit [Fintype V] [DecidableEq V] in
private lemma attachSet_comp_aut {H : Finset V} (e : g8915 ≃g G.induce (H : Set V))
    (σ : g8915 ≃g g8915) (w : V) :
    attachSet (σ.trans e) w = (attachSet e w).image σ.symm := by
  ext i
  simp only [attachSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hadj; exact ⟨σ i, hadj, σ.symm_apply_apply i⟩
  · rintro ⟨j, hadj, rfl⟩; simpa using hadj

private lemma card_attachClass_comp_aut {H : Finset V} (e : g8915 ≃g G.induce (H : Set V))
    (σ : g8915 ≃g g8915) (S : Finset (Fin 8)) :
    (attachClass H (σ.trans e) S).card = (attachClass H e (S.image σ)).card := by
  have h1 : ∀ T : Finset (Fin 8), (T.image σ.symm).image σ = T := fun T => by
    rw [Finset.image_image]; ext x; simp
  have h2 : ∀ T : Finset (Fin 8), (T.image σ).image σ.symm = T := fun T => by
    rw [Finset.image_image]; ext x; simp
  congr 1; ext w
  simp only [attachClass, Finset.mem_filter, attachSet_comp_aut]
  exact and_congr_right fun _ =>
    ⟨fun h => by rw [← h, h1], fun h => by rw [h, h2]⟩

private lemma nat_profile2_solve {c0 r0 r1 r2 r5 k3 k4 k6 k7 p01 p02 p12 p05 p15 p25 t1 t2 t3 t4 : ℕ}
    (hk3 : k3 = 10) (hk4 : k4 = 10) (hk6 : k6 = 10) (hk7 : k7 = 10)
    (e01 : p01 + t1 + t2 = 1) (e02 : p02 + t1 + t3 = 1) (e12 : p12 + t1 + t4 = 1)
    (e05 : p05 + t2 + t3 = 1) (e15 : p15 + t2 + t4 = 1) (e25 : p25 + t3 + t4 = 1)
    (d0 : r0 + p01 + p02 + p05 + t1 + t2 + t3 = 11)
    (d1 : r1 + p01 + p12 + p15 + t1 + t2 + t4 = 11)
    (d2 : r2 + p02 + p12 + p25 + t1 + t3 + t4 = 11)
    (d5 : r5 + p05 + p15 + p25 + t2 + t3 + t4 = 11)
    (s91 : c0 + r0 + r1 + r2 + r5 + k3 + k4 + k6 + k7 + p01 + p02 + p12 + p05 + p15 + p25 +
      t1 + t2 + t3 + t4 = 91)
    (ht1 : t1 = 1) :
    c0 = 12 ∧ r0 = 9 ∧ r1 = 9 ∧ r2 = 9 ∧ r5 = 8 ∧
    k3 = 10 ∧ k4 = 10 ∧ k6 = 10 ∧ k7 = 10 ∧
    p01 = 0 ∧ p02 = 0 ∧ p12 = 0 ∧ p05 = 1 ∧ p15 = 1 ∧ p25 = 1 ∧
    t1 = 1 ∧ t2 = 0 ∧ t3 = 0 ∧ t4 = 0 := by
  subst ht1 hk3 hk4 hk6 hk7
  have hp01 : p01 = 0 := by omega
  have ht2 : t2 = 0 := by omega
  have hp02 : p02 = 0 := by omega
  have ht3 : t3 = 0 := by omega
  have hp12 : p12 = 0 := by omega
  have ht4 : t4 = 0 := by omega
  subst hp01 ht2 hp02 ht3 hp12 ht4
  have hp05 : p05 = 1 := by omega
  have hp15 : p15 = 1 := by omega
  have hp25 : p25 = 1 := by omega
  subst hp05 hp15 hp25
  have hr0 : r0 = 9 := by omega
  have hr1 : r1 = 9 := by omega
  have hr2 : r2 = 9 := by omega
  have hr5 : r5 = 8 := by omega
  subst hr0 hr1 hr2 hr5
  exact ⟨by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma nat_profile1_solve {c0 r0 r1 r2 r5 k3 k4 k6 k7 p01 p02 p12 p05 p15 p25 t1 t2 t3 t4 : ℕ}
    (hk3 : k3 = 10) (hk4 : k4 = 10) (hk6 : k6 = 10) (hk7 : k7 = 10)
    (e01 : p01 + t1 + t2 = 1) (e02 : p02 + t1 + t3 = 1) (e12 : p12 + t1 + t4 = 1)
    (e05 : p05 + t2 + t3 = 1) (e15 : p15 + t2 + t4 = 1) (e25 : p25 + t3 + t4 = 1)
    (d0 : r0 + p01 + p02 + p05 + t1 + t2 + t3 = 11)
    (d1 : r1 + p01 + p12 + p15 + t1 + t2 + t4 = 11)
    (d2 : r2 + p02 + p12 + p25 + t1 + t3 + t4 = 11)
    (d5 : r5 + p05 + p15 + p25 + t2 + t3 + t4 = 11)
    (s91 : c0 + r0 + r1 + r2 + r5 + k3 + k4 + k6 + k7 + p01 + p02 + p12 + p05 + p15 + p25 +
      t1 + t2 + t3 + t4 = 91)
    (ht1 : t1 ≠ 1) (ht2 : t2 ≠ 1) (ht3 : t3 ≠ 1) (ht4 : t4 ≠ 1) :
    c0 = 13 ∧ r0 = 8 ∧ r1 = 8 ∧ r2 = 8 ∧ r5 = 8 ∧
    k3 = 10 ∧ k4 = 10 ∧ k6 = 10 ∧ k7 = 10 ∧
    p01 = 1 ∧ p02 = 1 ∧ p12 = 1 ∧ p05 = 1 ∧ p15 = 1 ∧ p25 = 1 ∧
    t1 = 0 ∧ t2 = 0 ∧ t3 = 0 ∧ t4 = 0 := by
  subst hk3 hk4 hk6 hk7
  have h1 : t1 = 0 := by omega
  have h2 : t2 = 0 := by omega
  have h3 : t3 = 0 := by omega
  have h4 : t4 = 0 := by omega
  subst h1 h2 h3 h4
  have hp01 : p01 = 1 := by omega
  have hp02 : p02 = 1 := by omega
  have hp12 : p12 = 1 := by omega
  have hp05 : p05 = 1 := by omega
  have hp15 : p15 = 1 := by omega
  have hp25 : p25 = 1 := by omega
  subst hp01 hp02 hp12 hp05 hp15 hp25
  have hr0 : r0 = 8 := by omega
  have hr1 : r1 = 8 := by omega
  have hr2 : r2 = 8 := by omega
  have hr5 : r5 = 8 := by omega
  subst hr0 hr1 hr2 hr5
  exact ⟨by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Exact Profile Dichotomy under `#L₂(3) = 0`:**
For any induced `H ≅ g8[915]` in a Conway-99 graph with no induced `L₂(3)`, either `G8915Profile1 H e`
(`[40, 6, 32, 13]`) holds, or after composing with an explicit automorphism `σ : g8915 ≃g g8915`,
`G8915Profile2 H (σ.trans e)` (`[40, 1, 3, 35, 12]` with unique triple `{0, 1, 2}`) holds. -/
theorem g8915_outer_profile_dichotomy (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    G8915Profile1 H e ∨ ∃ σ : g8915 ≃g g8915, G8915Profile2 H (σ.trans e) := by
  have heqs : ∀ e' : g8915 ≃g G.induce (H : Set V),
      (attachClass H e' {3}).card = 10 ∧ (attachClass H e' {4}).card = 10 ∧
      (attachClass H e' {6}).card = 10 ∧ (attachClass H e' {7}).card = 10 ∧
      (attachClass H e' {0, 1}).card + (attachClass H e' {0, 1, 2}).card + (attachClass H e' {0, 1, 5}).card = 1 ∧
      (attachClass H e' {0, 2}).card + (attachClass H e' {0, 1, 2}).card + (attachClass H e' {0, 2, 5}).card = 1 ∧
      (attachClass H e' {1, 2}).card + (attachClass H e' {0, 1, 2}).card + (attachClass H e' {1, 2, 5}).card = 1 ∧
      (attachClass H e' {0, 5}).card + (attachClass H e' {0, 1, 5}).card + (attachClass H e' {0, 2, 5}).card = 1 ∧
      (attachClass H e' {1, 5}).card + (attachClass H e' {0, 1, 5}).card + (attachClass H e' {1, 2, 5}).card = 1 ∧
      (attachClass H e' {2, 5}).card + (attachClass H e' {0, 2, 5}).card + (attachClass H e' {1, 2, 5}).card = 1 ∧
      (attachClass H e' {0}).card + (attachClass H e' {0, 1}).card + (attachClass H e' {0, 2}).card +
        (attachClass H e' {0, 5}).card + (attachClass H e' {0, 1, 2}).card +
        (attachClass H e' {0, 1, 5}).card + (attachClass H e' {0, 2, 5}).card = 11 ∧
      (attachClass H e' {1}).card + (attachClass H e' {0, 1}).card + (attachClass H e' {1, 2}).card +
        (attachClass H e' {1, 5}).card + (attachClass H e' {0, 1, 2}).card +
        (attachClass H e' {0, 1, 5}).card + (attachClass H e' {1, 2, 5}).card = 11 ∧
      (attachClass H e' {2}).card + (attachClass H e' {0, 2}).card + (attachClass H e' {1, 2}).card +
        (attachClass H e' {2, 5}).card + (attachClass H e' {0, 1, 2}).card +
        (attachClass H e' {0, 2, 5}).card + (attachClass H e' {1, 2, 5}).card = 11 ∧
      (attachClass H e' {5}).card + (attachClass H e' {0, 5}).card + (attachClass H e' {1, 5}).card +
        (attachClass H e' {2, 5}).card + (attachClass H e' {0, 1, 5}).card +
        (attachClass H e' {0, 2, 5}).card + (attachClass H e' {1, 2, 5}).card = 11 ∧
      (attachClass H e' ∅).card + (attachClass H e' {0}).card + (attachClass H e' {1}).card +
        (attachClass H e' {2}).card + (attachClass H e' {5}).card +
        (attachClass H e' {3}).card + (attachClass H e' {4}).card +
        (attachClass H e' {6}).card + (attachClass H e' {7}).card +
        (attachClass H e' {0, 1}).card + (attachClass H e' {0, 2}).card +
        (attachClass H e' {1, 2}).card + (attachClass H e' {0, 5}).card +
        (attachClass H e' {1, 5}).card + (attachClass H e' {2, 5}).card +
        (attachClass H e' {0, 1, 2}).card + (attachClass H e' {0, 1, 5}).card +
        (attachClass H e' {0, 2, 5}).card + (attachClass H e' {1, 2, 5}).card = 91 := by
    intro e'
    have hnb_eq : ∀ i : Fin 8,
        ((Finset.univ \ H).filter fun w => i ∈ attachSet e' w) =
          G.neighborFinset (e' i).1 \ H := fun i => by
      ext w
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        attachSet, SimpleGraph.mem_neighborFinset, G.adj_comm]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    have hcn_eq : ∀ i j : Fin 8,
        ((Finset.univ \ H).filter fun w => i ∈ attachSet e' w ∧ j ∈ attachSet e' w) =
          (G.neighborFinset (e' i).1 ∩ G.neighborFinset (e' j).1) \ H := fun i j => by
      ext w
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_inter, attachSet, SimpleGraph.mem_neighborFinset, G.adj_comm]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩⟩
    have hsum1 : ∀ i : Fin 8,
        ∑ k ∈ Finset.univ.filter (fun k : Fin 19 => i ∈ ext19Set k),
          (attachClass H e' (ext19Set k)).card =
          14 - (g8915.neighborFinset i).card := fun i => by
      rw [← outer_partition_sum_fin19 hG hNoL23 e' (fun S => i ∈ S), hnb_eq i,
        card_outer_nbhd hG e' i]
    have hsum2 : ∀ i j : Fin 8, i ∈ g8915Rim → j ∈ g8915Rim → i ≠ j →
        ∑ k ∈ Finset.univ.filter (fun k : Fin 19 => i ∈ ext19Set k ∧ j ∈ ext19Set k),
          (attachClass H e' (ext19Set k)).card = 1 := fun i j hi hj hij => by
      rw [← outer_partition_sum_fin19 hG hNoL23 e' (fun S => i ∈ S ∧ j ∈ S), hcn_eq i j,
        card_outer_cn_rim hG e' hi hj hij]
    have hsumAll : ∑ k : Fin 19, (attachClass H e' (ext19Set k)).card = 91 := by
      have h := outer_partition_sum_fin19 hG hNoL23 e' (fun _ => True)
      simp only [Finset.filter_true] at h
      rw [← h, card_outer_eq_91 hG e']
    -- All `Fin 19` filter identities (fast kernel reduction over `Fin 19`)
    have hf3 : Finset.univ.filter (fun k : Fin 19 => (3 : Fin 8) ∈ ext19Set k) = {5} := by decide
    have hf4 : Finset.univ.filter (fun k : Fin 19 => (4 : Fin 8) ∈ ext19Set k) = {6} := by decide
    have hf6 : Finset.univ.filter (fun k : Fin 19 => (6 : Fin 8) ∈ ext19Set k) = {7} := by decide
    have hf7 : Finset.univ.filter (fun k : Fin 19 => (7 : Fin 8) ∈ ext19Set k) = {8} := by decide
    have hf01 : Finset.univ.filter (fun k : Fin 19 => (0 : Fin 8) ∈ ext19Set k ∧ (1 : Fin 8) ∈ ext19Set k) =
        {9, 15, 16} := by decide
    have hf02 : Finset.univ.filter (fun k : Fin 19 => (0 : Fin 8) ∈ ext19Set k ∧ (2 : Fin 8) ∈ ext19Set k) =
        {10, 15, 17} := by decide
    have hf12 : Finset.univ.filter (fun k : Fin 19 => (1 : Fin 8) ∈ ext19Set k ∧ (2 : Fin 8) ∈ ext19Set k) =
        {11, 15, 18} := by decide
    have hf05 : Finset.univ.filter (fun k : Fin 19 => (0 : Fin 8) ∈ ext19Set k ∧ (5 : Fin 8) ∈ ext19Set k) =
        {12, 16, 17} := by decide
    have hf15 : Finset.univ.filter (fun k : Fin 19 => (1 : Fin 8) ∈ ext19Set k ∧ (5 : Fin 8) ∈ ext19Set k) =
        {13, 16, 18} := by decide
    have hf25 : Finset.univ.filter (fun k : Fin 19 => (2 : Fin 8) ∈ ext19Set k ∧ (5 : Fin 8) ∈ ext19Set k) =
        {14, 17, 18} := by decide
    have hf0 : Finset.univ.filter (fun k : Fin 19 => (0 : Fin 8) ∈ ext19Set k) =
        {1, 9, 10, 12, 15, 16, 17} := by decide
    have hf1 : Finset.univ.filter (fun k : Fin 19 => (1 : Fin 8) ∈ ext19Set k) =
        {2, 9, 11, 13, 15, 16, 18} := by decide
    have hf2 : Finset.univ.filter (fun k : Fin 19 => (2 : Fin 8) ∈ ext19Set k) =
        {3, 10, 11, 14, 15, 17, 18} := by decide
    have hf5 : Finset.univ.filter (fun k : Fin 19 => (5 : Fin 8) ∈ ext19Set k) =
        {4, 12, 13, 14, 16, 17, 18} := by decide
    have hd0 : (g8915.neighborFinset 0).card = 3 := by decide
    have hd1 : (g8915.neighborFinset 1).card = 3 := by decide
    have hd2 : (g8915.neighborFinset 2).card = 3 := by decide
    have hd5 : (g8915.neighborFinset 5).card = 3 := by decide
    have hd3 : (g8915.neighborFinset 3).card = 4 := by decide
    have hd4 : (g8915.neighborFinset 4).card = 4 := by decide
    have hd6 : (g8915.neighborFinset 6).card = 4 := by decide
    have hd7 : (g8915.neighborFinset 7).card = 4 := by decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hsum1 3; rw [hf3, hd3, Finset.sum_singleton, ext19Set_5] at h; exact h
    · have h := hsum1 4; rw [hf4, hd4, Finset.sum_singleton, ext19Set_6] at h; exact h
    · have h := hsum1 6; rw [hf6, hd6, Finset.sum_singleton, ext19Set_7] at h; exact h
    · have h := hsum1 7; rw [hf7, hd7, Finset.sum_singleton, ext19Set_8] at h; exact h
    · have h := hsum2 0 1 (by decide) (by decide) (by decide)
      rw [hf01] at h; repeat rw [Finset.sum_insert (by decide)] at h
      rw [Finset.sum_singleton, ext19Set_9, ext19Set_15, ext19Set_16] at h; omega
    · have h := hsum2 0 2 (by decide) (by decide) (by decide)
      rw [hf02] at h; repeat rw [Finset.sum_insert (by decide)] at h
      rw [Finset.sum_singleton, ext19Set_10, ext19Set_15, ext19Set_17] at h; omega
    · have h := hsum2 1 2 (by decide) (by decide) (by decide)
      rw [hf12] at h; repeat rw [Finset.sum_insert (by decide)] at h
      rw [Finset.sum_singleton, ext19Set_11, ext19Set_15, ext19Set_18] at h; omega
    · have h := hsum2 0 5 (by decide) (by decide) (by decide)
      rw [hf05] at h; repeat rw [Finset.sum_insert (by decide)] at h
      rw [Finset.sum_singleton, ext19Set_12, ext19Set_16, ext19Set_17] at h; omega
    · have h := hsum2 1 5 (by decide) (by decide) (by decide)
      rw [hf15] at h; repeat rw [Finset.sum_insert (by decide)] at h
      rw [Finset.sum_singleton, ext19Set_13, ext19Set_16, ext19Set_18] at h; omega
    · have h := hsum2 2 5 (by decide) (by decide) (by decide)
      rw [hf25] at h; repeat rw [Finset.sum_insert (by decide)] at h
      rw [Finset.sum_singleton, ext19Set_14, ext19Set_17, ext19Set_18] at h; omega
    · have h := hsum1 0; rw [hf0, hd0] at h
      repeat rw [Finset.sum_insert (by decide)] at h
      rw [Finset.sum_singleton, ext19Set_1, ext19Set_9, ext19Set_10, ext19Set_12,
        ext19Set_15, ext19Set_16, ext19Set_17] at h; omega
    · have h := hsum1 1; rw [hf1, hd1] at h
      repeat rw [Finset.sum_insert (by decide)] at h
      rw [Finset.sum_singleton, ext19Set_2, ext19Set_9, ext19Set_11, ext19Set_13,
        ext19Set_15, ext19Set_16, ext19Set_18] at h; omega
    · have h := hsum1 2; rw [hf2, hd2] at h
      repeat rw [Finset.sum_insert (by decide)] at h
      rw [Finset.sum_singleton, ext19Set_3, ext19Set_10, ext19Set_11, ext19Set_14,
        ext19Set_15, ext19Set_17, ext19Set_18] at h; omega
    · have h := hsum1 5; rw [hf5, hd5] at h
      repeat rw [Finset.sum_insert (by decide)] at h
      rw [Finset.sum_singleton, ext19Set_4, ext19Set_12, ext19Set_13, ext19Set_14,
        ext19Set_16, ext19Set_17, ext19Set_18] at h; omega
    · have huniv19 : (Finset.univ : Finset (Fin 19)) =
          {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18} := by decide
      rw [huniv19] at hsumAll
      repeat rw [Finset.sum_insert (by decide)] at hsumAll
      rw [Finset.sum_singleton, ext19Set_0, ext19Set_1, ext19Set_2, ext19Set_3, ext19Set_4,
        ext19Set_5, ext19Set_6, ext19Set_7, ext19Set_8, ext19Set_9, ext19Set_10, ext19Set_11,
        ext19Set_12, ext19Set_13, ext19Set_14, ext19Set_15, ext19Set_16, ext19Set_17,
        ext19Set_18] at hsumAll
      omega
  have hprof2_of_t012 : ∀ e' : g8915 ≃g G.induce (H : Set V),
      (attachClass H e' {0, 1, 2}).card = 1 → G8915Profile2 H e' := by
    intro e' ht
    obtain ⟨c3, c4, c6, c7, p01, p02, p12, p05, p15, p25, d0, d1, d2, d5, s91⟩ := heqs e'
    exact nat_profile2_solve c3 c4 c6 c7 p01 p02 p12 p05 p15 p25 d0 d1 d2 d5 s91 ht
  obtain ⟨c3, c4, c6, c7, p01, p02, p12, p05, p15, p25, d0, d1, d2, d5, s91⟩ := heqs e
  by_cases ht1 : (attachClass H e {0, 1, 2}).card = 1
  · exact Or.inr ⟨Iso.refl, hprof2_of_t012 (Iso.refl.trans e) (by simpa using ht1)⟩
  by_cases ht2 : (attachClass H e {0, 1, 5}).card = 1
  · refine Or.inr ⟨g8915AutSwapRow, hprof2_of_t012 (g8915AutSwapRow.trans e) ?_⟩
    rw [card_attachClass_comp_aut]
    have himg : ({0, 1, 2} : Finset (Fin 8)).image g8915AutSwapRow = {0, 1, 5} := by decide
    rw [himg]; exact ht2
  by_cases ht3 : (attachClass H e {0, 2, 5}).card = 1
  · refine Or.inr ⟨g8915AutTransp, hprof2_of_t012 (g8915AutTransp.trans e) ?_⟩
    rw [card_attachClass_comp_aut]
    have himg : ({0, 1, 2} : Finset (Fin 8)).image g8915AutTransp = {0, 2, 5} := by decide
    rw [himg]; exact ht3
  by_cases ht4 : (attachClass H e {1, 2, 5}).card = 1
  · refine Or.inr ⟨g8915AutRot, hprof2_of_t012 (g8915AutRot.trans e) ?_⟩
    rw [card_attachClass_comp_aut]
    have himg : ({0, 1, 2} : Finset (Fin 8)).image g8915AutRot = {1, 2, 5} := by decide
    rw [himg]; exact ht4
  exact Or.inl (nat_profile1_solve c3 c4 c6 c7 p01 p02 p12 p05 p15 p25 d0 d1 d2 d5 s91 ht1 ht2 ht3 ht4)

/-! ### Section 3: Zero-Computer Refutation of Profile 2 (`[40, 1, 3, 35, 12]`) -/

private lemma outer_cn_single_u (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) {x : V} (hx : x ∉ H) (u : Fin 8) :
    ((G.neighborFinset x \ H).filter fun v => u ∈ attachSet e v).card =
      (if u ∈ attachSet e x then 1 else 2) -
        (g8915.neighborFinset u ∩ attachSet e x).card := by
  have hEq_out : (G.neighborFinset x \ H).filter (fun v => u ∈ attachSet e v) =
      (G.neighborFinset x ∩ G.neighborFinset (e u).1) \ H := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, attachSet, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3.symm⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3.symm⟩
  have hEq_in : (G.neighborFinset x ∩ G.neighborFinset (e u).1 ∩ H).card =
      (g8915.neighborFinset u ∩ attachSet e x).card := by
    refine Finset.card_bij (fun y hy => e.symm ⟨y, (Finset.mem_inter.mp hy).2⟩) ?_ ?_ ?_
    · intro y hy
      obtain ⟨h12, hyH⟩ := Finset.mem_inter.mp hy
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h12
      have h1' : G.Adj x (e (e.symm ⟨y, hyH⟩)).1 := by
        simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h1
      have h2' : G.Adj (e u).1 (e (e.symm ⟨y, hyH⟩)).1 := by
        simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h2
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset g8915 _ _).mpr ((e_adj_iff e _ _).mp h2'),
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩⟩
    · intro _ _ _ _ h; exact congrArg Subtype.val (e.symm.injective h)
    · intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hk
      have h1' : G.Adj (e u).1 (e k).1 :=
        (e_adj_iff e u k).mpr ((SimpleGraph.mem_neighborFinset g8915 _ _).mp h1)
      have h2' : G.Adj x (e k).1 := (Finset.mem_filter.mp h2).2
      exact ⟨(e k).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h2',
         (SimpleGraph.mem_neighborFinset G _ _).mpr h1'⟩, (e k).2⟩, e.symm_apply_apply k⟩
  have hsplit := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_left : G.neighborFinset x ∩ G.neighborFinset (e u).1 ∩ H ⊆
      G.neighborFinset x ∩ G.neighborFinset (e u).1)
  have hsdiff : (G.neighborFinset x ∩ G.neighborFinset (e u).1) \
      (G.neighborFinset x ∩ G.neighborFinset (e u).1 ∩ H) =
      (G.neighborFinset x ∩ G.neighborFinset (e u).1) \ H := by
    ext y; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [hsdiff, ← hEq_out, hEq_in] at hsplit
  have hxu_ne : x ≠ (e u).1 := fun h => hx (h ▸ (e u).2)
  by_cases hu : u ∈ attachSet e x
  · simp only [hu, ↓reduceIte]
    rw [hG.srg.adj_common (Finset.mem_filter.mp hu).2] at hsplit; omega
  · simp only [hu, ↓reduceIte]
    have hnadj : ¬ G.Adj x (e u).1 := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [hG.srg.nonadj_common hxu_ne hnadj] at hsplit; omega

private lemma outer_attach_sum_eq (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) {x : V} (hx : x ∉ H) :
    ∑ v ∈ G.neighborFinset x \ H, (attachSet e v).card =
      ∑ u : Fin 8, ((if u ∈ attachSet e x then 1 else 2) -
        ((g8915.neighborFinset u) ∩ attachSet e x).card) := by
  have hswap : ∑ v ∈ G.neighborFinset x \ H, (attachSet e v).card =
      ∑ u : Fin 8, ((G.neighborFinset x \ H).filter fun v => u ∈ attachSet e v).card := by
    have h1 : ∀ v ∈ G.neighborFinset x \ H,
        (attachSet e v).card = ∑ u : Fin 8, if u ∈ attachSet e v then 1 else 0 := fun v _ => by
      rw [← Finset.card_filter]; congr 1; ext u; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.card_filter]
  rw [hswap]
  exact Finset.sum_congr rfl fun u _ => outer_cn_single_u hG e hx u

private lemma card_nbhd_sdiff_H (hG : IsConway99 G) {H : Finset V}
    (e : g8915 ≃g G.induce (H : Set V)) (x : V) :
    (G.neighborFinset x \ H).card = 14 - (attachSet e x).card := by
  have hsub : G.neighborFinset x ∩ H ⊆ G.neighborFinset x := Finset.inter_subset_left
  have h := Finset.card_sdiff_add_card_eq_card hsub
  have hsdiff : G.neighborFinset x \ (G.neighborFinset x ∩ H) = G.neighborFinset x \ H := by
    ext y; simp
  rw [hsdiff, ← card_attachSet_eq e x, hG.srg.deg x] at h
  omega

/-- **Exact Profile-2 `W₀`-Degree & Inner-Edge Sum Identity (`2 e₀₀ = 2 + 2 z`):**
In Profile 2 (`G8915Profile2 H e`), letting `W₀ = attachClass H e ∅`, `w₀₁₂` the unique
`{0, 1, 2}`-vertex, and `w₀₅, w₁₅, w₂₅` the unique `{0, 5}, {1, 5}, {2, 5}`-vertices:
- `|N(w₀₁₂) ∩ W₀| = 7`, `w₀₁₂ ≁ w₀₅`, `w₀₁₂ ≁ w₁₅`,
- `|N(w₀₅) ∩ W₀| = |N(w₁₅) ∩ W₀| = 4 + 1_{w₀₅ ~ w₁₅}`,
- `|N(w₂₅) ∩ W₀| = 4`, and
- `∑_{x ∈ W₀} |N(x) ∩ W₀| = 2 + 2 · 1_{w₀₅ ~ w₁₅}` (forcing `e(W₀, W₀) ∈ {1, 2}`). -/
theorem g8915_profile2_w0_inner_edge_sum (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V))
    (hP2 : G8915Profile2 H e)
    {w012 w05 w15 w25 : V}
    (hw012 : w012 ∈ attachClass H e {0, 1, 2})
    (hw05 : w05 ∈ attachClass H e {0, 5})
    (hw15 : w15 ∈ attachClass H e {1, 5})
    (hw25 : w25 ∈ attachClass H e {2, 5}) :
    (G.neighborFinset w012 ∩ attachClass H e ∅).card = 7 ∧
    ¬ G.Adj w012 w05 ∧ ¬ G.Adj w012 w15 ∧
    (G.neighborFinset w05 ∩ attachClass H e ∅).card = 4 + (if G.Adj w05 w15 then 1 else 0) ∧
    (G.neighborFinset w15 ∩ attachClass H e ∅).card = 4 + (if G.Adj w05 w15 then 1 else 0) ∧
    (G.neighborFinset w25 ∩ attachClass H e ∅).card = 4 ∧
    ∑ x ∈ attachClass H e ∅, (G.neighborFinset x ∩ attachClass H e ∅).card =
      2 + 2 * (if G.Adj w05 w15 then 1 else 0) := by
  let W0 := attachClass H e ∅
  have hW0_card : W0.card = 12 := hP2.1
  have hw012_H : w012 ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw012).1).2
  have hw05_H : w05 ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw05).1).2
  have hw15_H : w15 ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw15).1).2
  have hw25_H : w25 ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw25).1).2
  have hs012 : attachSet e w012 = {0, 1, 2} := (Finset.mem_filter.mp hw012).2
  have hs05 : attachSet e w05 = {0, 5} := (Finset.mem_filter.mp hw05).2
  have hs15 : attachSet e w15 = {1, 5} := (Finset.mem_filter.mp hw15).2
  have hs25 : attachSet e w25 = {2, 5} := (Finset.mem_filter.mp hw25).2
  have huniq : ∀ {S : Finset (Fin 8)} {x y : V},
      (attachClass H e S).card = 1 → x ∈ attachClass H e S → y ∈ attachClass H e S → y = x := by
    intro S x y h1 hx hy
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
    rw [hz, Finset.mem_singleton] at hx hy
    exact hy.trans hx.symm
  have hmulti_eq : ∀ v : V, v ∉ H → 2 ≤ (attachSet e v).card →
      v = w012 ∨ v = w05 ∨ v = w15 ∨ v = w25 := by
    intro v hvH hge2
    have hv19 := g8915_attachSet_mem_valid19_of_no_l23 hG hNoL23 e hvH
    have hvOut : v ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvH⟩
    have hEq := ext19Set_ext19Idx_of_mem hv19
    generalize hk : ext19Idx (attachSet e v) = k at hEq
    have hS : attachSet e v = ext19Set k := hEq.symm
    fin_cases k
    -- `k = 0..8`: `card ≤ 1`
    · rw [hS] at hge2; simp [ext19Set] at hge2
    · rw [hS] at hge2; simp [ext19Set] at hge2
    · rw [hS] at hge2; simp [ext19Set] at hge2
    · rw [hS] at hge2; simp [ext19Set] at hge2
    · rw [hS] at hge2; simp [ext19Set] at hge2
    · rw [hS] at hge2; simp [ext19Set] at hge2
    · rw [hS] at hge2; simp [ext19Set] at hge2
    · rw [hS] at hge2; simp [ext19Set] at hge2
    · rw [hS] at hge2; simp [ext19Set] at hge2
    -- `k = 9, 10, 11`: empty pairs in Profile 2
    · exfalso; exact Finset.notMem_empty v (Finset.card_eq_zero.mp hP2.2.2.2.2.2.2.2.2.2.1 ▸
        Finset.mem_filter.mpr ⟨hvOut, hS⟩)
    · exfalso; exact Finset.notMem_empty v (Finset.card_eq_zero.mp hP2.2.2.2.2.2.2.2.2.2.2.1 ▸
        Finset.mem_filter.mpr ⟨hvOut, hS⟩)
    · exfalso; exact Finset.notMem_empty v (Finset.card_eq_zero.mp hP2.2.2.2.2.2.2.2.2.2.2.2.1 ▸
        Finset.mem_filter.mpr ⟨hvOut, hS⟩)
    -- `k = 12, 13, 14`: `{0, 5}, {1, 5}, {2, 5}`
    · exact Or.inr (Or.inl (huniq hP2.2.2.2.2.2.2.2.2.2.2.2.2.1 hw05
        (Finset.mem_filter.mpr ⟨hvOut, hS⟩)))
    · exact Or.inr (Or.inr (Or.inl (huniq hP2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hw15
        (Finset.mem_filter.mpr ⟨hvOut, hS⟩))))
    · exact Or.inr (Or.inr (Or.inr (huniq hP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hw25
        (Finset.mem_filter.mpr ⟨hvOut, hS⟩))))
    -- `k = 15`: unique triple `{0, 1, 2}`
    · exact Or.inl (huniq hP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hw012
        (Finset.mem_filter.mpr ⟨hvOut, hS⟩))
    -- `k = 16, 17, 18`: empty triples
    · exfalso; exact Finset.notMem_empty v (Finset.card_eq_zero.mp
        hP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ Finset.mem_filter.mpr ⟨hvOut, hS⟩)
    · exfalso; exact Finset.notMem_empty v (Finset.card_eq_zero.mp
        hP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ Finset.mem_filter.mpr ⟨hvOut, hS⟩)
    · exfalso; exact Finset.notMem_empty v (Finset.card_eq_zero.mp
        hP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ Finset.mem_filter.mpr ⟨hvOut, hS⟩)
  have hne_012_05 : w012 ≠ w05 := fun h => by
    have := congrArg (attachSet e) h; rw [hs012, hs05] at this
    exact (by decide : ({0, 1, 2} : Finset (Fin 8)) ≠ {0, 5}) this
  have hne_012_15 : w012 ≠ w15 := fun h => by
    have := congrArg (attachSet e) h; rw [hs012, hs15] at this
    exact (by decide : ({0, 1, 2} : Finset (Fin 8)) ≠ {1, 5}) this
  have hne_012_25 : w012 ≠ w25 := fun h => by
    have := congrArg (attachSet e) h; rw [hs012, hs25] at this
    exact (by decide : ({0, 1, 2} : Finset (Fin 8)) ≠ {2, 5}) this
  have hne_05_15 : w05 ≠ w15 := fun h => by
    have := congrArg (attachSet e) h; rw [hs05, hs15] at this
    exact (by decide : ({0, 5} : Finset (Fin 8)) ≠ {1, 5}) this
  have hne_05_25 : w05 ≠ w25 := fun h => by
    have := congrArg (attachSet e) h; rw [hs05, hs25] at this
    exact (by decide : ({0, 5} : Finset (Fin 8)) ≠ {2, 5}) this
  have hne_15_25 : w15 ≠ w25 := fun h => by
    have := congrArg (attachSet e) h; rw [hs15, hs25] at this
    exact (by decide : ({1, 5} : Finset (Fin 8)) ≠ {2, 5}) this
  -- Pointwise identity for ANY `x ∉ H`
  have hpointwise : ∀ x : V, x ∉ H →
      (∑ v ∈ G.neighborFinset x \ H, (attachSet e v).card) + (G.neighborFinset x ∩ W0).card =
        (G.neighborFinset x \ H).card +
          (2 * (if G.Adj x w012 then 1 else 0) +
           (if G.Adj x w05 then 1 else 0) +
           (if G.Adj x w15 then 1 else 0) +
           (if G.Adj x w25 then 1 else 0)) := by
    intro x _
    have hW0_eq : G.neighborFinset x ∩ W0 =
        (G.neighborFinset x \ H).filter (fun v => (attachSet e v).card = 0) := by
      ext v
      simp only [W0, attachClass, Finset.mem_inter, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and, Finset.card_eq_zero]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    have hsum_term : ∀ v ∈ G.neighborFinset x \ H,
        (attachSet e v).card + (if (attachSet e v).card = 0 then 1 else 0) =
          1 + (if v = w012 then 2 else 0) + (if v = w05 then 1 else 0) +
              (if v = w15 then 1 else 0) + (if v = w25 then 1 else 0) := by
      intro v hv
      have hvH : v ∉ H := (Finset.mem_sdiff.mp hv).2
      by_cases h0 : (attachSet e v).card = 0
      · have hn1 : v ≠ w012 := fun h => by rw [h, hs012] at h0; revert h0; decide
        have hn2 : v ≠ w05 := fun h => by rw [h, hs05] at h0; revert h0; decide
        have hn3 : v ≠ w15 := fun h => by rw [h, hs15] at h0; revert h0; decide
        have hn4 : v ≠ w25 := fun h => by rw [h, hs25] at h0; revert h0; decide
        simp [h0, hn1, hn2, hn3, hn4]
      · by_cases h1 : (attachSet e v).card = 1
        · have hn1 : v ≠ w012 := fun h => by rw [h, hs012] at h1; revert h1; decide
          have hn2 : v ≠ w05 := fun h => by rw [h, hs05] at h1; revert h1; decide
          have hn3 : v ≠ w15 := fun h => by rw [h, hs15] at h1; revert h1; decide
          have hn4 : v ≠ w25 := fun h => by rw [h, hs25] at h1; revert h1; decide
          simp [h1, hn1, hn2, hn3, hn4]
        · rcases hmulti_eq v hvH (by omega) with hv | hv | hv | hv
          · rw [hv]; have hc : (attachSet e w012).card = 3 := by rw [hs012]; decide
            simp [hc, hne_012_05, hne_012_15, hne_012_25]
          · rw [hv]; have hc : (attachSet e w05).card = 2 := by rw [hs05]; decide
            simp [hc, hne_012_05.symm, hne_05_15, hne_05_25]
          · rw [hv]; have hc : (attachSet e w15).card = 2 := by rw [hs15]; decide
            simp [hc, hne_012_15.symm, hne_05_15.symm, hne_15_25]
          · rw [hv]; have hc : (attachSet e w25).card = 2 := by rw [hs25]; decide
            simp [hc, hne_012_25.symm, hne_05_25.symm, hne_15_25.symm]
    have hadd := Finset.sum_congr rfl hsum_term
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hadd
    have hind : ∀ (y : V) (hyH : y ∉ H) (c : ℕ),
        (∑ v ∈ G.neighborFinset x \ H, if v = y then c else 0) =
          if G.Adj x y then c else 0 := fun y hyH c => by
      rw [Finset.sum_ite_eq']
      by_cases hadj : G.Adj x y
      · have hm : y ∈ G.neighborFinset x \ H :=
          Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hyH⟩
        simp [hadj, hm]
      · have hm : y ∉ G.neighborFinset x \ H := fun h =>
          hadj ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp h).1)
        simp [hadj, hm]
    rw [← Finset.card_filter, ← hW0_eq, hind w012 hw012_H 2, hind w05 hw05_H 1,
      hind w15 hw15_H 1, hind w25 hw25_H 1] at hadd
    by_cases ha : G.Adj x w012 <;> simp [ha] at hadd ⊢ <;> omega
  -- Forced non-adjacencies among `{w012, w05, w15, w25}`
  have hna_012_05 : ¬ G.Adj w012 w05 := by
    intro hadj
    have h0 := outer_cn_single_u hG e hw012_H 0
    rw [hs012] at h0
    have hz : ((if (0 : Fin 8) ∈ ({0, 1, 2} : Finset (Fin 8)) then 1 else 2) -
        (g8915.neighborFinset 0 ∩ {0, 1, 2}).card) = 0 := by decide
    rw [hz] at h0
    have hm : w05 ∈ (G.neighborFinset w012 \ H).filter (fun v => (0 : Fin 8) ∈ attachSet e v) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hw05_H⟩,
         by rw [hs05]; decide⟩
    have hpos := Finset.card_pos.mpr ⟨w05, hm⟩
    omega
  have hna_012_15 : ¬ G.Adj w012 w15 := by
    intro hadj
    have h1 := outer_cn_single_u hG e hw012_H 1
    rw [hs012] at h1
    have hz : ((if (1 : Fin 8) ∈ ({0, 1, 2} : Finset (Fin 8)) then 1 else 2) -
        (g8915.neighborFinset 1 ∩ {0, 1, 2}).card) = 0 := by decide
    rw [hz] at h1
    have hm : w15 ∈ (G.neighborFinset w012 \ H).filter (fun v => (1 : Fin 8) ∈ attachSet e v) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hw15_H⟩,
         by rw [hs15]; decide⟩
    have hpos := Finset.card_pos.mpr ⟨w15, hm⟩
    omega
  have hna_25_hit : ∀ {v : V} (hvH : v ∉ H),
      ((2 : Fin 8) ∈ attachSet e v ∨ (5 : Fin 8) ∈ attachSet e v) → ¬ G.Adj w25 v := by
    intro v hvH h25 hadj
    rcases h25 with h2 | h5
    · have h0 := outer_cn_single_u hG e hw25_H 2
      rw [hs25] at h0
      have hz : ((if (2 : Fin 8) ∈ ({2, 5} : Finset (Fin 8)) then 1 else 2) -
          (g8915.neighborFinset 2 ∩ {2, 5}).card) = 0 := by decide
      rw [hz] at h0
      have hm : v ∈ (G.neighborFinset w25 \ H).filter (fun x => (2 : Fin 8) ∈ attachSet e x) :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hvH⟩, h2⟩
      have hpos := Finset.card_pos.mpr ⟨v, hm⟩; omega
    · have h0 := outer_cn_single_u hG e hw25_H 5
      rw [hs25] at h0
      have hz : ((if (5 : Fin 8) ∈ ({2, 5} : Finset (Fin 8)) then 1 else 2) -
          (g8915.neighborFinset 5 ∩ {2, 5}).card) = 0 := by decide
      rw [hz] at h0
      have hm : v ∈ (G.neighborFinset w25 \ H).filter (fun x => (5 : Fin 8) ∈ attachSet e x) :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hvH⟩, h5⟩
      have hpos := Finset.card_pos.mpr ⟨v, hm⟩; omega
  have hna_012_25 : ¬ G.Adj w012 w25 := fun h =>
    hna_25_hit hw012_H (Or.inl (by rw [hs012]; decide)) h.symm
  have hna_05_25 : ¬ G.Adj w05 w25 := fun h =>
    hna_25_hit hw05_H (Or.inr (by rw [hs05]; decide)) h.symm
  have hna_15_25 : ¬ G.Adj w15 w25 := fun h =>
    hna_25_hit hw15_H (Or.inr (by rw [hs15]; decide)) h.symm
  -- Exact `W₀`-degrees of `w012`, `w05`, `w15`, `w25`
  have hd_w012 : (G.neighborFinset w012 ∩ W0).card = 7 := by
    have hp := hpointwise w012 hw012_H
    rw [outer_attach_sum_eq hG e hw012_H, card_nbhd_sdiff_H hG e w012, hs012] at hp
    have hs4 : ∑ u : Fin 8, ((if u ∈ ({0, 1, 2} : Finset (Fin 8)) then 1 else 2) -
        (g8915.neighborFinset u ∩ {0, 1, 2}).card) = 4 := by decide
    have hc3 : ({0, 1, 2} : Finset (Fin 8)).card = 3 := by decide
    rw [hs4, hc3] at hp
    simp only [G.loopless.irrefl, hna_012_05, hna_012_15, hna_012_25, ↓reduceIte] at hp
    omega
  have hd_w25 : (G.neighborFinset w25 ∩ W0).card = 4 := by
    have hp := hpointwise w25 hw25_H
    rw [outer_attach_sum_eq hG e hw25_H, card_nbhd_sdiff_H hG e w25, hs25] at hp
    have hs8 : ∑ u : Fin 8, ((if u ∈ ({2, 5} : Finset (Fin 8)) then 1 else 2) -
        (g8915.neighborFinset u ∩ {2, 5}).card) = 8 := by decide
    have hc2 : ({2, 5} : Finset (Fin 8)).card = 2 := by decide
    rw [hs8, hc2] at hp
    have h1 : ¬ G.Adj w25 w012 := fun h => hna_012_25 h.symm
    have h2 : ¬ G.Adj w25 w05 := fun h => hna_05_25 h.symm
    have h3 : ¬ G.Adj w25 w15 := fun h => hna_15_25 h.symm
    simp only [G.loopless.irrefl, h1, h2, h3, ↓reduceIte] at hp
    omega
  have hd_w05 : (G.neighborFinset w05 ∩ W0).card = 4 + (if G.Adj w05 w15 then 1 else 0) := by
    have hp := hpointwise w05 hw05_H
    rw [outer_attach_sum_eq hG e hw05_H, card_nbhd_sdiff_H hG e w05, hs05] at hp
    have hs8 : ∑ u : Fin 8, ((if u ∈ ({0, 5} : Finset (Fin 8)) then 1 else 2) -
        (g8915.neighborFinset u ∩ {0, 5}).card) = 8 := by decide
    have hc2 : ({0, 5} : Finset (Fin 8)).card = 2 := by decide
    rw [hs8, hc2] at hp
    have h1 : ¬ G.Adj w05 w012 := fun h => hna_012_05 h.symm
    simp only [G.loopless.irrefl, h1, hna_05_25, ↓reduceIte] at hp
    omega
  have hd_w15 : (G.neighborFinset w15 ∩ W0).card = 4 + (if G.Adj w05 w15 then 1 else 0) := by
    have hp := hpointwise w15 hw15_H
    rw [outer_attach_sum_eq hG e hw15_H, card_nbhd_sdiff_H hG e w15, hs15] at hp
    have hs8 : ∑ u : Fin 8, ((if u ∈ ({1, 5} : Finset (Fin 8)) then 1 else 2) -
        (g8915.neighborFinset u ∩ {1, 5}).card) = 8 := by decide
    have hc2 : ({1, 5} : Finset (Fin 8)).card = 2 := by decide
    rw [hs8, hc2] at hp
    have h1 : ¬ G.Adj w15 w012 := fun h => hna_012_15 h.symm
    have hsym : G.Adj w15 w05 ↔ G.Adj w05 w15 := G.adj_comm w15 w05
    simp only [G.loopless.irrefl, h1, hna_15_25, hsym, ↓reduceIte] at hp
    omega
  -- Sum the pointwise identity over all `12` vertices `x ∈ W0`!
  have hW0_pt : ∀ x ∈ W0,
      2 + (G.neighborFinset x ∩ W0).card =
        2 * (if G.Adj x w012 then 1 else 0) +
        (if G.Adj x w05 then 1 else 0) +
        (if G.Adj x w15 then 1 else 0) +
        (if G.Adj x w25 then 1 else 0) := by
    intro x hx
    have hxH : x ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
    have hsx : attachSet e x = ∅ := (Finset.mem_filter.mp hx).2
    have hp := hpointwise x hxH
    rw [outer_attach_sum_eq hG e hxH, card_nbhd_sdiff_H hG e x, hsx] at hp
    have hs16 : ∑ u : Fin 8, ((if u ∈ (∅ : Finset (Fin 8)) then 1 else 2) -
        (g8915.neighborFinset u ∩ ∅).card) = 16 := by decide
    rw [hs16, Finset.card_empty] at hp
    omega
  have hW0_sum := Finset.sum_congr rfl hW0_pt
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hW0_card,
    ← Finset.mul_sum] at hW0_sum
  have hcount_adj : ∀ y : V,
      (∑ x ∈ W0, if G.Adj x y then 1 else 0) = (G.neighborFinset y ∩ W0).card := fun y => by
    rw [← Finset.card_filter]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm]
    exact and_comm
  rw [hcount_adj w012, hcount_adj w05, hcount_adj w15, hcount_adj w25,
    hd_w012, hd_w05, hd_w15, hd_w25] at hW0_sum
  refine ⟨hd_w012, hna_012_05, hna_012_15, hd_w05, hd_w15, hd_w25, ?_⟩
  dsimp only [W0] at hW0_sum
  omega

/-- **Unconditional Zero-Computer Refutation of Profile 2 (`[40, 1, 3, 35, 12]`):**
No Conway-99 graph with `#L₂(3) = 0` can realize Profile 2 around an induced `g8[915]`. -/
theorem g8915_profile2_impossible (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V))
    (hP2 : G8915Profile2 H e) :
    False := by
  let W0 := attachClass H e ∅
  obtain ⟨w012, hw012_eq⟩ := Finset.card_eq_one.mp hP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨w05, hw05_eq⟩ := Finset.card_eq_one.mp hP2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨w15, hw15_eq⟩ := Finset.card_eq_one.mp hP2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨w25, hw25_eq⟩ := Finset.card_eq_one.mp hP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw012 : w012 ∈ attachClass H e {0, 1, 2} := by rw [hw012_eq]; simp
  have hw05 : w05 ∈ attachClass H e {0, 5} := by rw [hw05_eq]; simp
  have hw15 : w15 ∈ attachClass H e {1, 5} := by rw [hw15_eq]; simp
  have hw25 : w25 ∈ attachClass H e {2, 5} := by rw [hw25_eq]; simp
  obtain ⟨hd_w012, hna_012_05, hna_012_15, hd_w05, hd_w15, _, hW0_sum⟩ :=
    g8915_profile2_w0_inner_edge_sum hG hNoL23 e hP2 hw012 hw05 hw15 hw25
  change (G.neighborFinset w012 ∩ W0).card = 7 at hd_w012
  change ∑ x ∈ W0, (G.neighborFinset x ∩ W0).card = 2 + 2 * (if G.Adj w05 w15 then 1 else 0) at hW0_sum
  have hs012 : attachSet e w012 = {0, 1, 2} := (Finset.mem_filter.mp hw012).2
  have hs05 : attachSet e w05 = {0, 5} := (Finset.mem_filter.mp hw05).2
  have hs15 : attachSet e w15 = {1, 5} := (Finset.mem_filter.mp hw15).2
  have hw012_H : w012 ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw012).1).2
  have hW0_card : W0.card = 12 := hP2.1
  let W0' := G.neighborFinset w012 ∩ W0
  by_cases hadj : G.Adj w05 w15
  · -- **Case 2b (`z = 1`, `w05 ~ w15`):** `A ∩ B = ∅`, `|W0' ∩ A| ≤ 1`, `|W0' ∩ B| ≤ 1` ⇒ `8 ≤ 5`!
    simp only [hadj, ↓reduceIte] at hd_w05 hd_w15
    let A := G.neighborFinset w05 ∩ W0
    let B := G.neighborFinset w15 ∩ W0
    have hA5 : A.card = 5 := hd_w05
    have hB5 : B.card = 5 := hd_w15
    have h5_05 : G.Adj w05 (e 5).1 :=
      (Finset.mem_filter.mp (by rw [hs05]; decide : (5 : Fin 8) ∈ attachSet e w05)).2
    have h5_15 : G.Adj w15 (e 5).1 :=
      (Finset.mem_filter.mp (by rw [hs15]; decide : (5 : Fin 8) ∈ attachSet e w15)).2
    have hAB_disj : Disjoint A B := by
      refine Finset.disjoint_left.mpr fun u huA huB => ?_
      have huH : u ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp huA).2).1).2
      have hne : u ≠ (e 5).1 := fun h => huH (h ▸ (e 5).2)
      have hsub : ({u, (e 5).1} : Finset V) ⊆ G.neighborFinset w05 ∩ G.neighborFinset w15 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp huA).1, (Finset.mem_inter.mp huB).1⟩
        · exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h5_05,
             (SimpleGraph.mem_neighborFinset G _ _).mpr h5_15⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hne, hG.srg.adj_common hadj] at hle
      omega
    have hne_012_05 : w012 ≠ w05 := fun h => by
      have := congrArg (attachSet e) h; rw [hs012, hs05] at this
      exact (by decide : ({0, 1, 2} : Finset (Fin 8)) ≠ {0, 5}) this
    have hne_012_15 : w012 ≠ w15 := fun h => by
      have := congrArg (attachSet e) h; rw [hs012, hs15] at this
      exact (by decide : ({0, 1, 2} : Finset (Fin 8)) ≠ {1, 5}) this
    have h0_012 : G.Adj w012 (e 0).1 :=
      (Finset.mem_filter.mp (by rw [hs012]; decide : (0 : Fin 8) ∈ attachSet e w012)).2
    have h0_05 : G.Adj w05 (e 0).1 :=
      (Finset.mem_filter.mp (by rw [hs05]; decide : (0 : Fin 8) ∈ attachSet e w05)).2
    have h1_012 : G.Adj w012 (e 1).1 :=
      (Finset.mem_filter.mp (by rw [hs012]; decide : (1 : Fin 8) ∈ attachSet e w012)).2
    have h1_15 : G.Adj w15 (e 1).1 :=
      (Finset.mem_filter.mp (by rw [hs15]; decide : (1 : Fin 8) ∈ attachSet e w15)).2
    have hWA_le1 : (W0' ∩ A).card ≤ 1 := by
      have hsub : insert (e 0).1 (W0' ∩ A) ⊆ G.neighborFinset w012 ∩ G.neighborFinset w05 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxI
        · exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h0_012,
             (SimpleGraph.mem_neighborFinset G _ _).mpr h0_05⟩
        · exact Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hxI).1).1,
             (Finset.mem_inter.mp (Finset.mem_inter.mp hxI).2).1⟩
      have hnot : (e 0).1 ∉ W0' ∩ A := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp h).1).2).1).2 (e 0).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, hG.srg.nonadj_common hne_012_05 hna_012_05] at hle
      omega
    have hWB_le1 : (W0' ∩ B).card ≤ 1 := by
      have hsub : insert (e 1).1 (W0' ∩ B) ⊆ G.neighborFinset w012 ∩ G.neighborFinset w15 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxI
        · exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h1_012,
             (SimpleGraph.mem_neighborFinset G _ _).mpr h1_15⟩
        · exact Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hxI).1).1,
             (Finset.mem_inter.mp (Finset.mem_inter.mp hxI).2).1⟩
      have hnot : (e 1).1 ∉ W0' ∩ B := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp h).1).2).1).2 (e 1).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, hG.srg.nonadj_common hne_012_15 hna_012_15] at hle
      omega
    have hAsdiff : 4 ≤ (A \ W0').card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right : W0' ∩ A ⊆ A)
      have hs : A \ (W0' ∩ A) = A \ W0' := by ext x; simp
      rw [hs, hA5] at h; omega
    have hBsdiff : 4 ≤ (B \ W0').card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right : W0' ∩ B ⊆ B)
      have hs : B \ (W0' ∩ B) = B \ W0' := by ext x; simp
      rw [hs, hB5] at h; omega
    have hsub_rem : (A \ W0') ∪ (B \ W0') ⊆ W0 \ W0' := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxA | hxB
      · exact Finset.mem_sdiff.mpr
          ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hxA).1).2, (Finset.mem_sdiff.mp hxA).2⟩
      · exact Finset.mem_sdiff.mpr
          ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hxB).1).2, (Finset.mem_sdiff.mp hxB).2⟩
    have hrem5 : (W0 \ W0').card = 5 := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right : W0' ⊆ W0)
      rw [hW0_card] at h
      change (W0 \ W0').card + (G.neighborFinset w012 ∩ W0).card = 12 at h
      omega
    have hle := Finset.card_le_card hsub_rem
    rw [Finset.card_union_of_disjoint (hAB_disj.mono Finset.sdiff_subset Finset.sdiff_subset),
      hrem5] at hle
    omega
  · -- **Case 2a (`z = 0`, `w05 ≁ w15`):** `∑_{x ∈ W0} |N(x) ∩ W0| = 2`, whereas `N(w012) ≅ 7 K₂` forces `≥ 4`!
    simp only [hadj, ↓reduceIte] at hW0_sum
    let N := G.neighborFinset w012
    have hmate_ex : ∀ x ∈ N, ∃ y : V, y ∈ N ∧ G.Adj x y ∧
        ∀ z : V, z ∈ N → G.Adj x z → z = y := by
      intro x hx
      have h1 := hG.srg.adj_common ((SimpleGraph.mem_neighborFinset G _ _).mp hx)
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp h1
      have hym : y ∈ G.neighborFinset w012 ∩ G.neighborFinset x := by rw [hy_eq]; simp
      obtain ⟨hyN, hyx⟩ := Finset.mem_inter.mp hym
      refine ⟨y, hyN, (SimpleGraph.mem_neighborFinset G _ _).mp hyx, fun z hzN hxz => ?_⟩
      have hzm : z ∈ G.neighborFinset w012 ∩ G.neighborFinset x :=
        Finset.mem_inter.mpr ⟨hzN, (SimpleGraph.mem_neighborFinset G _ _).mpr hxz⟩
      rw [hy_eq, Finset.mem_singleton] at hzm
      exact hzm
    classical
    let mate : V → V := fun x => if h : x ∈ N then (hmate_ex x h).choose else x
    have hmate_spec : ∀ x ∈ N, mate x ∈ N ∧ G.Adj x (mate x) := fun x hx => by
      have hm : mate x = (hmate_ex x hx).choose := dite_eq_left_of_eq_true (eq_true hx)
      rw [hm]; exact ⟨(hmate_ex x hx).choose_spec.1, (hmate_ex x hx).choose_spec.2.1⟩
    have hmate_uniq : ∀ x ∈ N, ∀ z ∈ N, G.Adj x z → z = mate x := fun x hx z hz hxz => by
      have hm : mate x = (hmate_ex x hx).choose := dite_eq_left_of_eq_true (eq_true hx)
      rw [hm]; exact (hmate_ex x hx).choose_spec.2.2 z hz hxz
    have hmate_invol : ∀ x ∈ N, mate (mate x) = x := fun x hx =>
      (hmate_uniq (mate x) (hmate_spec x hx).1 x hx (hmate_spec x hx).2.symm).symm
    have hv2_card : ((N \ H).filter fun v => (2 : Fin 8) ∈ attachSet e v).card = 1 := by
      have h := outer_cn_single_u hG e hw012_H 2
      rw [hs012] at h
      have h1 : ((if (2 : Fin 8) ∈ ({0, 1, 2} : Finset (Fin 8)) then 1 else 2) -
          (g8915.neighborFinset 2 ∩ {0, 1, 2}).card) = 1 := by decide
      rw [h1] at h; exact h
    obtain ⟨v2, hv2_eq⟩ := Finset.card_eq_one.mp hv2_card
    have hv2_mem : v2 ∈ (N \ H).filter fun v => (2 : Fin 8) ∈ attachSet e v := by rw [hv2_eq]; simp
    obtain ⟨hv2_NH, hv2_2⟩ := Finset.mem_filter.mp hv2_mem
    have hv2_N : v2 ∈ N := (Finset.mem_sdiff.mp hv2_NH).1
    have hv2_adj_e2 : G.Adj v2 (e 2).1 := (Finset.mem_filter.mp hv2_2).2
    have he2_N : (e 2).1 ∈ N := (SimpleGraph.mem_neighborFinset G _ _).mpr
      (Finset.mem_filter.mp (by rw [hs012]; decide : (2 : Fin 8) ∈ attachSet e w012)).2
    have hmate_v2 : mate v2 = (e 2).1 := (hmate_uniq v2 hv2_N (e 2).1 he2_N hv2_adj_e2).symm
    have hNH_card : (N \ H).card = 11 := by
      rw [card_nbhd_sdiff_H hG e w012, hs012]; decide
    have hv2_not_W0' : v2 ∉ W0' := fun h => by
      have hs : attachSet e v2 = ∅ := (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2
      rw [hs] at hv2_2; exact Finset.notMem_empty _ hv2_2
    have hins_sub : insert v2 W0' ⊆ N \ H := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxW
      · exact hv2_NH
      · exact Finset.mem_sdiff.mpr
          ⟨(Finset.mem_inter.mp hxW).1,
           (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hxW).2).1).2⟩
    let U3 := (N \ H) \ insert v2 W0'
    have hU3_card : U3.card = 3 := by
      have h := Finset.card_sdiff_add_card_eq_card hins_sub
      rw [Finset.card_insert_of_notMem hv2_not_W0', hNH_card] at h
      change U3.card + ((G.neighborFinset w012 ∩ W0).card + 1) = 11 at h
      omega
    have hmate_in : ∀ x ∈ W0', mate x ∈ U3 ∨ mate x ∈ W0' := by
      intro x hx
      have hxN : x ∈ N := (Finset.mem_inter.mp hx).1
      have hxW0 : x ∈ W0 := (Finset.mem_inter.mp hx).2
      have hmxN : mate x ∈ N := (hmate_spec x hxN).1
      have hx_adj : G.Adj x (mate x) := (hmate_spec x hxN).2
      have hmx_not_H : mate x ∉ H := by
        intro hH
        obtain ⟨i, hi⟩ := (mem_H_iff_exists_e e (mate x)).mp hH
        have hi_att : i ∈ attachSet e x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi ▸ hx_adj⟩
        have hx0 : attachSet e x = ∅ := (Finset.mem_filter.mp hxW0).2
        rw [hx0] at hi_att
        exact Finset.notMem_empty _ hi_att
      have hmx_ne_v2 : mate x ≠ v2 := by
        intro h
        have h1 : x = (e 2).1 := by rw [← hmate_invol x hxN, h, hmate_v2]
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxW0).1).2 (h1 ▸ (e 2).2)
      by_cases hmw : mate x ∈ W0'
      · exact Or.inr hmw
      · left
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hmxN, hmx_not_H⟩,
          by simp [hmx_ne_v2, hmw]⟩
    let Wout := W0'.filter fun x => mate x ∈ U3
    let Win := W0'.filter fun x => mate x ∈ W0'
    have hWout_le3 : Wout.card ≤ 3 := by
      have hinj : Set.InjOn mate (Wout : Set V) := by
        intro x hx y hy hxy
        have hxN : x ∈ N := (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1).1
        have hyN : y ∈ N := (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1).1
        rw [← hmate_invol x hxN, ← hmate_invol y hyN, hxy]
      have hsub_img : Wout.image mate ⊆ U3 := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hx).2
      have hle := Finset.card_le_card hsub_img
      rw [Finset.card_image_of_injOn hinj, hU3_card] at hle
      exact hle
    have hWin_ge4 : 4 ≤ Win.card := by
      have hcov : W0' ⊆ Wout ∪ Win := fun x hx => by
        rcases hmate_in x hx with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le Wout Win)
      change (G.neighborFinset w012 ∩ W0).card ≤ Wout.card + Win.card at hle
      omega
    have hWin_sub_W0 : Win ⊆ W0 := fun x hx =>
      (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).2
    have hWin_ge1 : ∀ x ∈ Win, 1 ≤ (G.neighborFinset x ∩ W0).card := by
      intro x hx
      obtain ⟨hxW0', hmxW0'⟩ := Finset.mem_filter.mp hx
      have hxN : x ∈ N := (Finset.mem_inter.mp hxW0').1
      exact Finset.card_pos.mpr ⟨mate x, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (hmate_spec x hxN).2,
         (Finset.mem_inter.mp hmxW0').2⟩⟩
    have hsum_ge4 : 4 ≤ ∑ x ∈ W0, (G.neighborFinset x ∩ W0).card := by
      calc 4 ≤ Win.card := hWin_ge4
        _ = ∑ _x ∈ Win, 1 := by simp
        _ ≤ ∑ x ∈ Win, (G.neighborFinset x ∩ W0).card := Finset.sum_le_sum hWin_ge1
        _ ≤ ∑ x ∈ W0, (G.neighborFinset x ∩ W0).card := Finset.sum_le_sum_of_subset hWin_sub_W0
    omega

/-! ### Section 4: Headline Conway-99 Theorems (`|N(w) ∩ H| ≤ 2` & Unique Profile `[40, 6, 32, 13]`) -/

/-- **Headline Theorem 1 (Unique Outer-Vertex Profile `[40, 6, 32, 13]`):**
In ANY Conway-99 graph with no induced `L₂(3)` subgraph (`#L₂(3) = 0`), every induced
`H ≅ g8[915] = L₂(3) − v` has the exact unique outer-vertex profile `G8915Profile1 H e`
across all `19` valid attachment types (`13` empty, `40` core singletons, `32` rim singletons,
`6` rim pairs, `0` triples). -/
theorem conway99_g8915_unique_profile (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    G8915Profile1 H e := by
  rcases g8915_outer_profile_dichotomy hG hNoL23 e with hP1 | ⟨σ, hP2⟩
  · exact hP1
  · exact (g8915_profile2_impossible hG hNoL23 (σ.trans e) hP2).elim

/-- **Headline Theorem 2 (Coordinate-Free Overlap Bound `|N(w) ∩ H| ≤ 2`):**
In ANY Conway-99 graph with no induced `L₂(3)` subgraph (`#L₂(3) = 0`), every induced
`H ≅ g8[915] = L₂(3) − v` satisfies `|N(w) ∩ H| ≤ 2` for every outer vertex `w ∉ H`. -/
theorem conway99_g8915_outer_deg_le_two (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (hH : IsInducedG8915 G H) :
    ∀ w : V, w ∉ H → (G.neighborFinset w ∩ H).card ≤ 2 := by
  obtain ⟨e⟩ := hH
  have hP1 := conway99_g8915_unique_profile hG hNoL23 e
  intro w hw
  rw [← card_attachSet_eq e w]
  have hv19 := g8915_attachSet_mem_valid19_of_no_l23 hG hNoL23 e hw
  have hwOut : w ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩
  have hEq := ext19Set_ext19Idx_of_mem hv19
  generalize hk : ext19Idx (attachSet e w) = k at hEq
  have hS : attachSet e w = ext19Set k := hEq.symm
  fin_cases k
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · rw [hS]; decide
  · exfalso; exact Finset.notMem_empty w (Finset.card_eq_zero.mp
      hP1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ Finset.mem_filter.mpr ⟨hwOut, hS⟩)
  · exfalso; exact Finset.notMem_empty w (Finset.card_eq_zero.mp
      hP1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ Finset.mem_filter.mpr ⟨hwOut, hS⟩)
  · exfalso; exact Finset.notMem_empty w (Finset.card_eq_zero.mp
      hP1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ Finset.mem_filter.mpr ⟨hwOut, hS⟩)
  · exfalso; exact Finset.notMem_empty w (Finset.card_eq_zero.mp
      hP1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ Finset.mem_filter.mpr ⟨hwOut, hS⟩)

/-- **Headline Theorem 3 (Exact Outer-Degree Histogram `[40, 6, 32, 13]` / `0:13, 1:72, 2:6, ≥3:0`):**
In ANY Conway-99 graph with `#L₂(3) = 0`, the `91` outer vertices of every induced `H ≅ g8[915]`
split into exact `13` non-neighbors, `40` core singletons, `32` rim singletons (`72` singletons),
`6` rim pairs, and `0` vertices of overlap `≥ 3`. -/
theorem conway99_g8915_outer_deg_histogram (hG : IsConway99 G)
    (hNoL23 : ∀ K : Finset V, ¬ IsInducedL23 G K)
    {H : Finset V} (e : g8915 ≃g G.induce (H : Set V)) :
    ((Finset.univ \ H).filter fun w => (G.neighborFinset w ∩ H).card = 0).card = 13 ∧
    ((Finset.univ \ H).filter fun w => (G.neighborFinset w ∩ H).card = 1 ∧
      ∃ i ∈ g8915Core, G.Adj w (e i).1).card = 40 ∧
    ((Finset.univ \ H).filter fun w => (G.neighborFinset w ∩ H).card = 1 ∧
      ∃ i ∈ g8915Rim, G.Adj w (e i).1).card = 32 ∧
    ((Finset.univ \ H).filter fun w => (G.neighborFinset w ∩ H).card = 1).card = 72 ∧
    ((Finset.univ \ H).filter fun w => (G.neighborFinset w ∩ H).card = 2).card = 6 ∧
    ((Finset.univ \ H).filter fun w => 3 ≤ (G.neighborFinset w ∩ H).card).card = 0 := by
  have hP1 := conway99_g8915_unique_profile hG hNoL23 e
  obtain ⟨c0, r0, r1, r2, r5, k3, k4, k6, k7, p01, p02, p12, p05, p15, p25, t1, t2, t3, t4⟩ := hP1
  have hrew : ∀ w : V, (G.neighborFinset w ∩ H).card = (attachSet e w).card := fun w =>
    (card_attachSet_eq e w).symm
  have hcore_iff : ∀ w : V, (∃ i ∈ g8915Core, G.Adj w (e i).1) ↔
      ∃ i ∈ g8915Core, i ∈ attachSet e w := fun w => by
    simp [attachSet]
  have hrim_iff : ∀ w : V, (∃ i ∈ g8915Rim, G.Adj w (e i).1) ↔
      ∃ i ∈ g8915Rim, i ∈ attachSet e w := fun w => by
    simp [attachSet]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [hrew]
    rw [outer_partition_sum_fin19 hG hNoL23 e (fun S => S.card = 0)]
    have hf : Finset.univ.filter (fun k : Fin 19 => (ext19Set k).card = 0) = {0} := by decide
    rw [hf, Finset.sum_singleton, ext19Set_0]; exact c0
  · simp_rw [hrew, hcore_iff]
    rw [outer_partition_sum_fin19 hG hNoL23 e (fun S => S.card = 1 ∧ ∃ i ∈ g8915Core, i ∈ S)]
    have hf : Finset.univ.filter (fun k : Fin 19 => (ext19Set k).card = 1 ∧ ∃ i ∈ g8915Core, i ∈ ext19Set k) =
        {5, 6, 7, 8} := by decide
    rw [hf]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, ext19Set_5, ext19Set_6, ext19Set_7, ext19Set_8]; omega
  · simp_rw [hrew, hrim_iff]
    rw [outer_partition_sum_fin19 hG hNoL23 e (fun S => S.card = 1 ∧ ∃ i ∈ g8915Rim, i ∈ S)]
    have hf : Finset.univ.filter (fun k : Fin 19 => (ext19Set k).card = 1 ∧ ∃ i ∈ g8915Rim, i ∈ ext19Set k) =
        {1, 2, 3, 4} := by decide
    rw [hf]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, ext19Set_1, ext19Set_2, ext19Set_3, ext19Set_4]; omega
  · simp_rw [hrew]
    rw [outer_partition_sum_fin19 hG hNoL23 e (fun S => S.card = 1)]
    have hf : Finset.univ.filter (fun k : Fin 19 => (ext19Set k).card = 1) =
        {1, 2, 3, 4, 5, 6, 7, 8} := by decide
    rw [hf]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, ext19Set_1, ext19Set_2, ext19Set_3, ext19Set_4,
      ext19Set_5, ext19Set_6, ext19Set_7, ext19Set_8]; omega
  · simp_rw [hrew]
    rw [outer_partition_sum_fin19 hG hNoL23 e (fun S => S.card = 2)]
    have hf : Finset.univ.filter (fun k : Fin 19 => (ext19Set k).card = 2) =
        {9, 10, 11, 12, 13, 14} := by decide
    rw [hf]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, ext19Set_9, ext19Set_10, ext19Set_11, ext19Set_12,
      ext19Set_13, ext19Set_14]; omega
  · simp_rw [hrew]
    rw [outer_partition_sum_fin19 hG hNoL23 e (fun S => 3 ≤ S.card)]
    have hf : Finset.univ.filter (fun k : Fin 19 => 3 ≤ (ext19Set k).card) =
        {15, 16, 17, 18} := by decide
    rw [hf]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, ext19Set_15, ext19Set_16, ext19Set_17, ext19Set_18]; omega

end G8915ProfileTheory

end Graphs.Conway99
