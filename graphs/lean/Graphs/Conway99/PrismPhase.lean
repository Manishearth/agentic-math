import Graphs.Conway99.Basic
import Graphs.Conway99.L23Structure

/-!
# Adjacency-Signature Formulas for `P_3 ⊔ K_1` and the Prism SDP Phase Transition

This module has two parts:

## Section 1: Exact 16-Class `P_3 ⊔ K_1` Adjacency-Signature Formulas
On any Conway-family strongly regular graph `srg(v, k, 1, 2)` and any induced `P_3 ⊔ K_1`
(`v₁ - v₂ - v₃` together with isolated `v₄`), we partition the remaining `v - 4` vertices
into the `16` adjacency-signature classes `sigClass b₁ b₂ b₃ b₄` and prove their exact
cardinalities in terms of `(k, a, b₁, b₂)` where:
* `a  = |N(v₁) ∩ N(v₃) ∩ N(v₄)| ≤ 1`,
* `b₁ = |N(v₁) ∩ N(v₂) ∩ N(v₄)| ≤ 1`,
* `b₂ = |N(v₂) ∩ N(v₃) ∩ N(v₄)| ≤ 1`.

As an immediate corollary (`l23_p3k1_forced_params`), when `k = 4` (on `L_2(3)`), non-negativity
of the `(0,1,0,0)` and `(0,0,0,0)` classes forces `(a, b₁, b₂) = (0, 1, 1)`.

## Section 2: Algebraic Verification of the `(4, 6) sig = 3` Prism Phase Transition
We formalize the explicit `8 × 8` rational basis matrices (`basisG0(k)`, `basisG4`, `basisG6`,
`basisG7`, `basisG8`, `basisG9`) of the universal `(4, 6) sig = 3` moment matrix and the
elementary test vector `qElem = [-1, 1, 1, -1, 1, 1, -1, -1]`:
* `qElem` annihilates the `L_2(3)` flag vector `fVecL23 = [1, 0, 2, 2, 2, 0, 1, 0]`.
* The quadratic form at the normalized LP vertex `M_k = basisG0(k) + (1/8) basisG9` satisfies
  the exact phase-transition identity
  `qElemᵀ M_k qElem = (k - 4)(k - 16) / 2`.
* Combined with `conway_family_params`, Conway-99 (`k = 14`) is the **unique** feasible
  Conway-family parameter (`k > 2`) where `qElemᵀ M_k qElem < 0`.
-/

open scoped BigOperators Matrix
open Matrix SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Exact 16-Class `P_3 ⊔ K_1` Cardinality Formulas -/

section P3K1Signatures

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices outside `{v₁, v₂, v₃, v₄}` matching the 4-bit adjacency pattern `(b₁, b₂, b₃, b₄)`. -/
def sigClass (v₁ v₂ v₃ v₄ : V) (b₁ b₂ b₃ b₄ : Bool) : Finset V :=
  (Finset.univ \ {v₁, v₂, v₃, v₄}).filter (fun u =>
    decide (G.Adj u v₁) = b₁ ∧ decide (G.Adj u v₂) = b₂ ∧
    decide (G.Adj u v₃) = b₃ ∧ decide (G.Adj u v₄) = b₄)

/-- Cardinality of `sigClass G v₁ v₂ v₃ v₄ b₁ b₂ b₃ b₄` as an integer. -/
def sigCard (v₁ v₂ v₃ v₄ : V) (b₁ b₂ b₃ b₄ : Bool) : ℤ :=
  ((sigClass G v₁ v₂ v₃ v₄ b₁ b₂ b₃ b₄).card : ℤ)

variable {G}

/-- Helper: expressing a 4-tuple signature sum over a subset of `Finset.univ \ {v₁, v₂, v₃, v₄}`
by partitioning into the 16 signature classes. -/
private lemma sum_sigClass_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₁ v₂ v₃ v₄ : V) (P : Bool → Bool → Bool → Bool → Bool) :
    ((Finset.univ \ ({v₁, v₂, v₃, v₄} : Finset V)).filter (fun u =>
      P (decide (G.Adj u v₁)) (decide (G.Adj u v₂))
        (decide (G.Adj u v₃)) (decide (G.Adj u v₄)) = true)).card =
    ∑ t ∈ (Finset.univ : Finset (Bool × Bool × Bool × Bool)).filter
        (fun t => P t.1 t.2.1 t.2.2.1 t.2.2.2 = true),
      (sigClass G v₁ v₂ v₃ v₄ t.1 t.2.1 t.2.2.1 t.2.2.2).card := by
  let f : V → Bool × Bool × Bool × Bool := fun u =>
    (decide (G.Adj u v₁), decide (G.Adj u v₂), decide (G.Adj u v₃), decide (G.Adj u v₄))
  rw [Finset.card_eq_sum_card_fiberwise (f := f)
    (t := (Finset.univ : Finset (Bool × Bool × Bool × Bool)).filter
      (fun t => P t.1 t.2.1 t.2.2.1 t.2.2.2 = true))
    (by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)]
  apply Finset.sum_congr rfl
  rintro ⟨b₁, b₂, b₃, b₄⟩ ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  congr 1
  ext u
  simp only [sigClass, f, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hu, _⟩, h1, h2, h3, h4⟩
    exact ⟨hu, h1, h2, h3, h4⟩
  · rintro ⟨hu, h1, h2, h3, h4⟩
    exact ⟨⟨hu, by rwa [h1, h2, h3, h4]⟩, h1, h2, h3, h4⟩

/-- Expand a filtered sum over `Bool × Bool × Bool × Bool` without relying on `decide`. -/
private lemma sum_bool4_filter (f : Bool → Bool → Bool → Bool → ℤ)
    (P : Bool → Bool → Bool → Bool → Bool) :
    (∑ t ∈ (Finset.univ : Finset (Bool × Bool × Bool × Bool)).filter
        (fun t => P t.1 t.2.1 t.2.2.1 t.2.2.2 = true),
      f t.1 t.2.1 t.2.2.1 t.2.2.2) =
    (if P false false false false = true then f false false false false else 0) +
    (if P false false false true  = true then f false false false true  else 0) +
    (if P false false true  false = true then f false false true  false else 0) +
    (if P false false true  true  = true then f false false true  true  else 0) +
    (if P false true  false false = true then f false true  false false else 0) +
    (if P false true  false true  = true then f false true  false true  else 0) +
    (if P false true  true  false = true then f false true  true  false else 0) +
    (if P false true  true  true  = true then f false true  true  true  else 0) +
    (if P true  false false false = true then f true  false false false else 0) +
    (if P true  false false true  = true then f true  false false true  else 0) +
    (if P true  false true  false = true then f true  false true  false else 0) +
    (if P true  false true  true  = true then f true  false true  true  else 0) +
    (if P true  true  false false = true then f true  true  false false else 0) +
    (if P true  true  false true  = true then f true  true  false true  else 0) +
    (if P true  true  true  false = true then f true  true  true  false else 0) +
    (if P true  true  true  true  = true then f true  true  true  true  else 0) := by
  rw [Finset.sum_filter]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- Helper: cast `sum_sigClass_card` to `ℤ` and expand via `sum_bool4_filter`. -/
private lemma sum_sigCard_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₁ v₂ v₃ v₄ : V) (P : Bool → Bool → Bool → Bool → Bool) :
    (((Finset.univ \ ({v₁, v₂, v₃, v₄} : Finset V)).filter (fun u =>
      P (decide (G.Adj u v₁)) (decide (G.Adj u v₂))
        (decide (G.Adj u v₃)) (decide (G.Adj u v₄)) = true)).card : ℤ) =
    (if P false false false false = true then sigCard G v₁ v₂ v₃ v₄ false false false false else 0) +
    (if P false false false true  = true then sigCard G v₁ v₂ v₃ v₄ false false false true  else 0) +
    (if P false false true  false = true then sigCard G v₁ v₂ v₃ v₄ false false true  false else 0) +
    (if P false false true  true  = true then sigCard G v₁ v₂ v₃ v₄ false false true  true  else 0) +
    (if P false true  false false = true then sigCard G v₁ v₂ v₃ v₄ false true  false false else 0) +
    (if P false true  false true  = true then sigCard G v₁ v₂ v₃ v₄ false true  false true  else 0) +
    (if P false true  true  false = true then sigCard G v₁ v₂ v₃ v₄ false true  true  false else 0) +
    (if P false true  true  true  = true then sigCard G v₁ v₂ v₃ v₄ false true  true  true  else 0) +
    (if P true  false false false = true then sigCard G v₁ v₂ v₃ v₄ true  false false false else 0) +
    (if P true  false false true  = true then sigCard G v₁ v₂ v₃ v₄ true  false false true  else 0) +
    (if P true  false true  false = true then sigCard G v₁ v₂ v₃ v₄ true  false true  false else 0) +
    (if P true  false true  true  = true then sigCard G v₁ v₂ v₃ v₄ true  false true  true  else 0) +
    (if P true  true  false false = true then sigCard G v₁ v₂ v₃ v₄ true  true  false false else 0) +
    (if P true  true  false true  = true then sigCard G v₁ v₂ v₃ v₄ true  true  false true  else 0) +
    (if P true  true  true  false = true then sigCard G v₁ v₂ v₃ v₄ true  true  true  false else 0) +
    (if P true  true  true  true  = true then sigCard G v₁ v₂ v₃ v₄ true  true  true  true  else 0) := by
  have h := congrArg (Nat.cast (R := ℤ)) (sum_sigClass_card G v₁ v₂ v₃ v₄ P)
  rw [Nat.cast_sum] at h
  rw [h]
  exact sum_bool4_filter (sigCard G v₁ v₂ v₃ v₄) P

private lemma p3k1_pair_sums {k : ℕ} (hG : IsConwayFamily G k) {v₁ v₂ v₃ v₄ : V}
    (hP : IsInducedP3K1 G v₁ v₂ v₃ v₄) :
    let s := sigCard G v₁ v₂ v₃ v₄
    s true true true true + s true true true false + s true true false true + s true true false false = 1 ∧
    s true true true true + s true true true false + s false true true true + s false true true false = 1 ∧
    s true true true true + s true true true false + s true false true true + s true false true false = 1 ∧
    s true true true true + s true true false true + s true false true true + s true false false true = 2 ∧
    s true true true true + s true true false true + s false true true true + s false true false true = 2 ∧
    s true true true true + s true false true true + s false true true true + s false false true true = 2 := by
  intro s
  let Q : Finset V := {v₁, v₂, v₃, v₄}
  let U : Finset V := Finset.univ \ Q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsum := sum_sigCard_filter G v₁ v₂ v₃ v₄ (fun b₁ b₂ _ _ => b₁ && b₂)
    have hset : U.filter (fun u => (decide (G.Adj u v₁) && decide (G.Adj u v₂)) = true) =
        G.neighborFinset v₁ ∩ G.neighborFinset v₂ := by
      ext u
      simp only [U, Q, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨G.adj_symm h1, G.adj_symm h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, G.adj_symm h1, G.adj_symm h2⟩
        rintro (rfl | rfl | rfl | rfl)
        · exact G.loopless.irrefl _ h1
        · exact G.loopless.irrefl _ h2
        · exact hP.nadj13 h1
        · exact hP.nadj14 h1
    change ((U.filter (fun u => (decide (G.Adj u v₁) && decide (G.Adj u v₂)) = true)).card : ℤ) = _ at hsum
    rw [hset, hG.adj_common hP.adj12] at hsum
    simp only [Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at hsum
    change (1 : ℤ) = s true true false false + s true true false true +
      s true true true false + s true true true true at hsum
    linarith
  · have hsum := sum_sigCard_filter G v₁ v₂ v₃ v₄ (fun _ b₂ b₃ _ => b₂ && b₃)
    have hset : U.filter (fun u => (decide (G.Adj u v₂) && decide (G.Adj u v₃)) = true) =
        G.neighborFinset v₂ ∩ G.neighborFinset v₃ := by
      ext u
      simp only [U, Q, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, h2, h3⟩; exact ⟨G.adj_symm h2, G.adj_symm h3⟩
      · rintro ⟨h2, h3⟩
        refine ⟨?_, G.adj_symm h2, G.adj_symm h3⟩
        rintro (rfl | rfl | rfl | rfl)
        · exact hP.nadj13 (G.adj_symm h3)
        · exact G.loopless.irrefl _ h2
        · exact G.loopless.irrefl _ h3
        · exact hP.nadj24 h2
    change ((U.filter (fun u => (decide (G.Adj u v₂) && decide (G.Adj u v₃)) = true)).card : ℤ) = _ at hsum
    rw [hset, hG.adj_common hP.adj23] at hsum
    simp only [Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at hsum
    change (1 : ℤ) = s false true true false + s false true true true +
      s true true true false + s true true true true at hsum
    linarith
  · have hsum := sum_sigCard_filter G v₁ v₂ v₃ v₄ (fun b₁ _ b₃ _ => b₁ && b₃)
    have hset : U.filter (fun u => (decide (G.Adj u v₁) && decide (G.Adj u v₃)) = true) =
        (G.neighborFinset v₁ ∩ G.neighborFinset v₃).erase v₂ := by
      ext u
      simp only [U, Q, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨huQ, h1, h3⟩
        exact ⟨fun h => huQ (Or.inr (Or.inl h)), G.adj_symm h1, G.adj_symm h3⟩
      · rintro ⟨hune, h1, h3⟩
        refine ⟨?_, G.adj_symm h1, G.adj_symm h3⟩
        rintro (rfl | rfl | rfl | rfl)
        · exact G.loopless.irrefl _ h1
        · exact hune rfl
        · exact G.loopless.irrefl _ h3
        · exact hP.nadj14 h1
    have hv₂_in : v₂ ∈ G.neighborFinset v₁ ∩ G.neighborFinset v₃ := by
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hP.adj12, G.adj_symm hP.adj23]
    have hcard1 : ((G.neighborFinset v₁ ∩ G.neighborFinset v₃).erase v₂).card = 1 := by
      have h1 := Finset.card_erase_add_one hv₂_in
      have h2 := hG.nonadj_common hP.ne13 hP.nadj13
      omega
    change ((U.filter (fun u => (decide (G.Adj u v₁) && decide (G.Adj u v₃)) = true)).card : ℤ) = _ at hsum
    rw [hset, hcard1] at hsum
    simp only [Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at hsum
    change (1 : ℤ) = s true false true false + s true false true true +
      s true true true false + s true true true true at hsum
    linarith
  · have hsum := sum_sigCard_filter G v₁ v₂ v₃ v₄ (fun b₁ _ _ b₄ => b₁ && b₄)
    have hset : U.filter (fun u => (decide (G.Adj u v₁) && decide (G.Adj u v₄)) = true) =
        G.neighborFinset v₁ ∩ G.neighborFinset v₄ := by
      ext u
      simp only [U, Q, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, h1, h4⟩; exact ⟨G.adj_symm h1, G.adj_symm h4⟩
      · rintro ⟨h1, h4⟩
        refine ⟨?_, G.adj_symm h1, G.adj_symm h4⟩
        rintro (rfl | rfl | rfl | rfl)
        · exact G.loopless.irrefl _ h1
        · exact hP.nadj24 (G.adj_symm h4)
        · exact hP.nadj34 (G.adj_symm h4)
        · exact G.loopless.irrefl _ h4
    change ((U.filter (fun u => (decide (G.Adj u v₁) && decide (G.Adj u v₄)) = true)).card : ℤ) = _ at hsum
    rw [hset, hG.nonadj_common hP.ne14 hP.nadj14] at hsum
    simp only [Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at hsum
    change (2 : ℤ) = s true false false true + s true false true true +
      s true true false true + s true true true true at hsum
    linarith
  · have hsum := sum_sigCard_filter G v₁ v₂ v₃ v₄ (fun _ b₂ _ b₄ => b₂ && b₄)
    have hset : U.filter (fun u => (decide (G.Adj u v₂) && decide (G.Adj u v₄)) = true) =
        G.neighborFinset v₂ ∩ G.neighborFinset v₄ := by
      ext u
      simp only [U, Q, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, h2, h4⟩; exact ⟨G.adj_symm h2, G.adj_symm h4⟩
      · rintro ⟨h2, h4⟩
        refine ⟨?_, G.adj_symm h2, G.adj_symm h4⟩
        rintro (rfl | rfl | rfl | rfl)
        · exact hP.nadj14 (G.adj_symm h4)
        · exact G.loopless.irrefl _ h2
        · exact hP.nadj34 (G.adj_symm h4)
        · exact G.loopless.irrefl _ h4
    change ((U.filter (fun u => (decide (G.Adj u v₂) && decide (G.Adj u v₄)) = true)).card : ℤ) = _ at hsum
    rw [hset, hG.nonadj_common hP.ne24 hP.nadj24] at hsum
    simp only [Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at hsum
    change (2 : ℤ) = s false true false true + s false true true true +
      s true true false true + s true true true true at hsum
    linarith
  · have hsum := sum_sigCard_filter G v₁ v₂ v₃ v₄ (fun _ _ b₃ b₄ => b₃ && b₄)
    have hset : U.filter (fun u => (decide (G.Adj u v₃) && decide (G.Adj u v₄)) = true) =
        G.neighborFinset v₃ ∩ G.neighborFinset v₄ := by
      ext u
      simp only [U, Q, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, h3, h4⟩; exact ⟨G.adj_symm h3, G.adj_symm h4⟩
      · rintro ⟨h3, h4⟩
        refine ⟨?_, G.adj_symm h3, G.adj_symm h4⟩
        rintro (rfl | rfl | rfl | rfl)
        · exact hP.nadj14 (G.adj_symm h4)
        · exact hP.nadj24 (G.adj_symm h4)
        · exact G.loopless.irrefl _ h3
        · exact G.loopless.irrefl _ h4
    change ((U.filter (fun u => (decide (G.Adj u v₃) && decide (G.Adj u v₄)) = true)).card : ℤ) = _ at hsum
    rw [hset, hG.nonadj_common hP.ne34 hP.nadj34] at hsum
    simp only [Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at hsum
    change (2 : ℤ) = s false false true true + s false true true true +
      s true false true true + s true true true true at hsum
    linarith

private lemma p3k1_deg_sums {k : ℕ} (hG : IsConwayFamily G k) {v₁ v₂ v₃ v₄ : V}
    (hP : IsInducedP3K1 G v₁ v₂ v₃ v₄) :
    let s := sigCard G v₁ v₂ v₃ v₄
    s true true true true + s true true true false +
      s true true false true + s true true false false +
      s true false true true + s true false true false +
      s true false false true + s true false false false = (k : ℤ) - 1 ∧
    s true true true true + s true true true false +
      s true true false true + s true true false false +
      s false true true true + s false true true false +
      s false true false true + s false true false false = (k : ℤ) - 2 ∧
    s true true true true + s true true true false +
      s true false true true + s true false true false +
      s false true true true + s false true true false +
      s false false true true + s false false true false = (k : ℤ) - 1 ∧
    s true true true true + s true true false true +
      s true false true true + s true false false true +
      s false true true true + s false true false true +
      s false false true true + s false false false true = (k : ℤ) ∧
    2 * (s true true true true + s true true true false +
      s true true false true + s true true false false +
      s true false true true + s true false true false +
      s true false false true + s true false false false +
      s false true true true + s false true true false +
      s false true false true + s false true false false +
      s false false true true + s false false true false +
      s false false false true + s false false false false) = (k : ℤ) ^ 2 - 6 := by
  intro s
  let Q : Finset V := {v₁, v₂, v₃, v₄}
  let U : Finset V := Finset.univ \ Q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hsum := sum_sigCard_filter G v₁ v₂ v₃ v₄ (fun b₁ _ _ _ => b₁)
    have hset : U.filter (fun u => decide (G.Adj u v₁) = true) =
        (G.neighborFinset v₁).erase v₂ := by
      ext u
      simp only [U, Q, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
        decide_eq_true_eq]
      constructor
      · rintro ⟨huQ, h1⟩; exact ⟨fun h => huQ (Or.inr (Or.inl h)), G.adj_symm h1⟩
      · rintro ⟨hune, h1⟩
        refine ⟨?_, G.adj_symm h1⟩
        rintro (rfl | rfl | rfl | rfl)
        · exact G.loopless.irrefl _ h1
        · exact hune rfl
        · exact hP.nadj13 h1
        · exact hP.nadj14 h1
    have hcard : (((G.neighborFinset v₁).erase v₂).card : ℤ) = (k : ℤ) - 1 := by
      have h1 := Finset.card_erase_add_one ((SimpleGraph.mem_neighborFinset G v₁ v₂).mpr hP.adj12)
      rw [hG.deg v₁] at h1
      zify at h1; linarith
    change ((U.filter (fun u => decide (G.Adj u v₁) = true)).card : ℤ) = _ at hsum
    rw [hset, hcard] at hsum
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at hsum
    change (k : ℤ) - 1 = s true false false false + s true false false true +
      s true false true false + s true false true true +
      s true true false false + s true true false true +
      s true true true false + s true true true true at hsum
    linarith
  · have hsum := sum_sigCard_filter G v₁ v₂ v₃ v₄ (fun _ b₂ _ _ => b₂)
    have hset : U.filter (fun u => decide (G.Adj u v₂) = true) =
        G.neighborFinset v₂ \ {v₁, v₃} := by
      ext u
      simp only [U, Q, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, SimpleGraph.mem_neighborFinset, decide_eq_true_eq]
      constructor
      · rintro ⟨huQ, h2⟩
        refine ⟨G.adj_symm h2, ?_⟩
        rintro (rfl | rfl)
        · exact huQ (Or.inl rfl)
        · exact huQ (Or.inr (Or.inr (Or.inl rfl)))
      · rintro ⟨h2, hnot⟩
        refine ⟨?_, G.adj_symm h2⟩
        rintro (rfl | rfl | rfl | rfl)
        · exact hnot (Or.inl rfl)
        · exact G.loopless.irrefl _ h2
        · exact hnot (Or.inr rfl)
        · exact hP.nadj24 h2
    have hcard : ((G.neighborFinset v₂ \ {v₁, v₃}).card : ℤ) = (k : ℤ) - 2 := by
      have hsub : ({v₁, v₃} : Finset V) ⊆ G.neighborFinset v₂ := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact (SimpleGraph.mem_neighborFinset G v₂ _).mpr (G.adj_symm hP.adj12)
        · exact (SimpleGraph.mem_neighborFinset G v₂ _).mpr hP.adj23
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair hP.ne13, hG.deg v₂] at h1
      zify at h1; linarith
    change ((U.filter (fun u => decide (G.Adj u v₂) = true)).card : ℤ) = _ at hsum
    rw [hset, hcard] at hsum
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at hsum
    change (k : ℤ) - 2 = s false true false false + s false true false true +
      s false true true false + s false true true true +
      s true true false false + s true true false true +
      s true true true false + s true true true true at hsum
    linarith
  · have hsum := sum_sigCard_filter G v₁ v₂ v₃ v₄ (fun _ _ b₃ _ => b₃)
    have hset : U.filter (fun u => decide (G.Adj u v₃) = true) =
        (G.neighborFinset v₃).erase v₂ := by
      ext u
      simp only [U, Q, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
        decide_eq_true_eq]
      constructor
      · rintro ⟨huQ, h3⟩; exact ⟨fun h => huQ (Or.inr (Or.inl h)), G.adj_symm h3⟩
      · rintro ⟨hune, h3⟩
        refine ⟨?_, G.adj_symm h3⟩
        rintro (rfl | rfl | rfl | rfl)
        · exact hP.nadj13 (G.adj_symm h3)
        · exact hune rfl
        · exact G.loopless.irrefl _ h3
        · exact hP.nadj34 h3
    have hcard : (((G.neighborFinset v₃).erase v₂).card : ℤ) = (k : ℤ) - 1 := by
      have h1 := Finset.card_erase_add_one
        ((SimpleGraph.mem_neighborFinset G v₃ v₂).mpr (G.adj_symm hP.adj23))
      rw [hG.deg v₃] at h1
      zify at h1; linarith
    change ((U.filter (fun u => decide (G.Adj u v₃) = true)).card : ℤ) = _ at hsum
    rw [hset, hcard] at hsum
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at hsum
    change (k : ℤ) - 1 = s false false true false + s false false true true +
      s false true true false + s false true true true +
      s true false true false + s true false true true +
      s true true true false + s true true true true at hsum
    linarith
  · have hsum := sum_sigCard_filter G v₁ v₂ v₃ v₄ (fun _ _ _ b₄ => b₄)
    have hset : U.filter (fun u => decide (G.Adj u v₄) = true) = G.neighborFinset v₄ := by
      ext u
      simp only [U, Q, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, SimpleGraph.mem_neighborFinset, decide_eq_true_eq]
      constructor
      · rintro ⟨_, h4⟩; exact G.adj_symm h4
      · intro h4
        refine ⟨?_, G.adj_symm h4⟩
        rintro (rfl | rfl | rfl | rfl)
        · exact hP.nadj14 (G.adj_symm h4)
        · exact hP.nadj24 (G.adj_symm h4)
        · exact hP.nadj34 (G.adj_symm h4)
        · exact G.loopless.irrefl _ h4
    change ((U.filter (fun u => decide (G.Adj u v₄) = true)).card : ℤ) = _ at hsum
    rw [hset, hG.deg v₄] at hsum
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at hsum
    change (k : ℤ) = s false false false true + s false false true true +
      s false true false true + s false true true true +
      s true false false true + s true false true true +
      s true true false true + s true true true true at hsum
    linarith
  · have : Nonempty V := ⟨v₁⟩
    have hv_form : 2 * Fintype.card V = k ^ 2 + 2 := card_formula hG
    have hne12 : v₁ ≠ v₂ := G.ne_of_adj hP.adj12
    have hne23 : v₂ ≠ v₃ := G.ne_of_adj hP.adj23
    have hQ_card : Q.card = 4 := by
      dsimp [Q]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hP.ne34]
      · simp [hne23, hP.ne24]
      · simp [hne12, hP.ne13, hP.ne14]
    have hU_card : 2 * (U.card : ℤ) = (k : ℤ) ^ 2 - 6 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q)
      rw [hQ_card, Finset.card_univ] at h1
      change U.card + 4 = Fintype.card V at h1
      zify at h1 hv_form
      linarith
    have hsum := sum_sigCard_filter G v₁ v₂ v₃ v₄ (fun _ _ _ _ => true)
    have hfilt_t : U.filter (fun _ => true = true) = U := by ext u; simp
    change ((U.filter (fun _ => true = true)).card : ℤ) = _ at hsum
    rw [hfilt_t] at hsum
    simp only [↓reduceIte] at hsum
    change (U.card : ℤ) =
      s false false false false + s false false false true +
      s false false true false + s false false true true +
      s false true false false + s false true false true +
      s false true true false + s false true true true +
      s true false false false + s true false false true +
      s true false true false + s true false true true +
      s true true false false + s true true false true +
      s true true true false + s true true true true at hsum
    linarith

/-- **Exact 16-Class `P_3 ⊔ K_1` Adjacency-Signature Formulas**:
In any Conway-family graph `srg(v, k, 1, 2)`, every induced `P_3 ⊔ K_1` determines all 16
external adjacency-signature class sizes linearly in `(k, a, b₁, b₂)` (and quadratically
in `k` for the `(0, 0, 0, 0)` class). -/
theorem p3k1_sigClass_cards {k : ℕ} (hG : IsConwayFamily G k) {v₁ v₂ v₃ v₄ : V}
    (hP : IsInducedP3K1 G v₁ v₂ v₃ v₄) :
    let a : ℤ := ((G.neighborFinset v₁ ∩ G.neighborFinset v₃ ∩ G.neighborFinset v₄).card : ℤ)
    let b₁ : ℤ := ((G.neighborFinset v₁ ∩ G.neighborFinset v₂ ∩ G.neighborFinset v₄).card : ℤ)
    let b₂ : ℤ := ((G.neighborFinset v₂ ∩ G.neighborFinset v₃ ∩ G.neighborFinset v₄).card : ℤ)
    let c := sigCard G v₁ v₂ v₃ v₄
    c true true true true = 0 ∧
    c true true true false = 0 ∧
    c true true false true = b₁ ∧
    c false true true true = b₂ ∧
    c true false true true = a ∧
    c true true false false = 1 - b₁ ∧
    c false true true false = 1 - b₂ ∧
    c true false true false = 1 - a ∧
    c true false false true = 2 - a - b₁ ∧
    c false true false true = 2 - b₁ - b₂ ∧
    c false false true true = 2 - a - b₂ ∧
    c true false false false = (k : ℤ) - 5 + a + b₁ ∧
    c false true false false = (k : ℤ) - 6 + b₁ + b₂ ∧
    c false false true false = (k : ℤ) - 5 + a + b₂ ∧
    c false false false true = (k : ℤ) - 6 + a + b₁ + b₂ ∧
    2 * c false false false false = (k : ℤ) ^ 2 - 8 * (k : ℤ) + 20 - 2 * (a + b₁ + b₂) := by
  have h_empty3 := p3k1_triple_empty hG hP
  have h1111 : sigCard G v₁ v₂ v₃ v₄ true true true true = 0 := by
    have hemp : sigClass G v₁ v₂ v₃ v₄ true true true true = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      simp only [sigClass, Finset.mem_filter, decide_eq_true_eq] at hu
      have hm : u ∈ G.neighborFinset v₁ ∩ G.neighborFinset v₂ ∩ G.neighborFinset v₃ := by
        simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          G.adj_symm hu.2.1, G.adj_symm hu.2.2.1, G.adj_symm hu.2.2.2.1]
      rw [h_empty3] at hm
      exact Finset.notMem_empty u hm
    simp [sigCard, hemp]
  have h1110 : sigCard G v₁ v₂ v₃ v₄ true true true false = 0 := by
    have hemp : sigClass G v₁ v₂ v₃ v₄ true true true false = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      simp only [sigClass, Finset.mem_filter, decide_eq_true_eq] at hu
      have hm : u ∈ G.neighborFinset v₁ ∩ G.neighborFinset v₂ ∩ G.neighborFinset v₃ := by
        simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          G.adj_symm hu.2.1, G.adj_symm hu.2.2.1, G.adj_symm hu.2.2.2.1]
      rw [h_empty3] at hm
      exact Finset.notMem_empty u hm
    simp [sigCard, hemp]
  have h1101 : sigCard G v₁ v₂ v₃ v₄ true true false true =
      ((G.neighborFinset v₁ ∩ G.neighborFinset v₂ ∩ G.neighborFinset v₄).card : ℤ) := by
    dsimp [sigCard]
    congr 1; congr 1
    ext u
    simp only [sigClass, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨_, h1, h2, _, h4⟩
      exact ⟨⟨G.adj_symm h1, G.adj_symm h2⟩, G.adj_symm h4⟩
    · rintro ⟨⟨h1, h2⟩, h4⟩
      have hnot3 : ¬ G.Adj u v₃ := by
        intro h3
        have hm : u ∈ G.neighborFinset v₁ ∩ G.neighborFinset v₂ ∩ G.neighborFinset v₃ := by
          simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, h1, h2, G.adj_symm h3]
        rw [h_empty3] at hm; exact Finset.notMem_empty u hm
      refine ⟨?_, G.adj_symm h1, G.adj_symm h2, hnot3, G.adj_symm h4⟩
      rintro (rfl | rfl | rfl | rfl)
      · exact G.loopless.irrefl _ h1
      · exact G.loopless.irrefl _ h2
      · exact hP.nadj13 h1
      · exact G.loopless.irrefl _ h4
  have h0111 : sigCard G v₁ v₂ v₃ v₄ false true true true =
      ((G.neighborFinset v₂ ∩ G.neighborFinset v₃ ∩ G.neighborFinset v₄).card : ℤ) := by
    dsimp [sigCard]
    congr 1; congr 1
    ext u
    simp only [sigClass, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨_, _, h2, h3, h4⟩
      exact ⟨⟨G.adj_symm h2, G.adj_symm h3⟩, G.adj_symm h4⟩
    · rintro ⟨⟨h2, h3⟩, h4⟩
      have hnot1 : ¬ G.Adj u v₁ := by
        intro h1
        have hm : u ∈ G.neighborFinset v₁ ∩ G.neighborFinset v₂ ∩ G.neighborFinset v₃ := by
          simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_symm h1, h2, h3]
        rw [h_empty3] at hm; exact Finset.notMem_empty u hm
      refine ⟨?_, hnot1, G.adj_symm h2, G.adj_symm h3, G.adj_symm h4⟩
      rintro (rfl | rfl | rfl | rfl)
      · exact hP.nadj13 (G.adj_symm h3)
      · exact G.loopless.irrefl _ h2
      · exact G.loopless.irrefl _ h3
      · exact G.loopless.irrefl _ h4
  have h1011 : sigCard G v₁ v₂ v₃ v₄ true false true true =
      ((G.neighborFinset v₁ ∩ G.neighborFinset v₃ ∩ G.neighborFinset v₄).card : ℤ) := by
    dsimp [sigCard]
    congr 1; congr 1
    ext u
    simp only [sigClass, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨_, h1, _, h3, h4⟩
      exact ⟨⟨G.adj_symm h1, G.adj_symm h3⟩, G.adj_symm h4⟩
    · rintro ⟨⟨h1, h3⟩, h4⟩
      have hnot2 : ¬ G.Adj u v₂ := by
        intro h2
        have hm : u ∈ G.neighborFinset v₁ ∩ G.neighborFinset v₂ ∩ G.neighborFinset v₃ := by
          simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, h1, G.adj_symm h2, h3]
        rw [h_empty3] at hm; exact Finset.notMem_empty u hm
      refine ⟨?_, G.adj_symm h1, hnot2, G.adj_symm h3, G.adj_symm h4⟩
      rintro (rfl | rfl | rfl | rfl)
      · exact G.loopless.irrefl _ h1
      · exact hP.nadj24 (G.adj_symm h4)
      · exact G.loopless.irrefl _ h3
      · exact G.loopless.irrefl _ h4
  obtain ⟨heq_12, heq_23, heq_13, heq_14, heq_24, heq_34⟩ := p3k1_pair_sums hG hP
  obtain ⟨heq_1, heq_2, heq_3, heq_4, heq_all⟩ := p3k1_deg_sums hG hP
  refine ⟨h1111, h1110, h1101, h0111, h1011, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals linarith

/-- **Forced Parameters on `L_2(3)` (`k = 4`)**:
In any `srg(9, 4, 1, 2)`, every induced `P_3 ⊔ K_1` satisfies `(a, b₁, b₂) = (0, 1, 1)`. -/
theorem l23_p3k1_forced_params (hG : IsConwayFamily G 4) {v₁ v₂ v₃ v₄ : V}
    (hP : IsInducedP3K1 G v₁ v₂ v₃ v₄) :
    (G.neighborFinset v₁ ∩ G.neighborFinset v₃ ∩ G.neighborFinset v₄).card = 0 ∧
    (G.neighborFinset v₁ ∩ G.neighborFinset v₂ ∩ G.neighborFinset v₄).card = 1 ∧
    (G.neighborFinset v₂ ∩ G.neighborFinset v₃ ∩ G.neighborFinset v₄).card = 1 := by
  have hcards := p3k1_sigClass_cards hG hP
  have h0100_eq := hcards.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0000_eq := hcards.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h0100_nn : 0 ≤ sigCard G v₁ v₂ v₃ v₄ false true false false := Int.natCast_nonneg _
  have h0000_nn : 0 ≤ sigCard G v₁ v₂ v₃ v₄ false false false false := Int.natCast_nonneg _
  have hb1_le : (G.neighborFinset v₁ ∩ G.neighborFinset v₂ ∩ G.neighborFinset v₄).card ≤ 1 :=
    p3k1_b1_le_one hG hP
  have hb2_le : (G.neighborFinset v₂ ∩ G.neighborFinset v₃ ∩ G.neighborFinset v₄).card ≤ 1 :=
    p3k1_b2_le_one hG hP
  omega

end P3K1Signatures

/-! ### Section 2: Algebraic Verification of the Universal `(4, 6) sig = 3` Basis & Phase Transition -/

section PrismBasisVerification

/-- Elementary test vector `q_elem = [-1, 1, 1, -1, 1, 1, -1, -1]`. -/
def qElem : Fin 8 → ℚ :=
  ![-1, 1, 1, -1, 1, 1, -1, -1]

/-- The `L_2(3)` flag vector `F(L_2(3)) = [1, 0, 2, 2, 2, 0, 1, 0]` in the `(4, 6) sig = 3` basis. -/
def fVecL23 : Fin 8 → ℚ :=
  ![1, 0, 2, 2, 2, 0, 1, 0]

/-- Normalized `8 × 8` constant-term moment matrix `G_0^{norm}(k)` (parametrized by `t = k - 4`). -/
def basisG0 (k : ℚ) : Matrix (Fin 8) (Fin 8) ℚ :=
  let t := k - 4
  !![t * (t + 2) / 2 + 1, t, 2 * t + 2, 2, 2 * t, 2 * t - 1, 1, 2;
     t, t, 2, 0, 0, 1, 0, 2;
     2 * t + 2, 2, 2 * t + 4, 2, 6, 4, 2, 2;
     2, 0, 2, 2, 0, 0, 0, 0;
     2 * t, 0, 6, 0, 2 * t + 2, 6, 0, 0;
     2 * t - 1, 1, 4, 0, 6, 2 * t + 1, 0, 0;
     1, 0, 2, 0, 0, 0, 1, 0;
     2, 2, 2, 0, 0, 0, 0, 2]

/-- Universal constant basis matrix `G_4` in the `(4, 6) sig = 3` decomposition. -/
def basisG4 : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 4, 0, 0, 0;
     0, 0, 0, 4, 0, -4, 0, 0;
     0, 0, 0, 0, -4, 0, 2, 0;
     0, 0, 0, 0, 0, 2, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0]

/-- Universal constant basis matrix `G_6` in the `(4, 6) sig = 3` decomposition. -/
def basisG6 : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 2, 0, -2, 1, 0;
     0, 0, 0, 0, -2, 0, 0, 2;
     0, 2, 0, 0, 0, 0, 0, 2;
     0, 0, -2, 0, -2, -2, 0, 0;
     0, -2, 0, 0, -2, -2, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 2;
     0, 0, 2, 2, 0, 0, 2, 2]

/-- Universal constant basis matrix `G_7` in the `(4, 6) sig = 3` decomposition. -/
def basisG7 : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 4, 4, 0, 0;
     0, 0, 0, 4, 0, -4, 4, 0;
     0, 0, 0, 4, -4, -8, 0, 0;
     0, 0, 0, 0, 4, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0]

/-- Universal constant basis matrix `G_8` in the `(4, 6) sig = 3` decomposition. -/
def basisG8 : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 8, 4, 0, -8;
     0, 0, -8, 0, 0, -4, 0, -8;
     0, -8, 0, 8, -8, -16, 0, -8;
     0, 0, 8, 0, 8, 0, 8, 0;
     8, 0, -8, 8, 8, -16, 0, 0;
     4, -4, -16, 0, -16, 4, 0, 0;
     0, 0, 0, 8, 0, 0, 0, 0;
     -8, -8, -8, 0, 0, 0, 0, -8]

/-- Universal constant basis matrix `G_9` in the `(4, 6) sig = 3` decomposition. -/
def basisG9 : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 16, 8, 0, -16;
     0, 0, -16, 0, 0, -8, 0, -16;
     0, -16, 0, 16, -16, -32, 0, -16;
     0, 0, 16, 16, 32, 0, 16, 0;
     16, 0, -16, 32, 16, -48, 16, 0;
     8, -8, -32, 0, -48, -8, 0, 0;
     0, 0, 0, 16, 16, 0, 0, 0;
     -16, -16, -16, 0, 0, 0, 0, -16]

/-- The normalized LP-vertex moment matrix `M_k = G_0^{norm}(k) + (1/8) G_9`. -/
def lpMomentMatrix (k : ℚ) : Matrix (Fin 8) (Fin 8) ℚ :=
  basisG0 k + (1 / 8 : ℚ) • basisG9

/-- `q_elem` annihilates the `L_2(3)` flag vector `F(L_2(3))`. -/
theorem qElem_annihilates_fVecL23 : dotProduct qElem fVecL23 = 0 := by
  simp [dotProduct, qElem, fVecL23, Fin.sum_univ_eight]
  norm_num

/-- Quadratic evaluation on `G_0^{norm}(k)`: `q_elemᵀ G_0^{norm}(k) q_elem = (k^2 - 20k + 150) / 2`. -/
theorem qElem_quad_basisG0 (k : ℚ) :
    dotProduct qElem (basisG0 k *ᵥ qElem) = (k ^ 2 - 20 * k + 150) / 2 := by
  simp [dotProduct, Matrix.mulVec, qElem, basisG0, Fin.sum_univ_eight]
  ring

/-- Quadratic evaluation on `G_9`: `q_elemᵀ G_9 q_elem = -344`. -/
theorem qElem_quad_basisG9 :
    dotProduct qElem (basisG9 *ᵥ qElem) = -344 := by
  simp [dotProduct, Matrix.mulVec, qElem, basisG9, Fin.sum_univ_eight]
  norm_num

/-- **Exact Phase Transition Identity**:
`q_elemᵀ (G_0^{norm}(k) + (1/8) G_9) q_elem = (k - 4)(k - 16) / 2`. -/
theorem prism_phase_transition (k : ℚ) :
    dotProduct qElem (lpMomentMatrix k *ᵥ qElem) = (k - 4) * (k - 16) / 2 := by
  have hlin : dotProduct qElem (lpMomentMatrix k *ᵥ qElem) =
      dotProduct qElem (basisG0 k *ᵥ qElem) + (1 / 8 : ℚ) * dotProduct qElem (basisG9 *ᵥ qElem) := by
    dsimp only [lpMomentMatrix]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hlin, qElem_quad_basisG0 k, qElem_quad_basisG9]
  ring

/-- The prism quadratic form at `M_k` is strictly negative iff `4 < k < 16`. -/
theorem prism_phase_neg_iff (k : ℚ) :
    dotProduct qElem (lpMomentMatrix k *ᵥ qElem) < 0 ↔ 4 < k ∧ k < 16 := by
  rw [prism_phase_transition]
  constructor
  · intro h
    have hprod : (k - 4) * (k - 16) < 0 := by linarith
    rcases mul_neg_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨h1, h2⟩
    nlinarith

/-- **Uniqueness of Conway-99 in the Negative Phase**:
Among all nonempty Conway-family strongly regular graphs `srg(v, k, 1, 2)` with `k > 2`,
Conway-99 (`k = 14`) is the unique feasible parameter where the universal `(4, 6) sig = 3`
LP-vertex quadratic form `q_elemᵀ (G_0^{norm}(k) + (1/8) G_9) q_elem` is strictly negative. -/
theorem conway99_unique_negative_phase {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hG : IsConwayFamily G k) (hk : 2 < k) :
    dotProduct qElem (lpMomentMatrix (k : ℚ) *ᵥ qElem) < 0 ↔ k = 14 := by
  rw [prism_phase_neg_iff]
  have hiff := conway_family_unique_in_range hG hk
  constructor
  · rintro ⟨h4, h16⟩
    have h4' : 4 < k := by exact_mod_cast h4
    have h16' : k < 16 := by exact_mod_cast h16
    exact hiff.mp ⟨h4', h16'⟩
  · rintro rfl
    norm_num

/-- At `k = 14` (Conway-99), the phase-transition quadratic form evaluates to `-10`. -/
theorem prism_phase_at_conway99 :
    dotProduct qElem (lpMomentMatrix 14 *ᵥ qElem) = -10 := by
  rw [prism_phase_transition]
  norm_num

end PrismBasisVerification

end Graphs.Conway99
