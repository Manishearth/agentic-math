import Graphs.Conway99.P3Case2Spectral16
import Graphs.Conway99.P3Q2TriangleKernel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 `p = 3` Case 2: Generalized `V₀` `M_±` SoS PSD & Subset Lift, Collision Bridge, and Injective-`t₂` `I₁(12) ⊔ I₀(6)` Structure (`V5-3`)

Formalizes the generalized `V₀` quotient spectral lift and the complete `t₂` collision /
injective-`t₂` endgame structure for Conway-99 `p = 3` Case 2 (`Fix(g) ≅ K₃`, `a₁(g) = 6`) —
**pure-`ℤ`/`ℚ`, zero floating point, zero `√3`, zero `ℝ`, zero `native_decide`, zero extra
axioms**, building directly on `Case2Coclique.lean`, `P3Case2Spectral16.lean`,
`P3Q2TriangleKernel.lean`, and `P3RecSpecV0.lean`:

1. **Pure-`ℤ` `V₀` Sum-of-Squares PSD & Arbitrary `15 + |S|` Subset Lift
   (`case2_v0_sos_and_subset_psd_lift`):**
   - Proves exact pure-`ℤ` `V₀` sum-of-squares identities on all `35` coordinates `Fix(3) ⊕ Orbs(32)`:
     - `3 ∑_r (M₋Row w (inl r))² + ∑_i (M₋Row w (inr i))² = 189 · v0MMinusQuad w`
       (and `× 11` for `297 G - 99 A + 11 d dᵀ`),
     - `3 ∑_r (M₊Row w (inl r))² + ∑_i (M₊Row w (inr i))² = 231 · v0MPlusQuad w`.
   - For **ANY** subset `S ⊆ T ∪ I` (`15 + |S|` coordinates `Fix(3) ∪ U(12) ∪ S`), proves that
     the restricted quadratic forms (`v0SubMMinusQuad`, `v0SubMMinus99Quad`, `v0SubMPlusQuad`)
     are PSD and admit exact global `35`-coordinate kernel-lifts (`quad = 0 ↔ ∀ z, row z = 0`).
2. **Generalized `16 × 16` `M_±` PSD & Global Kernel-Lift for ANY `x ∈ T ∪ I`
   (`case2_gen16_mminus_mplus_psd_and_kernel_lift`):**
   - Extends `P3Case2Spectral16.lean`'s `16 × 16` Rayleigh engine (`Fix(3) ∪ U(12) ∪ {14}`) to
     **ANY** outer orbit `x ∈ T ∪ I` (`12 ≤ x.val`, covering BOTH triangle orbits `T = {12, 13}`
     with `Q[x, x] = 2` and ALL independent orbits `I = {14..31}` with `Q[x, x] = 0`, across
     `g5_q0`, `g6_q0`, and injective `t₂`), proving `evalMMinus16Gen ≥ 0`, `11 · evalMMinus16Gen ≥ 0`,
     `evalMPlus16Gen ≥ 0`, and exact global `35`-coordinate kernel-lifts.
3. **Same-Block & Cross-Block `t₂` Collision Bridge (`case2_t2_collision_bridge`):**
   - Defines `F.t2 : Fin 12 → Fin 32` (`F.t2 u = j ↔ F.Q u j = 2`, `F.t2 u ∈ iBlock`).
   - Proves the unconditional `Q = 2` degree budget on `I`:
     `|t₂⁻¹(x)| + deg_{Q₂(I)}(x) = 2` for every `x ∈ iBlock` (so `|t₂⁻¹(x)| ≤ 2`: zero `3`-way
     collisions).
   - Proves **same-block non-collision** (`u ≠ v ∧ u/4 = v/4 ⇒ t₂(u) ≠ t₂(v)` via `CardFix`,
     including all `6` adjacent pairs `{2k, 2k+1}` where `Q[2k, 2k+1] = 1`).
   - Proves `Function.Injective F.t2 ↔ (∀ u v, u/4 ≠ v/4 → F.t2 u ≠ F.t2 v)` (eliminating all
     cross-block collisions forces injective `t₂`!), and pins the exact `U`-profile of any
     colliding orbit (`2` in two distinct blocks `U_r, U_s`, exact two `1`s in the third block,
     and `0` `Q = 2` edges inside `I`).
4. **Injective-`t₂` `I₁(12) ⊔ I₀(6)` Structural Theorem (`case2_injective_t2_i1_i0_structure`):**
   - Whenever `Function.Injective F.t2`: `I` partitions into `I₁ = im(t₂)` (`|I₁| = 12`) and
     `I₀ = I \ I₁` (`|I₀| = 6`); every `x ∈ I₁` has exact `Q₂`-degree `1` in `U` (its unique
     `t₂`-preimage) and `1` in `I`; every `x ∈ I₀` has exact `Q₂`-degree `0` in `U` and `2` in `I`
     (with exact `2` `Q = 1` edges in every `U_r`); total undirected `Q = 2` edges inside `I`
     equal `12` (`24` directed); and `F.q2IGraph` has `12` degree-`1` vertices (`I₁`) and `6`
     degree-`2` vertices (`I₀`).
5. **Injective-`t₂` `Q₂(I)` Path-and-Cycle Component Decomposition & Cross-Block Endgame Corollary
   (`case2_injective_t2_q2I_components`):**
   - Proves `F.q2IGraph` is `K₃`-free (via `p3Case2_q2_graph_k3_free`).
   - Proves every connected component of `F.q2IGraph` is either a genuine **path** (`P_n`, `n ≥ 2`)
     with both endpoints in `I₁` and all interior vertices in `I₀`, or a genuine **cycle** (`C_n`)
     entirely inside `I₀` of length **`4 ≤ n ≤ 6`**.
   - Proves there are **exact `6` path components** and **at most `1` cycle component**, and
     packages the end-to-end corollary that eliminating all cross-block collisions forces this
     entire `I₁(12) ⊔ I₀(6)` regime.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section P3Case2InjectiveT2

/-! ### Section 1: Public Definitions (`V₀` Subset Support, Generalized `16 × 16`, `t₂`, `Q₂(I)`) -/

/-- The `20`-orbit outer block `T ∪ I = {12..31}` of a `Case2Frame`. -/
def case2OuterSet : Finset (Fin 32) := tBlock ∪ iBlock

/-- The `(15 + |S|)`-coordinate support `Fix(3) ∪ U(12) ∪ S` inside `V₀ = Fin 3 ⊕ Fin 32`. -/
def case2Support (S : Finset (Fin 32)) : Finset (Fin 3 ⊕ Fin 32) :=
  (Finset.univ.image Sum.inl) ∪ ((uAll ∪ S).image Sum.inr)

/-- Zero-pad a `V₀` vector `w` outside `case2Support S = Fix(3) ∪ U(12) ∪ S`. -/
def case2ZeroPad (S : Finset (Fin 32)) (w : Fin 3 ⊕ Fin 32 → ℤ) (x : Fin 3 ⊕ Fin 32) : ℤ :=
  if x ∈ case2Support S then w x else 0

/-- Restricted linear sum `d_Sᵀ w` on `case2Support S`. -/
def case2SubLin (S : Finset (Fin 32)) (w : Fin 3 ⊕ Fin 32 → ℤ) : ℤ :=
  ∑ x ∈ case2Support S, case2V0Weight x * w x

/-- Restricted Gram form `wᵀ G_S w` on `case2Support S`. -/
def case2SubGram (S : Finset (Fin 32)) (w : Fin 3 ⊕ Fin 32 → ℤ) : ℤ :=
  ∑ x ∈ case2Support S, case2V0Weight x * (w x * w x)

/-- Zero-pad a `16`-coordinate vector on `Fix(3) ∪ U(12) ∪ {x}` (`0..2 = Fix`, `3..14 = U`,
`15 = x`) to all `35` `V₀` coordinates, for **ANY** outer orbit `x : Fin 32` (`12 ≤ x.val`). -/
def case2Embed16At (x : Fin 32) (w : Fin 16 → ℤ) : Fin 3 ⊕ Fin 32 → ℤ
  | Sum.inl r => w ⟨r.val, by omega⟩
  | Sum.inr i =>
    if hi : i.val < 12 then w ⟨3 + i.val, by omega⟩
    else if i = x then w 15
    else 0

/-- Generalized sparse `16`-coordinate adjacency quadratic form `wᵀ A₁₆ w` for ANY `U`-config
`(p01, p02, p12)`, ANY `U`-attachment profile `qU : Fin 12 → ℕ`, and ANY diagonal multiplicity
`qDiag : ℕ` (`2` for `x ∈ T`, `0` for `x ∈ I`). -/
def case2Adj16Gen (p01 p02 p12 : Fin 4 → Fin 4) (qU : Fin 12 → ℕ) (qDiag : ℕ)
    (w : Fin 16 → ℤ) : ℤ :=
  2 * (w 0 * w 1 + w 0 * w 2 + w 1 * w 2) +
  6 * (w 0 * (w 3 + w 4 + w 5 + w 6) +
       w 1 * (w 7 + w 8 + w 9 + w 10) +
       w 2 * (w 11 + w 12 + w 13 + w 14)) +
  6 * (w 3 * w 4 + w 5 * w 6 + w 7 * w 8 + w 9 * w 10 + w 11 * w 12 + w 13 * w 14) +
  6 * ∑ a : Fin 4,
    (w ⟨3 + a.val, by omega⟩ * w ⟨7 + (p01 a).val, by omega⟩ +
     w ⟨3 + a.val, by omega⟩ * w ⟨11 + (p02 a).val, by omega⟩ +
     w ⟨7 + a.val, by omega⟩ * w ⟨11 + (p12 a).val, by omega⟩) +
  6 * w 15 * (∑ u : Fin 12, (qU u : ℤ) * w ⟨3 + u.val, by omega⟩) +
  3 * (qDiag : ℤ) * (w 15 * w 15)

/-- Generalized pure-`ℤ` `16 × 16` `M₋` form `wᵀ (27 G₁₆ - 9 A₁₆ + d₁₆ d₁₆ᵀ) w`. -/
def evalMMinus16Gen (p01 p02 p12 : Fin 4 → Fin 4) (qU : Fin 12 → ℕ) (qDiag : ℕ)
    (w : Fin 16 → ℤ) : ℤ :=
  27 * case2Gram16 w - 9 * case2Adj16Gen p01 p02 p12 qU qDiag w + case2Lin16 w * case2Lin16 w

/-- Generalized pure-`ℤ` `16 × 16` `M₊` form `wᵀ (44 G₁₆ + 11 A₁₆ - 2 d₁₆ d₁₆ᵀ) w`. -/
def evalMPlus16Gen (p01 p02 p12 : Fin 4 → Fin 4) (qU : Fin 12 → ℕ) (qDiag : ℕ)
    (w : Fin 16 → ℤ) : ℤ :=
  44 * case2Gram16 w + 11 * case2Adj16Gen p01 p02 p12 qU qDiag w -
    2 * (case2Lin16 w * case2Lin16 w)

/-- Predicate asserting that `S` is a path component of `H` of order `n ≥ 2` with its two endpoints
in `EndSet` and all interior vertices outside `EndSet`. -/
def IsPathComp {α : Type*} (H : SimpleGraph α) (S EndSet : Finset α) : Prop :=
  ∃ (n : ℕ) (hn : 2 ≤ n) (p : Fin n ≃ S),
    (p ⟨0, by omega⟩).1 ∈ EndSet ∧
    (p ⟨n - 1, by omega⟩).1 ∈ EndSet ∧
    (∀ k : Fin n, 0 < k.val → k.val + 1 < n → (p k).1 ∉ EndSet) ∧
    (∀ i j : Fin n, H.Adj (p i).1 (p j).1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)

/-- Predicate asserting that `S` is a cycle component of `H` of order `n ≥ 3` disjoint from
`EndSet`. -/
def IsCycleComp {α : Type*} (H : SimpleGraph α) (S EndSet : Finset α) : Prop :=
  ∃ (n : ℕ) (_ : 3 ≤ n) (p : Fin n ≃ S),
    (∀ k : Fin n, (p k).1 ∉ EndSet) ∧
    (∀ i j : Fin n, H.Adj (p i).1 (p j).1 ↔
      (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val)

open Classical in
/-- Vertex set `Finset α` of a connected component `C` of a finite graph `H`. -/
noncomputable def graphCompVerts {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (C : H.ConnectedComponent) : Finset α :=
  Finset.univ.filter fun x : α => H.connectedComponentMk x = C

open Classical in
/-- The finite set of all connected-component vertex sets of a finite graph `H`. -/
noncomputable def graphCompSet {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) : Finset (Finset α) :=
  Finset.univ.image fun x : α => graphCompVerts H (H.connectedComponentMk x)

open Classical in
/-- Path components of `H` (endpoints in `EndSet`, interior outside `EndSet`). -/
noncomputable def graphPathComps {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (EndSet : Finset α) : Finset (Finset α) :=
  (graphCompSet H).filter fun S => IsPathComp H S EndSet

open Classical in
/-- Cycle components of `H` (entirely outside `EndSet`). -/
noncomputable def graphCycleComps {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (EndSet : Finset α) : Finset (Finset α) :=
  (graphCompSet H).filter fun S => IsCycleComp H S EndSet

section FrameDefs

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {g : G ≃g G} (F : Case2Frame G g)

/-- Restricted adjacency quadratic form `wᵀ A_S w` on `case2Support S`. -/
def Case2Frame.v0SubAdjQuad (S : Finset (Fin 32)) (w : Fin 3 ⊕ Fin 32 → ℤ) : ℤ :=
  ∑ x ∈ case2Support S, ∑ y ∈ case2Support S, F.v0Adj x y * (w x * w y)

/-- Restricted `M₋` quadratic form `wᵀ (27 G_S - 9 A_S + d_S d_Sᵀ) w` on `case2Support S`. -/
def Case2Frame.v0SubMMinusQuad (S : Finset (Fin 32)) (w : Fin 3 ⊕ Fin 32 → ℤ) : ℤ :=
  27 * case2SubGram S w - 9 * F.v0SubAdjQuad S w + case2SubLin S w * case2SubLin S w

/-- Restricted scaled `M₋` form `wᵀ (297 G_S - 99 A_S + 11 d_S d_Sᵀ) w` on `case2Support S`. -/
def Case2Frame.v0SubMMinus99Quad (S : Finset (Fin 32)) (w : Fin 3 ⊕ Fin 32 → ℤ) : ℤ :=
  297 * case2SubGram S w - 99 * F.v0SubAdjQuad S w + 11 * (case2SubLin S w * case2SubLin S w)

/-- Restricted `M₊` quadratic form `wᵀ (44 G_S + 11 A_S - 2 d_S d_Sᵀ) w` on `case2Support S`. -/
def Case2Frame.v0SubMPlusQuad (S : Finset (Fin 32)) (w : Fin 3 ⊕ Fin 32 → ℤ) : ℤ :=
  44 * case2SubGram S w + 11 * F.v0SubAdjQuad S w - 2 * (case2SubLin S w * case2SubLin S w)

/-- The unique `Q = 2` partner `t₂(u) ∈ I` (`14 ≤ (F.t2 u).val`) of a neighborhood orbit
`u : Fin 12` (representing orbit `⟨u.val, by omega⟩ ∈ U`). -/
noncomputable def Case2Frame.t2 (u : Fin 12) : Fin 32 :=
  Classical.choose (F.existsUnique_t2 (u := ⟨u.val, by omega⟩) u.isLt)

/-- Image `I₁ = im(t₂) ⊆ I` of `t₂ : Fin 12 → Fin 32`. -/
noncomputable def Case2Frame.i1Set : Finset (Fin 32) :=
  Finset.univ.image F.t2

/-- Complement `I₀ = I \ im(t₂)` inside `iBlock`. -/
noncomputable def Case2Frame.i0Set : Finset (Fin 32) :=
  iBlock \ F.i1Set

/-- Canonical enumeration of the `18` independent outer orbits `I = {14..31}` by `Fin 18`. -/
def case2IOrb (k : Fin 18) : Fin 32 := ⟨14 + k.val, by omega⟩

/-- The `Q = 2` simple graph `Q₂(I)` on the `18` independent outer orbits `I = {14..31}`
(indexed by `Fin 18` via `case2IOrb`). -/
def Case2Frame.q2IGraph : SimpleGraph (Fin 18) where
  Adj x y := F.Q (case2IOrb x) (case2IOrb y) = 2
  symm := ⟨fun _ _ h => by rw [F.Q_symm]; exact h⟩
  loopless := ⟨fun x h => by
    rw [F.Q_diag (case2IOrb x), ite_eq_right (by dsimp [case2IOrb]; omega)] at h
    omega⟩

instance Case2Frame.decidableRelQ2IGraph : DecidableRel F.q2IGraph.Adj :=
  fun x y => inferInstanceAs (Decidable (F.Q (case2IOrb x) (case2IOrb y) = 2))

open Classical in
/-- Subset of `Fin 18` corresponding to `I₁ = im(t₂)`. -/
noncomputable def Case2Frame.i1Sub : Finset (Fin 18) :=
  Finset.univ.filter fun x : Fin 18 => case2IOrb x ∈ F.i1Set

/-- Vertex set `Finset (Fin 18)` of a connected component `C` of `F.q2IGraph`. -/
noncomputable abbrev Case2Frame.q2ICompVerts (C : F.q2IGraph.ConnectedComponent) : Finset (Fin 18) :=
  graphCompVerts F.q2IGraph C

/-- The finite set of all connected-component vertex sets of `F.q2IGraph`. -/
noncomputable abbrev Case2Frame.q2ICompSet : Finset (Finset (Fin 18)) :=
  graphCompSet F.q2IGraph

/-- Path components of `F.q2IGraph` (endpoints in `I₁`, interior in `I₀`). -/
noncomputable abbrev Case2Frame.q2IPathComps : Finset (Finset (Fin 18)) :=
  graphPathComps F.q2IGraph F.i1Sub

/-- Cycle components of `F.q2IGraph` (entirely inside `I₀`). -/
noncomputable abbrev Case2Frame.q2ICycleComps : Finset (Finset (Fin 18)) :=
  graphCycleComps F.q2IGraph F.i1Sub

private lemma case2IOrb_mem_iBlock (k : Fin 18) : case2IOrb k ∈ iBlock :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [case2IOrb]; omega⟩

private lemma case2IOrb_inj : Function.Injective case2IOrb := fun a b h =>
  Fin.ext (by have := congrArg (Fin.val : Fin 32 → ℕ) h; dsimp [case2IOrb] at this; omega)

private lemma Case2Frame.mem_i1Sub (x : Fin 18) : x ∈ F.i1Sub ↔ case2IOrb x ∈ F.i1Set := by
  classical simp [Case2Frame.i1Sub]

/-! ### Section 2: Pure-`ℤ` `V₀` SoS Identities & Arbitrary `15 + |S|` Subset PSD / Kernel-Lift -/

private lemma case2OuterSet_iff (i : Fin 32) : i ∈ case2OuterSet ↔ 12 ≤ i.val := by
  simp only [case2OuterSet, tBlock, iBlock, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
  change (i.val = 12 ∨ i.val = 13) ∨ 14 ≤ i.val ↔ 12 ≤ i.val
  omega

private lemma uAll_card_12 : uAll.card = 12 := by
  have : uAll = Finset.univ.filter (fun i : Fin 32 => i.val < 12) := rfl
  rw [this]; decide

private lemma iBlock_card_18 : iBlock.card = 18 := by
  have : iBlock = Finset.univ.filter (fun i : Fin 32 => 14 ≤ i.val) := rfl
  rw [this]; decide

private lemma sum_uBlock0' {α : Type*} [AddCommMonoid α] (f : Fin 32 → α) :
    ∑ j ∈ uBlock 0, f j = f 0 + (f 1 + (f 2 + f 3)) := by
  have h : uBlock 0 = {0, 1, 2, 3} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma sum_uBlock1' {α : Type*} [AddCommMonoid α] (f : Fin 32 → α) :
    ∑ j ∈ uBlock 1, f j = f 4 + (f 5 + (f 6 + f 7)) := by
  have h : uBlock 1 = {4, 5, 6, 7} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma sum_uBlock2' {α : Type*} [AddCommMonoid α] (f : Fin 32 → α) :
    ∑ j ∈ uBlock 2, f j = f 8 + (f 9 + (f 10 + f 11)) := by
  have h : uBlock 2 = {8, 9, 10, 11} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma sum_uAll_split' {α : Type*} [AddCommMonoid α] (f : Fin 32 → α) :
    ∑ j ∈ uAll, f j = (∑ j ∈ uBlock 0, f j) + (∑ j ∈ uBlock 1, f j) + ∑ j ∈ uBlock 2, f j := by
  have heq : uAll = uBlock 0 ∪ uBlock 1 ∪ uBlock 2 := by decide
  have hd01 : Disjoint (uBlock 0) (uBlock 1) := by decide
  have hd012 : Disjoint (uBlock 0 ∪ uBlock 1) (uBlock 2) := by decide
  rw [heq, Finset.sum_union hd012, Finset.sum_union hd01]

private lemma sum_uAll_12' {α : Type*} [AddCommMonoid α] (f : Fin 32 → α) :
    ∑ j ∈ uAll, f j =
      (f 0 + (f 1 + (f 2 + f 3))) + (f 4 + (f 5 + (f 6 + f 7))) +
      (f 8 + (f 9 + (f 10 + f 11))) := by
  rw [sum_uAll_split', sum_uBlock0', sum_uBlock1', sum_uBlock2']

private lemma case2Support_card {S : Finset (Fin 32)} (hS : S ⊆ case2OuterSet) :
    (case2Support S).card = 15 + S.card := by
  have hdisjLR : Disjoint (Finset.univ.image (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 32))
      ((uAll ∪ S).image Sum.inr) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
    cases hi
  have hdisjUS : Disjoint uAll S := by
    rw [Finset.disjoint_left]; intro i hiU hiS
    have hlt : i.val < 12 := (Finset.mem_filter.mp hiU).2
    have hge : 12 ≤ i.val := (case2OuterSet_iff i).mp (hS hiS)
    omega
  rw [case2Support, Finset.card_union_of_disjoint hdisjLR,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective,
    Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint hdisjUS, uAll_card_12]
  omega

private lemma Case2Frame.sum_univ_split_v0 (h : V → ℤ) :
    ∑ v : V, h v =
      (∑ r : Fin 3, h (F.fix r)) + ∑ i : Fin 32, ∑ s : Fin 3, h (F.orbVert i s) := by
  rw [← Fintype.sum_equiv F.vertEquiv (fun x => h (F.vertEquiv x)) h (fun _ => rfl),
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

private lemma Case2Frame.liftV0_fix' (w : Fin 3 ⊕ Fin 32 → ℤ) (r : Fin 3) :
    F.liftV0 w (F.fix r) = w (Sum.inl r) := by
  dsimp only [Case2Frame.liftV0]
  have h : F.vertEquiv (Sum.inl r) = F.fix r := rfl
  rw [← h, Equiv.symm_apply_apply]

private lemma Case2Frame.liftV0_orbVert' (w : Fin 3 ⊕ Fin 32 → ℤ) (i : Fin 32) (s : Fin 3) :
    F.liftV0 w (F.orbVert i s) = w (Sum.inr i) := by
  dsimp only [Case2Frame.liftV0]
  have h : F.vertEquiv (Sum.inr (i, s)) = F.orbVert i s := rfl
  rw [← h, Equiv.symm_apply_apply]

private lemma Case2Frame.liftV0_sum' (w : Fin 3 ⊕ Fin 32 → ℤ) :
    ∑ v : V, F.liftV0 w v = case2V0LinearSum w := by
  rw [F.sum_univ_split_v0, case2V0LinearSum, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => by rw [F.liftV0_fix']; simp [case2V0Weight]
  · refine Finset.sum_congr rfl fun i _ => by
      simp only [F.liftV0_orbVert', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, case2V0Weight]
      norm_num

private lemma Case2Frame.liftV0_sq_sum' (w : Fin 3 ⊕ Fin 32 → ℤ) :
    ∑ v : V, F.liftV0 w v * F.liftV0 w v = case2V0GramQuad w := by
  rw [F.sum_univ_split_v0, case2V0GramQuad, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => by rw [F.liftV0_fix']; simp [case2V0Weight]
  · refine Finset.sum_congr rfl fun i _ => by
      simp only [F.liftV0_orbVert', Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, case2V0Weight]
      norm_num

private lemma Case2Frame.liftV0_nb_fix' (w : Fin 3 ⊕ Fin 32 → ℤ) (r : Fin 3) :
    ∑ u ∈ G.neighborFinset (F.fix r), F.liftV0 w u = F.v0AdjMul w (Sum.inl r) := by
  have hflt : ∑ u ∈ G.neighborFinset (F.fix r), F.liftV0 w u =
      ∑ u : V, if G.Adj (F.fix r) u then F.liftV0 w u else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  rw [hflt, F.sum_univ_split_v0, Case2Frame.v0AdjMul, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [F.liftV0_fix']
    by_cases hrs : r ≠ s
    · simp [Case2Frame.v0Adj, hrs, F.fix_adj r s hrs]
    · push Not at hrs; subst hrs; simp [Case2Frame.v0Adj]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [F.liftV0_orbVert', F.fix_adj_orbVert]
    by_cases hi : i.val / 4 = r.val <;> simp [Case2Frame.v0Adj, hi]

private lemma Case2Frame.liftV0_nb_orb' (w : Fin 3 ⊕ Fin 32 → ℤ) (i : Fin 32) (t : Fin 3) :
    3 * (∑ u ∈ G.neighborFinset (F.orbVert i t), F.liftV0 w u) = F.v0AdjMul w (Sum.inr i) := by
  have hflt : ∑ u ∈ G.neighborFinset (F.orbVert i t), F.liftV0 w u =
      ∑ u : V, if G.Adj (F.orbVert i t) u then F.liftV0 w u else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  rw [hflt, F.sum_univ_split_v0, mul_add, Case2Frame.v0AdjMul, Fintype.sum_sum_type]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [F.liftV0_fix']
    by_cases hi : i.val / 4 = r.val
    · have hadj : G.Adj (F.orbVert i t) (F.fix r) := ((F.fix_adj_orbVert r i t).mpr hi).symm
      simp [Case2Frame.v0Adj, hi, hadj]
    · have hna : ¬ G.Adj (F.orbVert i t) (F.fix r) := fun h => hi ((F.fix_adj_orbVert r i t).mp h.symm)
      simp [Case2Frame.v0Adj, hi, hna]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [F.liftV0_orbVert']
    have hcard : (∑ s : Fin 3, if G.Adj (F.orbVert i t) (F.orbVert j s) then w (Sum.inr j) else 0) =
        (F.Q i j : ℤ) * w (Sum.inr j) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hbij : (Finset.univ.filter fun s : Fin 3 => G.Adj (F.orbVert i t) (F.orbVert j s)).card =
          (G.neighborFinset (F.orbVert i t) ∩ F.orb j).card := by
        refine Finset.card_bij (fun s _ => F.orbVert j s) ?_
          (fun _ _ _ _ h => (F.orbVert_inj h).2) ?_
        · intro s hs
          exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hs).2,
             Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        · intro u hu
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).2
          exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hu).1⟩, rfl⟩
      rw [hbij, F.Q_shift_inv i j t]
    rw [hcard, Case2Frame.v0Adj, mul_assoc]

private lemma Case2Frame.liftV0_adj_quad' (w : Fin 3 ⊕ Fin 32 → ℤ) :
    ∑ v : V, ∑ u ∈ G.neighborFinset v, F.liftV0 w v * F.liftV0 w u = F.v0AdjQuad w := by
  have hfac : ∀ v : V, ∑ u ∈ G.neighborFinset v, F.liftV0 w v * F.liftV0 w u =
      F.liftV0 w v * ∑ u ∈ G.neighborFinset v, F.liftV0 w u := fun v => (Finset.mul_sum ..).symm
  simp_rw [hfac]
  rw [F.sum_univ_split_v0, Case2Frame.v0AdjQuad, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => by rw [F.liftV0_fix', F.liftV0_nb_fix']
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hconst : ∀ t : Fin 3,
        ∑ u ∈ G.neighborFinset (F.orbVert i t), F.liftV0 w u =
          ∑ u ∈ G.neighborFinset (F.orbVert i 0), F.liftV0 w u := fun t => by
      have h1 := F.liftV0_nb_orb' w i t
      have h0 := F.liftV0_nb_orb' w i 0
      omega
    simp_rw [F.liftV0_orbVert', hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h0 := F.liftV0_nb_orb' w i 0
    push_cast; rw [← h0]; ring

private lemma Case2Frame.v0_mminus_sos (w : Fin 3 ⊕ Fin 32 → ℤ) :
    3 * (∑ r : Fin 3, (F.v0MMinusRow w (Sum.inl r)) ^ 2) +
      (∑ i : Fin 32, (F.v0MMinusRow w (Sum.inr i)) ^ 2) = 189 * F.v0MMinusQuad w := by
  have hidM := conway99_mminus_sum_sq_identity_int F.hG (F.liftV0 w)
  dsimp only at hidM
  rw [F.liftV0_sum', F.liftV0_sq_sum', F.liftV0_adj_quad'] at hidM
  have hlhs : 63 * (9 * (3 * case2V0GramQuad w - F.v0AdjQuad w) +
      case2V0LinearSum w * case2V0LinearSum w) = 63 * F.v0MMinusQuad w := by
    dsimp only [Case2Frame.v0MMinusQuad]; ring
  rw [hlhs] at hidM
  have hsplit : 3 * ∑ v : V, (9 * (3 * F.liftV0 w v - ∑ u ∈ G.neighborFinset v, F.liftV0 w u) +
        case2V0LinearSum w) *
      (9 * (3 * F.liftV0 w v - ∑ u ∈ G.neighborFinset v, F.liftV0 w u) + case2V0LinearSum w) =
      3 * (∑ r : Fin 3, (F.v0MMinusRow w (Sum.inl r)) ^ 2) +
        (∑ i : Fin 32, (F.v0MMinusRow w (Sum.inr i)) ^ 2) := by
    rw [F.sum_univ_split_v0, mul_add]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [F.liftV0_fix', F.liftV0_nb_fix']
      dsimp only [Case2Frame.v0MMinusRow, case2V0Weight]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : ∀ s : Fin 3,
          (9 * (3 * F.liftV0 w (F.orbVert i s) -
            ∑ u ∈ G.neighborFinset (F.orbVert i s), F.liftV0 w u) + case2V0LinearSum w) *
          (9 * (3 * F.liftV0 w (F.orbVert i s) -
            ∑ u ∈ G.neighborFinset (F.orbVert i s), F.liftV0 w u) + case2V0LinearSum w) =
          (9 * (3 * w (Sum.inr i) -
            ∑ u ∈ G.neighborFinset (F.orbVert i 0), F.liftV0 w u) + case2V0LinearSum w) ^ 2 := fun s => by
        rw [F.liftV0_orbVert']
        have hnb : ∑ u ∈ G.neighborFinset (F.orbVert i s), F.liftV0 w u =
            ∑ u ∈ G.neighborFinset (F.orbVert i 0), F.liftV0 w u := by
          have hs := F.liftV0_nb_orb' w i s; have h0 := F.liftV0_nb_orb' w i 0; omega
        rw [hnb]; ring
      rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have h3 := F.liftV0_nb_orb' w i 0
      dsimp only [Case2Frame.v0MMinusRow, case2V0Weight]
      have hstep : 3 * ((3 : ℤ) * (9 * (3 * w (Sum.inr i) -
            ∑ u ∈ G.neighborFinset (F.orbVert i 0), F.liftV0 w u) + case2V0LinearSum w) ^ 2) =
          (27 * 3 * w (Sum.inr i) -
            9 * (3 * ∑ u ∈ G.neighborFinset (F.orbVert i 0), F.liftV0 w u) +
            3 * case2V0LinearSum w) ^ 2 := by ring
      rw [h3] at hstep
      exact_mod_cast hstep
  have hmul := congrArg (3 * ·) hidM
  rw [hsplit] at hmul
  linarith

private lemma Case2Frame.v0_mplus_sos (w : Fin 3 ⊕ Fin 32 → ℤ) :
    3 * (∑ r : Fin 3, (F.v0MPlusRow w (Sum.inl r)) ^ 2) +
      (∑ i : Fin 32, (F.v0MPlusRow w (Sum.inr i)) ^ 2) = 231 * F.v0MPlusQuad w := by
  have hidP := conway99_mplus_sum_sq_identity_int F.hG (F.liftV0 w)
  dsimp only at hidP
  rw [F.liftV0_sum', F.liftV0_sq_sum', F.liftV0_adj_quad'] at hidP
  have hlhs : 77 * (11 * (4 * case2V0GramQuad w + F.v0AdjQuad w) -
      2 * (case2V0LinearSum w * case2V0LinearSum w)) = 77 * F.v0MPlusQuad w := by
    dsimp only [Case2Frame.v0MPlusQuad]; ring
  rw [hlhs] at hidP
  have hsplit : 3 * ∑ v : V, (11 * (4 * F.liftV0 w v + ∑ u ∈ G.neighborFinset v, F.liftV0 w u) -
        2 * case2V0LinearSum w) *
      (11 * (4 * F.liftV0 w v + ∑ u ∈ G.neighborFinset v, F.liftV0 w u) -
        2 * case2V0LinearSum w) =
      3 * (∑ r : Fin 3, (F.v0MPlusRow w (Sum.inl r)) ^ 2) +
        (∑ i : Fin 32, (F.v0MPlusRow w (Sum.inr i)) ^ 2) := by
    rw [F.sum_univ_split_v0, mul_add]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [F.liftV0_fix', F.liftV0_nb_fix']
      dsimp only [Case2Frame.v0MPlusRow, case2V0Weight]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : ∀ s : Fin 3,
          (11 * (4 * F.liftV0 w (F.orbVert i s) +
            ∑ u ∈ G.neighborFinset (F.orbVert i s), F.liftV0 w u) - 2 * case2V0LinearSum w) *
          (11 * (4 * F.liftV0 w (F.orbVert i s) +
            ∑ u ∈ G.neighborFinset (F.orbVert i s), F.liftV0 w u) - 2 * case2V0LinearSum w) =
          (11 * (4 * w (Sum.inr i) +
            ∑ u ∈ G.neighborFinset (F.orbVert i 0), F.liftV0 w u) - 2 * case2V0LinearSum w) ^ 2 := fun s => by
        rw [F.liftV0_orbVert']
        have hnb : ∑ u ∈ G.neighborFinset (F.orbVert i s), F.liftV0 w u =
            ∑ u ∈ G.neighborFinset (F.orbVert i 0), F.liftV0 w u := by
          have hs := F.liftV0_nb_orb' w i s; have h0 := F.liftV0_nb_orb' w i 0; omega
        rw [hnb]; ring
      rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have h3 := F.liftV0_nb_orb' w i 0
      dsimp only [Case2Frame.v0MPlusRow, case2V0Weight]
      have hstep : 3 * ((3 : ℤ) * (11 * (4 * w (Sum.inr i) +
            ∑ u ∈ G.neighborFinset (F.orbVert i 0), F.liftV0 w u) - 2 * case2V0LinearSum w) ^ 2) =
          (44 * 3 * w (Sum.inr i) +
            11 * (3 * ∑ u ∈ G.neighborFinset (F.orbVert i 0), F.liftV0 w u) -
            2 * 3 * case2V0LinearSum w) ^ 2 := by ring
      rw [h3] at hstep
      exact_mod_cast hstep
  have hmul := congrArg (3 * ·) hidP
  rw [hsplit] at hmul
  linarith

private lemma case2ZeroPad_lin (S : Finset (Fin 32)) (w : Fin 3 ⊕ Fin 32 → ℤ) :
    case2V0LinearSum (case2ZeroPad S w) = case2SubLin S w := by
  rw [case2V0LinearSum, case2SubLin, ← Finset.sum_subset (Finset.subset_univ (case2Support S))]
  · refine Finset.sum_congr rfl fun x hx => by simp [case2ZeroPad, hx]
  · intro x _ hx; simp [case2ZeroPad, hx]

private lemma case2ZeroPad_gram (S : Finset (Fin 32)) (w : Fin 3 ⊕ Fin 32 → ℤ) :
    case2V0GramQuad (case2ZeroPad S w) = case2SubGram S w := by
  rw [case2V0GramQuad, case2SubGram, ← Finset.sum_subset (Finset.subset_univ (case2Support S))]
  · refine Finset.sum_congr rfl fun x hx => by simp [case2ZeroPad, hx]
  · intro x _ hx; simp [case2ZeroPad, hx]

private lemma Case2Frame.zeroPad_adj_quad (S : Finset (Fin 32)) (w : Fin 3 ⊕ Fin 32 → ℤ) :
    F.v0AdjQuad (case2ZeroPad S w) = F.v0SubAdjQuad S w := by
  rw [Case2Frame.v0AdjQuad, Case2Frame.v0SubAdjQuad,
    ← Finset.sum_subset (Finset.subset_univ (case2Support S))]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Case2Frame.v0AdjMul, Finset.mul_sum,
      ← Finset.sum_subset (Finset.subset_univ (case2Support S))]
    · refine Finset.sum_congr rfl fun y hy => by simp [case2ZeroPad, hx, hy]; ring
    · intro y _ hy; simp [case2ZeroPad, hy]
  · intro x _ hx; simp [case2ZeroPad, hx]

/-- **Theorem 1 (`case2_v0_sos_and_subset_psd_lift` — Pure-`ℤ` `V₀` SoS PSD & Arbitrary `15 + |S|`
Subset Lift):**
For **ANY** `Case2Frame G g`:
1. On all `35` `V₀` coordinates `Fix(3) ⊕ Orbs(32)`, both `M₋` (`27 G - 9 A + d dᵀ`, and `× 11` for
   `297 G - 99 A + 11 d dᵀ`) and `M₊` (`44 G + 11 A - 2 d dᵀ`) satisfy exact pure-`ℤ`
   sum-of-squares identities (`189 · M₋` and `231 · M₊`);
2. For **ANY** subset `S ⊆ T ∪ I` (`case2OuterSet`), `case2Support S = Fix(3) ∪ U(12) ∪ S` has
   exact cardinality `15 + |S|`, the restricted quadratic forms (`v0SubMMinusQuad`,
   `v0SubMMinus99Quad`, `v0SubMPlusQuad`) agree with zero-padded `V₀` forms, satisfy exact
   pure-`ℤ` SoS PSD (`≥ 0`), and lift vanishing globally to all `35` `V₀` row equations. -/
theorem case2_v0_sos_and_subset_psd_lift :
    (∀ w : Fin 3 ⊕ Fin 32 → ℤ,
      3 * (∑ r : Fin 3, (F.v0MMinusRow w (Sum.inl r)) ^ 2) +
        (∑ i : Fin 32, (F.v0MMinusRow w (Sum.inr i)) ^ 2) = 189 * F.v0MMinusQuad w ∧
      33 * (∑ r : Fin 3, (F.v0MMinusRow w (Sum.inl r)) ^ 2) +
        11 * (∑ i : Fin 32, (F.v0MMinusRow w (Sum.inr i)) ^ 2) = 189 * F.v0MMinus99Quad w ∧
      3 * (∑ r : Fin 3, (F.v0MPlusRow w (Sum.inl r)) ^ 2) +
        (∑ i : Fin 32, (F.v0MPlusRow w (Sum.inr i)) ^ 2) = 231 * F.v0MPlusQuad w) ∧
    (∀ S : Finset (Fin 32), S ⊆ case2OuterSet →
      (case2Support S).card = 15 + S.card ∧
      ∀ w : Fin 3 ⊕ Fin 32 → ℤ,
        let wp := case2ZeroPad S w
        F.v0SubMMinusQuad S w = F.v0MMinusQuad wp ∧
        F.v0SubMMinus99Quad S w = 11 * F.v0SubMMinusQuad S w ∧
        F.v0SubMPlusQuad S w = F.v0MPlusQuad wp ∧
        0 ≤ F.v0SubMMinusQuad S w ∧
        0 ≤ F.v0SubMMinus99Quad S w ∧
        0 ≤ F.v0SubMPlusQuad S w ∧
        (F.v0SubMMinusQuad S w = 0 ↔ ∀ z : Fin 3 ⊕ Fin 32, F.v0MMinusRow wp z = 0) ∧
        (F.v0SubMMinus99Quad S w = 0 ↔ ∀ z : Fin 3 ⊕ Fin 32, 11 * F.v0MMinusRow wp z = 0) ∧
        (F.v0SubMPlusQuad S w = 0 ↔ ∀ z : Fin 3 ⊕ Fin 32, F.v0MPlusRow wp z = 0)) := by
  refine ⟨fun w => ?_, fun S hS => ?_⟩
  · have hm := F.v0_mminus_sos w
    have hp := F.v0_mplus_sos w
    have h99 : F.v0MMinus99Quad w = 11 * F.v0MMinusQuad w := by
      dsimp only [Case2Frame.v0MMinus99Quad, Case2Frame.v0MMinusQuad]; ring
    exact ⟨hm, by rw [h99]; linarith, hp⟩
  · refine ⟨case2Support_card hS, fun w => ?_⟩
    intro wp
    have hm_eq : F.v0SubMMinusQuad S w = F.v0MMinusQuad wp := by
      dsimp only [Case2Frame.v0SubMMinusQuad, Case2Frame.v0MMinusQuad, wp]
      rw [case2ZeroPad_lin, case2ZeroPad_gram, F.zeroPad_adj_quad]
    have h99_eq : F.v0SubMMinus99Quad S w = 11 * F.v0SubMMinusQuad S w := by
      dsimp only [Case2Frame.v0SubMMinus99Quad, Case2Frame.v0SubMMinusQuad]; ring
    have h99_pad : F.v0SubMMinus99Quad S w = F.v0MMinus99Quad wp := by
      dsimp only [Case2Frame.v0SubMMinus99Quad, Case2Frame.v0MMinus99Quad, wp]
      rw [case2ZeroPad_lin, case2ZeroPad_gram, F.zeroPad_adj_quad]
    have hp_eq : F.v0SubMPlusQuad S w = F.v0MPlusQuad wp := by
      dsimp only [Case2Frame.v0SubMPlusQuad, Case2Frame.v0MPlusQuad, wp]
      rw [case2ZeroPad_lin, case2ZeroPad_gram, F.zeroPad_adj_quad]
    obtain ⟨hnnM, hnn99, hkerM, hker99⟩ := case2_v0_mminus_psd_and_kernel_lift F wp
    obtain ⟨hnnP, hkerP⟩ := case2_v0_mplus_psd_and_kernel_lift F wp
    rw [← hm_eq] at hnnM hkerM
    rw [← h99_pad] at hnn99 hker99
    rw [← hp_eq] at hnnP hkerP
    exact ⟨hm_eq, h99_eq, hp_eq, hnnM, hnn99, hnnP, hkerM, hker99, hkerP⟩

/-! ### Section 3: Generalized `16 × 16` `M_±` PSD & Global Kernel-Lift for ANY `x ∈ T ∪ I` -/

private lemma case2Embed16At_lin {x : Fin 32} (hx : 12 ≤ x.val) (w : Fin 16 → ℤ) :
    case2V0LinearSum (case2Embed16At x w) = case2Lin16 w := by
  have hx_notU : x ∉ uAll := fun h => by
    have := (Finset.mem_filter.mp h).2; omega
  rw [case2V0LinearSum, Fintype.sum_sum_type, Fin.sum_univ_three]
  have hsub : ∑ i : Fin 32, case2V0Weight (Sum.inr i) * case2Embed16At x w (Sum.inr i) =
      ∑ i ∈ insert x uAll, case2V0Weight (Sum.inr i) * case2Embed16At x w (Sum.inr i) := by
    rw [← Finset.sum_subset (Finset.subset_univ (insert x uAll))]
    intro i _ hi
    simp only [Finset.mem_insert, uAll, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
    simp [case2Embed16At, hi.1, hi.2]
  rw [hsub, Finset.sum_insert hx_notU, sum_uAll_12']
  have hxv : case2Embed16At x w (Sum.inr x) = w 15 := by
    simp [case2Embed16At, show ¬ x.val < 12 by omega]
  rw [hxv]
  dsimp only [case2V0Weight, case2Embed16At, case2Lin16]
  norm_num; ring

private lemma case2Embed16At_gram {x : Fin 32} (hx : 12 ≤ x.val) (w : Fin 16 → ℤ) :
    case2V0GramQuad (case2Embed16At x w) = case2Gram16 w := by
  have hx_notU : x ∉ uAll := fun h => by
    have := (Finset.mem_filter.mp h).2; omega
  rw [case2V0GramQuad, Fintype.sum_sum_type, Fin.sum_univ_three]
  have hsub : ∑ i : Fin 32, case2V0Weight (Sum.inr i) *
        (case2Embed16At x w (Sum.inr i) * case2Embed16At x w (Sum.inr i)) =
      ∑ i ∈ insert x uAll, case2V0Weight (Sum.inr i) *
        (case2Embed16At x w (Sum.inr i) * case2Embed16At x w (Sum.inr i)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (insert x uAll))]
    intro i _ hi
    simp only [Finset.mem_insert, uAll, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
    simp [case2Embed16At, hi.1, hi.2]
  rw [hsub, Finset.sum_insert hx_notU, sum_uAll_12']
  have hxv : case2Embed16At x w (Sum.inr x) = w 15 := by
    simp [case2Embed16At, show ¬ x.val < 12 by omega]
  rw [hxv]
  dsimp only [case2V0Weight, case2Embed16At, case2Gram16]
  norm_num; ring

private lemma cross_block_sum_eq' (p : Fin 4 → Fin 4) (f g : Fin 4 → ℤ) :
    ∑ a : Fin 4, ∑ b : Fin 4, (if p a = b then (1 : ℤ) else 0) * (f a * g b) =
      ∑ a : Fin 4, f a * g (p a) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpt : ∀ b : Fin 4, (if p a = b then (1 : ℤ) else 0) * (f a * g b) =
      if p a = b then f a * g b else 0 := fun b => by split_ifs <;> ring
  simp_rw [hpt]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma Case2Frame.embed16At_adj_quad {p01 p02 p12 : Fin 4 → Fin 4}
    (hU : F.HasCase2UConfig p01 p02 p12) {x : Fin 32} (hx : 12 ≤ x.val) (w : Fin 16 → ℤ) :
    F.v0AdjQuad (case2Embed16At x w) =
      case2Adj16Gen p01 p02 p12 (fun u : Fin 12 => F.Q x ⟨u.val, by omega⟩) (F.Q x x) w := by
  rcases hU with ⟨h01, h02, h12⟩
  have hU0 := F.Q_u0_internal
  have hU1 := F.Q_u1_internal
  have hU2 := F.Q_u_internal 2
  have hx_notU : x ∉ uAll := fun h => by
    have := (Finset.mem_filter.mp h).2; omega
  have hxv : case2Embed16At x w (Sum.inr x) = w 15 := by
    simp [case2Embed16At, show ¬ x.val < 12 by omega]
  have hzero_out : ∀ i : Fin 32, i ∉ insert x uAll → case2Embed16At x w (Sum.inr i) = 0 := by
    intro i hi
    simp only [Finset.mem_insert, uAll, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
    simp [case2Embed16At, hi.1, hi.2]
  rw [Case2Frame.v0AdjQuad, Fintype.sum_sum_type]
  -- 1. Fix rows (`r : Fin 3`)
  have hFixRows : ∑ r : Fin 3, case2Embed16At x w (Sum.inl r) *
      F.v0AdjMul (case2Embed16At x w) (Sum.inl r) =
      2 * (w 0 * w 1 + w 0 * w 2 + w 1 * w 2) +
      3 * (w 0 * (w 3 + w 4 + w 5 + w 6) +
           w 1 * (w 7 + w 8 + w 9 + w 10) +
           w 2 * (w 11 + w 12 + w 13 + w 14)) := by
    have hrow : ∀ r : Fin 3, F.v0AdjMul (case2Embed16At x w) (Sum.inl r) =
        (∑ s : Fin 3, F.v0Adj (Sum.inl r) (Sum.inl s) * case2Embed16At x w (Sum.inl s)) +
        (∑ i ∈ uAll, F.v0Adj (Sum.inl r) (Sum.inr i) * case2Embed16At x w (Sum.inr i)) := by
      intro r
      rw [Case2Frame.v0AdjMul, Fintype.sum_sum_type]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ uAll)]
      intro i _ hi
      have hge : 12 ≤ i.val := by
        have : ¬ i.val < 12 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      have hndiv : i.val / 4 ≠ r.val := by omega
      simp [Case2Frame.v0Adj, hndiv]
    simp_rw [hrow, sum_uAll_12', Fin.sum_univ_three]
    dsimp only [Case2Frame.v0Adj, case2Embed16At]
    norm_num; ring
  -- 2. Orb rows (`i : Fin 32`): U-Fix + U-U + 2*(x-U) + (x-x)
  have hOrbSplit : ∑ i : Fin 32, case2Embed16At x w (Sum.inr i) *
        F.v0AdjMul (case2Embed16At x w) (Sum.inr i) =
      (∑ i ∈ uAll, case2Embed16At x w (Sum.inr i) *
        (∑ r : Fin 3, F.v0Adj (Sum.inr i) (Sum.inl r) * case2Embed16At x w (Sum.inl r))) +
      (∑ i ∈ uAll, ∑ j ∈ uAll,
        3 * (F.Q i j : ℤ) * (case2Embed16At x w (Sum.inr i) * case2Embed16At x w (Sum.inr j))) +
      2 * (w 15 * ∑ j ∈ uAll, 3 * (F.Q x j : ℤ) * case2Embed16At x w (Sum.inr j)) +
      3 * (F.Q x x : ℤ) * (w 15 * w 15) := by
    have houter : ∑ i : Fin 32, case2Embed16At x w (Sum.inr i) *
          F.v0AdjMul (case2Embed16At x w) (Sum.inr i) =
        (∑ i ∈ uAll, case2Embed16At x w (Sum.inr i) * F.v0AdjMul (case2Embed16At x w) (Sum.inr i)) +
        w 15 * F.v0AdjMul (case2Embed16At x w) (Sum.inr x) := by
      rw [← Finset.sum_subset (Finset.subset_univ (insert x uAll))
        (fun i _ hi => by rw [hzero_out i hi, zero_mul]),
        Finset.sum_insert hx_notU, hxv, add_comm]
    rw [houter]
    have hrow_i : ∀ i : Fin 32, F.v0AdjMul (case2Embed16At x w) (Sum.inr i) =
        (∑ r : Fin 3, F.v0Adj (Sum.inr i) (Sum.inl r) * case2Embed16At x w (Sum.inl r)) +
        (∑ j ∈ uAll, 3 * (F.Q i j : ℤ) * case2Embed16At x w (Sum.inr j)) +
        3 * (F.Q i x : ℤ) * w 15 := by
      intro i
      rw [Case2Frame.v0AdjMul, Fintype.sum_sum_type]
      rw [← Finset.sum_subset (Finset.subset_univ (insert x uAll))
        (fun j _ hj => by rw [hzero_out j hj, mul_zero]),
        Finset.sum_insert hx_notU, hxv]
      dsimp only [Case2Frame.v0Adj]
      ring
    have hrow_x : F.v0AdjMul (case2Embed16At x w) (Sum.inr x) =
        (∑ j ∈ uAll, 3 * (F.Q x j : ℤ) * case2Embed16At x w (Sum.inr j)) +
        3 * (F.Q x x : ℤ) * w 15 := by
      rw [hrow_i x]
      have hfix_x : ∑ r : Fin 3, F.v0Adj (Sum.inr x) (Sum.inl r) *
          case2Embed16At x w (Sum.inl r) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        have hndiv : x.val / 4 ≠ r.val := by omega
        simp [Case2Frame.v0Adj, hndiv]
      rw [hfix_x, zero_add]
    rw [hrow_x]
    have hU_exp : ∑ i ∈ uAll, case2Embed16At x w (Sum.inr i) *
          F.v0AdjMul (case2Embed16At x w) (Sum.inr i) =
        (∑ i ∈ uAll, case2Embed16At x w (Sum.inr i) *
          (∑ r : Fin 3, F.v0Adj (Sum.inr i) (Sum.inl r) * case2Embed16At x w (Sum.inl r))) +
        (∑ i ∈ uAll, ∑ j ∈ uAll,
          3 * (F.Q i j : ℤ) * (case2Embed16At x w (Sum.inr i) * case2Embed16At x w (Sum.inr j))) +
        w 15 * ∑ j ∈ uAll, 3 * (F.Q x j : ℤ) * case2Embed16At x w (Sum.inr j) := by
      have hpt : ∀ i ∈ uAll,
          case2Embed16At x w (Sum.inr i) * F.v0AdjMul (case2Embed16At x w) (Sum.inr i) =
          case2Embed16At x w (Sum.inr i) *
            (∑ r : Fin 3, F.v0Adj (Sum.inr i) (Sum.inl r) * case2Embed16At x w (Sum.inl r)) +
          (∑ j ∈ uAll,
            3 * (F.Q i j : ℤ) * (case2Embed16At x w (Sum.inr i) * case2Embed16At x w (Sum.inr j))) +
          w 15 * (3 * (F.Q x i : ℤ) * case2Embed16At x w (Sum.inr i)) := by
        intro i _
        rw [hrow_i i, F.Q_symm i x]
        have hmul : case2Embed16At x w (Sum.inr i) *
            (∑ j ∈ uAll, 3 * (F.Q i j : ℤ) * case2Embed16At x w (Sum.inr j)) =
            ∑ j ∈ uAll, 3 * (F.Q i j : ℤ) *
              (case2Embed16At x w (Sum.inr i) * case2Embed16At x w (Sum.inr j)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hU_exp]; ring
  -- 3. Evaluate the 3 sub-sums of `hOrbSplit`
  have hUFix : ∑ i ∈ uAll, case2Embed16At x w (Sum.inr i) *
        (∑ r : Fin 3, F.v0Adj (Sum.inr i) (Sum.inl r) * case2Embed16At x w (Sum.inl r)) =
      3 * (w 0 * (w 3 + w 4 + w 5 + w 6) +
           w 1 * (w 7 + w 8 + w 9 + w 10) +
           w 2 * (w 11 + w 12 + w 13 + w 14)) := by
    rw [sum_uAll_12']
    simp_rw [Fin.sum_univ_three]
    dsimp only [Case2Frame.v0Adj, case2Embed16At]
    norm_num; ring
  have hColXSum : ∑ j ∈ uAll, 3 * (F.Q x j : ℤ) * case2Embed16At x w (Sum.inr j) =
      3 * ∑ u : Fin 12, (F.Q x ⟨u.val, by omega⟩ : ℤ) * w ⟨3 + u.val, by omega⟩ := by
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun (u : Fin 12) _ => (⟨u.val, by omega⟩ : Fin 32))
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin 32 → ℕ) h))
      (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun u _ => ?_).symm
    dsimp only [case2Embed16At]
    rw [dite_eq_left u.isLt]; ring
  have hUU : ∑ i ∈ uAll, ∑ j ∈ uAll,
        3 * (F.Q i j : ℤ) * (case2Embed16At x w (Sum.inr i) * case2Embed16At x w (Sum.inr j)) =
      6 * (w 3 * w 4 + w 5 * w 6 + w 7 * w 8 + w 9 * w 10 + w 11 * w 12 + w 13 * w 14) +
      6 * ∑ a : Fin 4,
        (w ⟨3 + a.val, by omega⟩ * w ⟨7 + (p01 a).val, by omega⟩ +
         w ⟨3 + a.val, by omega⟩ * w ⟨11 + (p02 a).val, by omega⟩ +
         w ⟨7 + a.val, by omega⟩ * w ⟨11 + (p12 a).val, by omega⟩) := by
    let term : Fin 32 → Fin 32 → ℤ := fun i j =>
      3 * (F.Q i j : ℤ) * (case2Embed16At x w (Sum.inr i) * case2Embed16At x w (Sum.inr j))
    have hterm_symm : ∀ i j, term j i = term i j := fun i j => by
      dsimp only [term]; rw [F.Q_symm j i]; ring
    have hblock_symm : ∀ A B : Finset (Fin 32),
        (∑ i ∈ B, ∑ j ∈ A, term i j) = ∑ i ∈ A, ∑ j ∈ B, term i j := fun A B => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => hterm_symm i j
    change ∑ i ∈ uAll, ∑ j ∈ uAll, term i j = _
    simp_rw [sum_uAll_split' (f := fun j => term _ j)]
    rw [sum_uAll_split']
    simp_rw [Finset.sum_add_distrib]
    rw [hblock_symm (uBlock 0) (uBlock 1), hblock_symm (uBlock 0) (uBlock 2),
        hblock_symm (uBlock 1) (uBlock 2)]
    have hd0 : ∑ i ∈ uBlock 0, ∑ j ∈ uBlock 0, term i j = 6 * (w 3 * w 4 + w 5 * w 6) := by
      simp_rw [sum_uBlock0']
      dsimp only [term, case2Embed16At]
      have hq00 : F.Q 0 0 = 0 := by rw [F.Q_diag]; decide
      have hq11 : F.Q 1 1 = 0 := by rw [F.Q_diag]; decide
      have hq22 : F.Q 2 2 = 0 := by rw [F.Q_diag]; decide
      have hq33 : F.Q 3 3 = 0 := by rw [F.Q_diag]; decide
      have h10 : F.Q 1 0 = 1 := by rw [F.Q_symm]; exact hU0.1
      have h32 : F.Q 3 2 = 1 := by rw [F.Q_symm]; exact hU0.2.1
      have h20 : F.Q 2 0 = 0 := by rw [F.Q_symm]; exact hU0.2.2.1
      have h30 : F.Q 3 0 = 0 := by rw [F.Q_symm]; exact hU0.2.2.2.1
      have h21 : F.Q 2 1 = 0 := by rw [F.Q_symm]; exact hU0.2.2.2.2.1
      have h31 : F.Q 3 1 = 0 := by rw [F.Q_symm]; exact hU0.2.2.2.2.2
      rw [hq00, hq11, hq22, hq33, hU0.1, hU0.2.1, hU0.2.2.1, hU0.2.2.2.1, hU0.2.2.2.2.1,
        hU0.2.2.2.2.2, h10, h32, h20, h30, h21, h31]
      norm_num; ring
    have hd1 : ∑ i ∈ uBlock 1, ∑ j ∈ uBlock 1, term i j = 6 * (w 7 * w 8 + w 9 * w 10) := by
      simp_rw [sum_uBlock1']
      dsimp only [term, case2Embed16At]
      have hq44 : F.Q 4 4 = 0 := by rw [F.Q_diag]; decide
      have hq55 : F.Q 5 5 = 0 := by rw [F.Q_diag]; decide
      have hq66 : F.Q 6 6 = 0 := by rw [F.Q_diag]; decide
      have hq77 : F.Q 7 7 = 0 := by rw [F.Q_diag]; decide
      have h54 : F.Q 5 4 = 1 := by rw [F.Q_symm]; exact hU1.1
      have h76 : F.Q 7 6 = 1 := by rw [F.Q_symm]; exact hU1.2.1
      have h64 : F.Q 6 4 = 0 := by rw [F.Q_symm]; exact hU1.2.2.1
      have h74 : F.Q 7 4 = 0 := by rw [F.Q_symm]; exact hU1.2.2.2.1
      have h65 : F.Q 6 5 = 0 := by rw [F.Q_symm]; exact hU1.2.2.2.2.1
      have h75 : F.Q 7 5 = 0 := by rw [F.Q_symm]; exact hU1.2.2.2.2.2
      rw [hq44, hq55, hq66, hq77, hU1.1, hU1.2.1, hU1.2.2.1, hU1.2.2.2.1, hU1.2.2.2.2.1,
        hU1.2.2.2.2.2, h54, h76, h64, h74, h65, h75]
      norm_num; ring
    have hd2 : ∑ i ∈ uBlock 2, ∑ j ∈ uBlock 2, term i j = 6 * (w 11 * w 12 + w 13 * w 14) := by
      simp_rw [sum_uBlock2']
      dsimp only [term, case2Embed16At]
      have hU2' : F.Q 8 9 = 1 ∧ F.Q 10 11 = 1 ∧
          F.Q 8 10 = 0 ∧ F.Q 8 11 = 0 ∧ F.Q 9 10 = 0 ∧ F.Q 9 11 = 0 := hU2
      have hq88 : F.Q 8 8 = 0 := by rw [F.Q_diag]; decide
      have hq99 : F.Q 9 9 = 0 := by rw [F.Q_diag]; decide
      have hqaa : F.Q 10 10 = 0 := by rw [F.Q_diag]; decide
      have hqbb : F.Q 11 11 = 0 := by rw [F.Q_diag]; decide
      have h98 : F.Q 9 8 = 1 := by rw [F.Q_symm]; exact hU2'.1
      have hba : F.Q 11 10 = 1 := by rw [F.Q_symm]; exact hU2'.2.1
      have ha8 : F.Q 10 8 = 0 := by rw [F.Q_symm]; exact hU2'.2.2.1
      have hb8 : F.Q 11 8 = 0 := by rw [F.Q_symm]; exact hU2'.2.2.2.1
      have ha9 : F.Q 10 9 = 0 := by rw [F.Q_symm]; exact hU2'.2.2.2.2.1
      have hb9 : F.Q 11 9 = 0 := by rw [F.Q_symm]; exact hU2'.2.2.2.2.2
      rw [hq88, hq99, hqaa, hqbb, hU2'.1, hU2'.2.1, hU2'.2.2.1, hU2'.2.2.2.1, hU2'.2.2.2.2.1,
        hU2'.2.2.2.2.2, h98, hba, ha8, hb8, ha9, hb9]
      norm_num; ring
    have sum_u0_f4 : ∀ f : Fin 32 → ℤ, ∑ i ∈ uBlock 0, f i = ∑ a : Fin 4, f ⟨a.val, by omega⟩ :=
      fun f => by rw [sum_uBlock0', Fin.sum_univ_four]; change f 0 + (f 1 + (f 2 + f 3)) = f 0 + f 1 + f 2 + f 3; ac_rfl
    have sum_u1_f4 : ∀ f : Fin 32 → ℤ, ∑ i ∈ uBlock 1, f i = ∑ a : Fin 4, f ⟨4 + a.val, by omega⟩ :=
      fun f => by rw [sum_uBlock1', Fin.sum_univ_four]; change f 4 + (f 5 + (f 6 + f 7)) = f 4 + f 5 + f 6 + f 7; ac_rfl
    have sum_u2_f4 : ∀ f : Fin 32 → ℤ, ∑ i ∈ uBlock 2, f i = ∑ a : Fin 4, f ⟨8 + a.val, by omega⟩ :=
      fun f => by rw [sum_uBlock2', Fin.sum_univ_four]; change f 8 + (f 9 + (f 10 + f 11)) = f 8 + f 9 + f 10 + f 11; ac_rfl
    have hc01 : ∑ i ∈ uBlock 0, ∑ j ∈ uBlock 1, term i j =
        3 * ∑ a : Fin 4, w ⟨3 + a.val, by omega⟩ * w ⟨7 + (p01 a).val, by omega⟩ := by
      have hre : ∑ i ∈ uBlock 0, ∑ j ∈ uBlock 1, term i j =
          ∑ a : Fin 4, ∑ b : Fin 4, term ⟨a.val, by omega⟩ ⟨4 + b.val, by omega⟩ := by
        rw [sum_u0_f4]; simp_rw [sum_u1_f4]
      rw [hre, ← cross_block_sum_eq' p01 (fun a => w ⟨3 + a.val, by omega⟩)
          (fun b => w ⟨7 + b.val, by omega⟩), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [term, case2Embed16At]
      rw [dite_eq_left (by omega), dite_eq_left (by omega), h01 a b]
      have h7 : (⟨3 + (4 + b.val), by omega⟩ : Fin 16) = ⟨7 + b.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h7]; split_ifs <;> norm_num
    have hc02 : ∑ i ∈ uBlock 0, ∑ j ∈ uBlock 2, term i j =
        3 * ∑ a : Fin 4, w ⟨3 + a.val, by omega⟩ * w ⟨11 + (p02 a).val, by omega⟩ := by
      have hre : ∑ i ∈ uBlock 0, ∑ j ∈ uBlock 2, term i j =
          ∑ a : Fin 4, ∑ b : Fin 4, term ⟨a.val, by omega⟩ ⟨8 + b.val, by omega⟩ := by
        rw [sum_u0_f4]; simp_rw [sum_u2_f4]
      rw [hre, ← cross_block_sum_eq' p02 (fun a => w ⟨3 + a.val, by omega⟩)
          (fun b => w ⟨11 + b.val, by omega⟩), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [term, case2Embed16At]
      rw [dite_eq_left (by omega), dite_eq_left (by omega), h02 a b]
      have h11 : (⟨3 + (8 + b.val), by omega⟩ : Fin 16) = ⟨11 + b.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h11]; split_ifs <;> norm_num
    have hc12 : ∑ i ∈ uBlock 1, ∑ j ∈ uBlock 2, term i j =
        3 * ∑ a : Fin 4, w ⟨7 + a.val, by omega⟩ * w ⟨11 + (p12 a).val, by omega⟩ := by
      have hre : ∑ i ∈ uBlock 1, ∑ j ∈ uBlock 2, term i j =
          ∑ a : Fin 4, ∑ b : Fin 4, term ⟨4 + a.val, by omega⟩ ⟨8 + b.val, by omega⟩ := by
        rw [sum_u1_f4]; simp_rw [sum_u2_f4]
      rw [hre, ← cross_block_sum_eq' p12 (fun a => w ⟨7 + a.val, by omega⟩)
          (fun b => w ⟨11 + b.val, by omega⟩), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [term, case2Embed16At]
      rw [dite_eq_left (by omega), dite_eq_left (by omega), h12 a b]
      have h7 : (⟨3 + (4 + a.val), by omega⟩ : Fin 16) = ⟨7 + a.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h11 : (⟨3 + (8 + b.val), by omega⟩ : Fin 16) = ⟨11 + b.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h7, h11]; split_ifs <;> norm_num
    rw [hd0, hd1, hd2, hc01, hc02, hc12]; ring
  rw [hFixRows, hOrbSplit, hUFix, hColXSum, hUU]
  dsimp only [case2Adj16Gen]; ring

/-- **Theorem 2 (`case2_gen16_mminus_mplus_psd_and_kernel_lift` — Generalized `16 × 16` `M_±` PSD &
Global Kernel-Lift for ANY `x ∈ T ∪ I`):**
Extends `case2_g5q0_mminus16_mplus16_psd` from orbit `14` to **ANY** outer orbit `x ∈ T ∪ I`
(`12 ≤ x.val`, covering BOTH `T = {12, 13}` with `qDiag = 2` and ALL `I = {14..31}` with
`qDiag = 0`, across `g5_q0`, `g6_q0`, and injective `t₂`):
- `F.Q x x = qDiag` and each block `U_r` satisfies `∑_{a : Fin 4} qU(4r + a) = 2` (with `qU u ≤ 1`
  for `x ∈ T`);
- Exact adjacency evaluation, pure-`ℤ` SoS PSD (`0 ≤ evalMMinus16Gen`, `0 ≤ 11 * evalMMinus16Gen`,
  `0 ≤ evalMPlus16Gen`), and exact global `35`-coordinate kernel-lifts for both `M₋` and `M₊`. -/
theorem case2_gen16_mminus_mplus_psd_and_kernel_lift {p01 p02 p12 : Fin 4 → Fin 4}
    (hU : F.HasCase2UConfig p01 p02 p12) {x : Fin 32} (hx : 12 ≤ x.val) (w : Fin 16 → ℤ) :
    let qU : Fin 12 → ℕ := fun u => F.Q x ⟨u.val, by omega⟩
    let qDiag : ℕ := if x.val = 12 ∨ x.val = 13 then 2 else 0
    F.Q x x = qDiag ∧
    (∀ r : Fin 3, ∑ a : Fin 4, qU ⟨4 * r.val + a.val, by omega⟩ = 2) ∧
    ((x.val = 12 ∨ x.val = 13) → ∀ u : Fin 12, qU u ≤ 1) ∧
    F.v0AdjQuad (case2Embed16At x w) = case2Adj16Gen p01 p02 p12 qU qDiag w ∧
    0 ≤ evalMMinus16Gen p01 p02 p12 qU qDiag w ∧
    0 ≤ 11 * evalMMinus16Gen p01 p02 p12 qU qDiag w ∧
    0 ≤ evalMPlus16Gen p01 p02 p12 qU qDiag w ∧
    (evalMMinus16Gen p01 p02 p12 qU qDiag w = 0 ↔
      ∀ z : Fin 3 ⊕ Fin 32, F.v0MMinusRow (case2Embed16At x w) z = 0) ∧
    (evalMPlus16Gen p01 p02 p12 qU qDiag w = 0 ↔
      ∀ z : Fin 3 ⊕ Fin 32, F.v0MPlusRow (case2Embed16At x w) z = 0) := by
  intro qU qDiag
  have hdiag : F.Q x x = qDiag := F.Q_diag x
  have hblk : ∀ r : Fin 3, ∑ a : Fin 4, qU ⟨4 * r.val + a.val, by omega⟩ = 2 := by
    intro r
    have hc := F.cardFix r x
    rw [ite_eq_right (by omega)] at hc
    rw [← hc]
    refine Finset.sum_bij (fun (a : Fin 4) _ => (⟨4 * r.val + a.val, by omega⟩ : Fin 32))
      (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj => ?_) (fun _ _ => rfl)
    have hdiv : j.val / 4 = r.val := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.val % 4, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  have hTle1 : (x.val = 12 ∨ x.val = 13) → ∀ u : Fin 12, qU u ≤ 1 := by
    intro hxT u
    exact F.Q_le_one_of_tBlock hxT (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have hadj : F.v0AdjQuad (case2Embed16At x w) = case2Adj16Gen p01 p02 p12 qU qDiag w := by
    rw [F.embed16At_adj_quad hU hx w, hdiag]
  have hm_eq : evalMMinus16Gen p01 p02 p12 qU qDiag w = F.v0MMinusQuad (case2Embed16At x w) := by
    dsimp only [evalMMinus16Gen, Case2Frame.v0MMinusQuad]
    rw [case2Embed16At_lin hx, case2Embed16At_gram hx, hadj]
  have hp_eq : evalMPlus16Gen p01 p02 p12 qU qDiag w = F.v0MPlusQuad (case2Embed16At x w) := by
    dsimp only [evalMPlus16Gen, Case2Frame.v0MPlusQuad]
    rw [case2Embed16At_lin hx, case2Embed16At_gram hx, hadj]
  obtain ⟨hnnM, _, hkerM, _⟩ := case2_v0_mminus_psd_and_kernel_lift F (case2Embed16At x w)
  obtain ⟨hnnP, hkerP⟩ := case2_v0_mplus_psd_and_kernel_lift F (case2Embed16At x w)
  rw [← hm_eq] at hnnM hkerM
  rw [← hp_eq] at hnnP hkerP
  exact ⟨hdiag, hblk, hTle1, hadj, hnnM, by linarith, hnnP, hkerM, hkerP⟩

/-! ### Section 4: Same-Block & Cross-Block `t₂` Collision Bridge -/

private lemma Case2Frame.t2_spec (u : Fin 12) :
    14 ≤ (F.t2 u).val ∧ F.Q ⟨u.val, by omega⟩ (F.t2 u) = 2 :=
  (Classical.choose_spec (F.existsUnique_t2 (u := ⟨u.val, by omega⟩) u.isLt)).1

private lemma Case2Frame.t2_mem_iBlock (u : Fin 12) : F.t2 u ∈ iBlock :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F.t2_spec u).1⟩

private lemma Case2Frame.t2_eq_iff (u : Fin 12) (j : Fin 32) :
    F.t2 u = j ↔ F.Q ⟨u.val, by omega⟩ j = 2 := by
  constructor
  · rintro rfl; exact (F.t2_spec u).2
  · intro hq2
    have hj14 : 14 ≤ j.val := by
      by_contra hlt; push Not at hlt
      by_cases hj12 : j.val < 12
      · let r : Fin 3 := ⟨j.val / 4, by omega⟩
        have hfix := F.cardFix r ⟨u.val, by omega⟩
        rw [ite_eq_left u.isLt] at hfix
        have hle : F.Q ⟨u.val, by omega⟩ j ≤ ∑ k ∈ uBlock r, F.Q ⟨u.val, by omega⟩ k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        omega
      · have hT : j.val = 12 ∨ j.val = 13 := by omega
        have hu12 : u.val < 12 := u.isLt
        have hle1 := F.Q_le_one_of_tBlock (j := ⟨u.val, by omega⟩) hT
          (by intro h; have hv : u.val = j.val := congrArg (Fin.val : Fin 32 → ℕ) h; omega)
        rw [F.Q_symm] at hle1; omega
    exact ((Classical.choose_spec (F.existsUnique_t2 (u := ⟨u.val, by omega⟩) u.isLt)).2 j
      ⟨hj14, hq2⟩).symm

private lemma Case2Frame.iBlock_q2_budget {x : Fin 32} (hx : x ∈ iBlock) :
    (Finset.univ.filter fun u : Fin 12 => F.t2 u = x).card +
      (iBlock.filter fun j => F.Q x j = 2).card = 2 := by
  have hx14 : 14 ≤ x.val := (Finset.mem_filter.mp hx).2
  have hself := F.cnSelf x
  rw [ite_eq_right (by omega), F.Q_diag x, ite_eq_right (by omega),
    fixDeg, ite_eq_right (by omega)] at hself
  have hsum4 : ∑ k ∈ Finset.univ.erase x, F.Q x k * (F.Q x k - 1) = 4 := by omega
  have hterm : ∀ k : Fin 32, F.Q x k * (F.Q x k - 1) = if F.Q x k = 2 then 2 else 0 := fun k => by
    have hle := F.Q_le_two x k; interval_cases F.Q x k <;> decide
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul] at hsum4
  have htot2 : ((Finset.univ : Finset (Fin 32)).filter fun k => F.Q x k = 2).card = 2 := by
    have heq : (Finset.univ.erase x).filter (fun k => F.Q x k = 2) =
        Finset.univ.filter (fun k => F.Q x k = 2) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
        and_true, and_iff_right_iff_imp]
      intro hq2 hkx
      rw [hkx, F.Q_diag x, ite_eq_right (by omega)] at hq2; omega
    rw [heq] at hsum4; omega
  have hpart : (Finset.univ : Finset (Fin 32)).filter (fun k => F.Q x k = 2) =
      (uAll.filter fun k => F.Q x k = 2) ∪ (iBlock.filter fun k => F.Q x k = 2) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, uAll, iBlock]
    constructor
    · intro hq2
      by_cases hk12 : k.val < 12
      · exact Or.inl ⟨hk12, hq2⟩
      · by_cases hk14 : 14 ≤ k.val
        · exact Or.inr ⟨hk14, hq2⟩
        · exfalso
          have hT : k.val = 12 ∨ k.val = 13 := by omega
          have hle1 := F.Q_le_one_of_tBlock (j := x) hT (by intro h; rw [h] at hx14; omega)
          rw [F.Q_symm] at hle1; omega
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hdisj : Disjoint (uAll.filter fun k => F.Q x k = 2) (iBlock.filter fun k => F.Q x k = 2) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have hge := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
    omega
  have hu_bij : (Finset.univ.filter fun u : Fin 12 => F.t2 u = x).card =
      (uAll.filter fun k => F.Q x k = 2).card := by
    refine Finset.card_bij (fun u _ => (⟨u.val, by omega⟩ : Fin 32))
      (fun u hu => ?_)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin 32 → ℕ) h))
      (fun k hk => ?_)
    · have ht2 : F.t2 u = x := (Finset.mem_filter.mp hu).2
      have hq2 := (F.t2_eq_iff u x).mp ht2
      rw [F.Q_symm] at hq2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, hq2⟩
    · rcases Finset.mem_filter.mp hk with ⟨hkU, hq2⟩
      have hk12 : k.val < 12 := (Finset.mem_filter.mp hkU).2
      refine ⟨⟨k.val, hk12⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
      exact (F.t2_eq_iff ⟨k.val, hk12⟩ x).mpr (by rw [F.Q_symm]; exact hq2)
  rw [hpart, Finset.card_union_of_disjoint hdisj] at htot2
  rw [hu_bij]; exact htot2

private lemma Case2Frame.t2_ne_of_same_block {u v : Fin 12} (huv : u ≠ v)
    (hsame : u.val / 4 = v.val / 4) : F.t2 u ≠ F.t2 v := by
  intro heq
  set x := F.t2 u
  have hx14 : 14 ≤ x.val := (F.t2_spec u).1
  have hqu : F.Q x ⟨u.val, by omega⟩ = 2 := by rw [F.Q_symm]; exact (F.t2_spec u).2
  have hqv : F.Q x ⟨v.val, by omega⟩ = 2 := by rw [F.Q_symm]; exact heq ▸ (F.t2_spec v).2
  let r : Fin 3 := ⟨u.val / 4, by omega⟩
  have hfix := F.cardFix r x
  rw [ite_eq_right (by omega)] at hfix
  let u32 : Fin 32 := ⟨u.val, by omega⟩
  let v32 : Fin 32 := ⟨v.val, by omega⟩
  have hne32 : u32 ≠ v32 := fun h => huv (Fin.ext (congrArg (Fin.val : Fin 32 → ℕ) h))
  have hsub : ({u32, v32} : Finset (Fin 32)) ⊆ uBlock r := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame.symm⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun w => F.Q x w)
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hne32, hfix, hqu, hqv] at hle
  omega

private lemma Case2Frame.uBlock_two_ones_of_le_one {x : Fin 32} (hx : 12 ≤ x.val) (r : Fin 3)
    (hle1 : ∀ w ∈ uBlock r, F.Q x w ≤ 1) :
    ((uBlock r).filter fun w => F.Q x w = 1).card = 2 ∧
    ∃ w₁ ∈ uBlock r, ∃ w₂ ∈ uBlock r, w₁ ≠ w₂ ∧ F.Q x w₁ = 1 ∧ F.Q x w₂ = 1 ∧
      ∀ w ∈ uBlock r, w ≠ w₁ → w ≠ w₂ → F.Q x w = 0 := by
  have hsum := F.cardFix r x
  rw [ite_eq_right (by omega)] at hsum
  have hpt : ∀ w ∈ uBlock r, F.Q x w = if F.Q x w = 1 then 1 else 0 := fun w hw => by
    have h1 := hle1 w hw; interval_cases F.Q x w <;> decide
  rw [Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, mul_one] at hsum
  refine ⟨hsum, ?_⟩
  obtain ⟨w₁, w₂, hne, heq⟩ := Finset.card_eq_two.mp hsum
  have hw1 : w₁ ∈ (uBlock r).filter fun w => F.Q x w = 1 := by rw [heq]; simp
  have hw2 : w₂ ∈ (uBlock r).filter fun w => F.Q x w = 1 := by rw [heq]; simp
  refine ⟨w₁, (Finset.mem_filter.mp hw1).1, w₂, (Finset.mem_filter.mp hw2).1, hne,
    (Finset.mem_filter.mp hw1).2, (Finset.mem_filter.mp hw2).2, fun w hw h1 h2 => ?_⟩
  have hle := hle1 w hw
  have hne1 : F.Q x w ≠ 1 := by
    intro hq1
    have hm : w ∈ (uBlock r).filter fun z => F.Q x z = 1 := Finset.mem_filter.mpr ⟨hw, hq1⟩
    rw [heq, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> contradiction
  omega

/-- **Theorem 3 (`case2_t2_collision_bridge` — Same-Block Non-Collision & Cross-Block Collision
Bridge):**
For **ANY** `Case2Frame G g`:
1. `F.t2 u ∈ iBlock` and `F.t2 u = j ↔ F.Q u j = 2` for all `u : Fin 12, j : Fin 32`;
2. **Unconditional `Q = 2` budget on `I`:** for every `x ∈ iBlock`,
   `|t₂⁻¹(x)| + deg_{Q₂(I)}(x) = 2` (so `|t₂⁻¹(x)| ≤ 2`: zero `3`-way collisions);
3. **Same-block non-collision:** no two distinct orbits in the same block `U_r` collide
   (`u ≠ v → u/4 = v/4 → F.t2 u ≠ F.t2 v`), and in particular every adjacent same-block pair
   `{2k, 2k+1}` has `Q[2k, 2k+1] = 1` and `F.t2 (2k) ≠ F.t2 (2k+1)`;
4. **Cross-block collision bridge:** `Function.Injective F.t2` holds **iff** no pair `{u, v}`
   collides **iff** no cross-block pair (`u/4 ≠ v/4`) collides;
5. **Exact `U`-profile of any collision:** whenever `u ≠ v` and `F.t2 u = F.t2 v` (`x := F.t2 u`),
   `u/4 ≠ v/4`, `x` has `0` `Q = 2` neighbors in `I` (`Q[x, j] ≤ 1` ∀ `j ∈ I`), `Q[x, w] = 0` on
   `U_{u/4} \ {u}` and `U_{v/4} \ {v}`, and on the remaining block `U_{r₃}` (`r₃ ≠ u/4, v/4`)
   there exist exact two distinct orbits `w₁, w₂ ∈ U_{r₃}` with `Q[x, w₁] = Q[x, w₂] = 1` and
   `Q[x, w] = 0` elsewhere in `U_{r₃}`. -/
theorem case2_t2_collision_bridge :
    (∀ u : Fin 12, F.t2 u ∈ iBlock ∧ ∀ j : Fin 32, F.t2 u = j ↔ F.Q ⟨u.val, by omega⟩ j = 2) ∧
    (∀ x ∈ iBlock,
      (Finset.univ.filter fun u : Fin 12 => F.t2 u = x).card +
        (iBlock.filter fun j => F.Q x j = 2).card = 2 ∧
      (Finset.univ.filter fun u : Fin 12 => F.t2 u = x).card ≤ 2) ∧
    (∀ u v : Fin 12, u ≠ v → u.val / 4 = v.val / 4 → F.t2 u ≠ F.t2 v) ∧
    (∀ k : Fin 6,
      F.Q ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩ = 1 ∧
      F.t2 ⟨2 * k.val, by omega⟩ ≠ F.t2 ⟨2 * k.val + 1, by omega⟩) ∧
    (Function.Injective F.t2 ↔ ∀ u v : Fin 12, u ≠ v → F.t2 u ≠ F.t2 v) ∧
    (Function.Injective F.t2 ↔ ∀ u v : Fin 12, u.val / 4 ≠ v.val / 4 → F.t2 u ≠ F.t2 v) ∧
    (∀ u v : Fin 12, u ≠ v → F.t2 u = F.t2 v →
      let x := F.t2 u
      u.val / 4 ≠ v.val / 4 ∧
      (iBlock.filter fun j => F.Q x j = 2).card = 0 ∧
      (∀ j ∈ iBlock, F.Q x j ≤ 1) ∧
      (∀ w ∈ uBlock ⟨u.val / 4, by omega⟩, w ≠ ⟨u.val, by omega⟩ → F.Q x w = 0) ∧
      (∀ w ∈ uBlock ⟨v.val / 4, by omega⟩, w ≠ ⟨v.val, by omega⟩ → F.Q x w = 0) ∧
      (∀ r₃ : Fin 3, r₃.val ≠ u.val / 4 → r₃.val ≠ v.val / 4 →
        ∃ w₁ ∈ uBlock r₃, ∃ w₂ ∈ uBlock r₃, w₁ ≠ w₂ ∧ F.Q x w₁ = 1 ∧ F.Q x w₂ = 1 ∧
          ∀ w ∈ uBlock r₃, w ≠ w₁ → w ≠ w₂ → F.Q x w = 0)) := by
  have hspec : ∀ u : Fin 12,
      F.t2 u ∈ iBlock ∧ ∀ j : Fin 32, F.t2 u = j ↔ F.Q ⟨u.val, by omega⟩ j = 2 :=
    fun u => ⟨F.t2_mem_iBlock u, F.t2_eq_iff u⟩
  have hbud : ∀ x ∈ iBlock,
      (Finset.univ.filter fun u : Fin 12 => F.t2 u = x).card +
        (iBlock.filter fun j => F.Q x j = 2).card = 2 ∧
      (Finset.univ.filter fun u : Fin 12 => F.t2 u = x).card ≤ 2 := fun x hx => by
    have hb := F.iBlock_q2_budget hx; exact ⟨hb, by omega⟩
  have hadj_pair : ∀ k : Fin 6,
      F.Q ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩ = 1 ∧
      F.t2 ⟨2 * k.val, by omega⟩ ≠ F.t2 ⟨2 * k.val + 1, by omega⟩ := by
    intro k
    refine ⟨?_, F.t2_ne_of_same_block (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by dsimp; omega)⟩
    fin_cases k
    · exact F.Q_u0_internal.1
    · exact F.Q_u0_internal.2.1
    · exact F.Q_u1_internal.1
    · exact F.Q_u1_internal.2.1
    · exact (F.Q_u_internal 2).1
    · exact (F.Q_u_internal 2).2.1
  have hinj1 : Function.Injective F.t2 ↔ ∀ u v : Fin 12, u ≠ v → F.t2 u ≠ F.t2 v :=
    ⟨fun hi _ _ hne heq => hne (hi heq), fun h _ _ heq => by_contra fun hne => h _ _ hne heq⟩
  have hinj2 : Function.Injective F.t2 ↔ ∀ u v : Fin 12, u.val / 4 ≠ v.val / 4 → F.t2 u ≠ F.t2 v := by
    rw [hinj1]
    refine ⟨fun h u v hdiff => h u v (fun heq => hdiff (by rw [heq])), fun h u v hne => ?_⟩
    by_cases hsame : u.val / 4 = v.val / 4
    · exact F.t2_ne_of_same_block hne hsame
    · exact h u v hsame
  refine ⟨hspec, hbud, fun _ _ hne hs => F.t2_ne_of_same_block hne hs, hadj_pair, hinj1, hinj2, ?_⟩
  intro u v huv heq x
  have hdiff : u.val / 4 ≠ v.val / 4 := fun hs => F.t2_ne_of_same_block huv hs heq
  have hxI : x ∈ iBlock := F.t2_mem_iBlock u
  have hx14 : 14 ≤ x.val := (Finset.mem_filter.mp hxI).2
  have hpair_sub : ({u, v} : Finset (Fin 12)) ⊆ Finset.univ.filter fun w : Fin 12 => F.t2 w = x := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
  have hfib_ge2 : 2 ≤ (Finset.univ.filter fun w : Fin 12 => F.t2 w = x).card := by
    calc 2 = ({u, v} : Finset (Fin 12)).card := (Finset.card_pair huv).symm
      _ ≤ _ := Finset.card_le_card hpair_sub
  have hfib_eq : Finset.univ.filter (fun w : Fin 12 => F.t2 w = x) = {u, v} :=
    (Finset.eq_of_subset_of_card_le hpair_sub (by have := (hbud x hxI).2; rw [Finset.card_pair huv]; omega)).symm
  have hdegI0 : (iBlock.filter fun j => F.Q x j = 2).card = 0 := by
    have := (hbud x hxI).1; omega
  have hIle1 : ∀ j ∈ iBlock, F.Q x j ≤ 1 := by
    intro j hj
    have hle2 := F.Q_le_two x j
    have hne2 : F.Q x j ≠ 2 := fun hq2 => by
      have hm : j ∈ iBlock.filter fun k => F.Q x k = 2 := Finset.mem_filter.mpr ⟨hj, hq2⟩
      rw [Finset.card_eq_zero.mp hdegI0] at hm; exact Finset.notMem_empty j hm
    omega
  have hzero_blk : ∀ (a : Fin 12), F.t2 a = x →
      ∀ w ∈ uBlock ⟨a.val / 4, by omega⟩, w ≠ ⟨a.val, by omega⟩ → F.Q x w = 0 := by
    intro a ha w hw hne
    have hsum := F.cardFix ⟨a.val / 4, by omega⟩ x
    rw [ite_eq_right (by omega)] at hsum
    have ha_mem : (⟨a.val, by omega⟩ : Fin 32) ∈ uBlock ⟨a.val / 4, by omega⟩ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hqa : F.Q x ⟨a.val, by omega⟩ = 2 := by
      rw [F.Q_symm]; exact (F.t2_eq_iff a x).mp ha
    rw [← Finset.add_sum_erase _ _ ha_mem, hqa] at hsum
    have hrest0 : ∑ z ∈ (uBlock ⟨a.val / 4, by omega⟩).erase ⟨a.val, by omega⟩, F.Q x z = 0 := by
      omega
    exact Finset.sum_eq_zero_iff.mp hrest0 w (Finset.mem_erase.mpr ⟨hne, hw⟩)
  refine ⟨hdiff, hdegI0, hIle1, hzero_blk u rfl, hzero_blk v heq.symm, ?_⟩
  intro r₃ hr₃u hr₃v
  have hle1_r3 : ∀ w ∈ uBlock r₃, F.Q x w ≤ 1 := by
    intro w hw
    have hdiv : w.val / 4 = r₃.val := (Finset.mem_filter.mp hw).2
    have hw12 : w.val < 12 := by omega
    have hle2 := F.Q_le_two x w
    have hne2 : F.Q x w ≠ 2 := by
      intro hq2
      have ht2w : F.t2 ⟨w.val, hw12⟩ = x :=
        (F.t2_eq_iff ⟨w.val, hw12⟩ x).mpr (by rw [F.Q_symm]; exact hq2)
      have hm : (⟨w.val, hw12⟩ : Fin 12) ∈ ({u, v} : Finset (Fin 12)) := by
        rw [← hfib_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht2w⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hwu | hwv
      · have := congrArg Fin.val hwu; dsimp at this; omega
      · have := congrArg Fin.val hwv; dsimp at this; omega
    omega
  exact (F.uBlock_two_ones_of_le_one (by omega) r₃ hle1_r3).2

/-! ### Section 5: Injective-`t₂` `I₁(12) ⊔ I₀(6)` Structural Theorem -/

/-- **Theorem 4 (`case2_injective_t2_i1_i0_structure` — Injective-`t₂` `I₁(12) ⊔ I₀(6)` Structure):**
On **ANY** `Case2Frame G g` with `Function.Injective F.t2`:
1. `I = iBlock` (`|I| = 18`) partitions into `I₁ = F.i1Set = im(t₂)` (`|I₁| = 12`) and
   `I₀ = F.i0Set = I \ I₁` (`|I₀| = 6`);
2. Every `x ∈ I₁` has a unique `t₂`-preimage `u : Fin 12` (so `Q₂`-degree `1` into `U`), exact
   `Q₂`-degree `1` inside `I`, `Q[x, w] = 0` on `U_{u/4} \ {u}`, and exact two `1`s (`Q ≤ 1`) on
   each of the other two blocks `U_{r'}` (`r' ≠ u/4`);
3. Every `x ∈ I₀` has `0` `t₂`-preimages (`Q₂`-degree `0` into `U`), exact `Q₂`-degree `2` inside
   `I`, and exact two `1`s (`Q ≤ 1`) on every block `U_r` (`r : Fin 3`);
4. Total `Q = 2` edges inside `I`: `24` directed (`((iBlock ×ˢ iBlock).filter ...).card = 24`) and
   **`12` undirected (`F.q2IGraph.edgeFinset.card = 12`)**;
5. In `F.q2IGraph`, every `k : Fin 18` has degree `1` if `case2IOrb k ∈ I₁` and `2` if
   `case2IOrb k ∈ I₀`, giving exact `12` degree-`1` vertices and `6` degree-`2` vertices. -/
theorem case2_injective_t2_i1_i0_structure (hinj : Function.Injective F.t2) :
    F.i1Set ⊆ iBlock ∧
    Disjoint F.i1Set F.i0Set ∧
    F.i1Set ∪ F.i0Set = iBlock ∧
    F.i1Set.card = 12 ∧
    F.i0Set.card = 6 ∧
    (∀ x ∈ F.i1Set,
      (∃! u : Fin 12, F.t2 u = x) ∧
      (uAll.filter fun u => F.Q x u = 2).card = 1 ∧
      (iBlock.filter fun j => F.Q x j = 2).card = 1 ∧
      ∃ u : Fin 12, F.t2 u = x ∧
        (∀ w ∈ uBlock ⟨u.val / 4, by omega⟩, w ≠ ⟨u.val, by omega⟩ → F.Q x w = 0) ∧
        (∀ r' : Fin 3, r'.val ≠ u.val / 4 →
          (∀ w ∈ uBlock r', F.Q x w ≤ 1) ∧
          ((uBlock r').filter fun w => F.Q x w = 1).card = 2)) ∧
    (∀ x ∈ F.i0Set,
      (∀ u : Fin 12, F.t2 u ≠ x) ∧
      (uAll.filter fun u => F.Q x u = 2).card = 0 ∧
      (iBlock.filter fun j => F.Q x j = 2).card = 2 ∧
      (∀ r : Fin 3, (∀ w ∈ uBlock r, F.Q x w ≤ 1) ∧
        ((uBlock r).filter fun w => F.Q x w = 1).card = 2)) ∧
    ((iBlock ×ˢ iBlock).filter fun p => F.Q p.1 p.2 = 2).card = 24 ∧
    F.q2IGraph.edgeFinset.card = 12 ∧
    (∀ x : Fin 18, (F.q2IGraph.neighborFinset x).card = if case2IOrb x ∈ F.i1Set then 1 else 2) ∧
    (Finset.univ.filter fun x : Fin 18 => (F.q2IGraph.neighborFinset x).card = 1).card = 12 ∧
    (Finset.univ.filter fun x : Fin 18 => (F.q2IGraph.neighborFinset x).card = 2).card = 6 := by
  have hi1_sub : F.i1Set ⊆ iBlock := by
    intro x hx; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact F.t2_mem_iBlock u
  have hdisj : Disjoint F.i1Set F.i0Set := Finset.disjoint_sdiff
  have hunion : F.i1Set ∪ F.i0Set = iBlock := Finset.union_sdiff_of_subset hi1_sub
  have hi1_card : F.i1Set.card = 12 := by
    rw [Case2Frame.i1Set, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hi0_card : F.i0Set.card = 6 := by
    have h := Finset.card_sdiff_add_card_eq_card hi1_sub
    rw [hi1_card, iBlock_card_18] at h; dsimp only [Case2Frame.i0Set]; omega
  have hu_fib_eq : ∀ x : Fin 32,
      (uAll.filter fun u => F.Q x u = 2).card =
        (Finset.univ.filter fun u : Fin 12 => F.t2 u = x).card := fun x => by
    refine (Finset.card_bij (fun (u : Fin 12) _ => (⟨u.val, by omega⟩ : Fin 32))
      (fun u hu => ?_) (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin 32 → ℕ) h))
      (fun k hk => ?_)).symm
    · have hq2 := (F.t2_eq_iff u x).mp (Finset.mem_filter.mp hu).2
      rw [F.Q_symm] at hq2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, hq2⟩
    · rcases Finset.mem_filter.mp hk with ⟨hkU, hq2⟩
      have hk12 : k.val < 12 := (Finset.mem_filter.mp hkU).2
      exact ⟨⟨k.val, hk12⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (F.t2_eq_iff ⟨k.val, hk12⟩ x).mpr (by rw [F.Q_symm]; exact hq2)⟩, Fin.ext rfl⟩
  -- Properties of `I₁`
  have hI1 : ∀ x ∈ F.i1Set,
      (∃! u : Fin 12, F.t2 u = x) ∧
      (uAll.filter fun u => F.Q x u = 2).card = 1 ∧
      (iBlock.filter fun j => F.Q x j = 2).card = 1 ∧
      ∃ u : Fin 12, F.t2 u = x ∧
        (∀ w ∈ uBlock ⟨u.val / 4, by omega⟩, w ≠ ⟨u.val, by omega⟩ → F.Q x w = 0) ∧
        (∀ r' : Fin 3, r'.val ≠ u.val / 4 →
          (∀ w ∈ uBlock r', F.Q x w ≤ 1) ∧
          ((uBlock r').filter fun w => F.Q x w = 1).card = 2) := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    have huniq : ∃! v : Fin 12, F.t2 v = F.t2 u := ⟨u, rfl, fun v hv => hinj hv⟩
    have hfib1 : (Finset.univ.filter fun v : Fin 12 => F.t2 v = F.t2 u).card = 1 := by
      refine Finset.card_eq_one.mpr ⟨u, ?_⟩
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hv => hinj hv, fun hv => by rw [hv]⟩
    have hbud := F.iBlock_q2_budget (F.t2_mem_iBlock u)
    have hdegI1 : (iBlock.filter fun j => F.Q (F.t2 u) j = 2).card = 1 := by omega
    have hx14 : 14 ≤ (F.t2 u).val := (F.t2_spec u).1
    have hzero_same : ∀ w ∈ uBlock ⟨u.val / 4, by omega⟩, w ≠ ⟨u.val, by omega⟩ →
        F.Q (F.t2 u) w = 0 := by
      intro w hw hne
      have hsum := F.cardFix ⟨u.val / 4, by omega⟩ (F.t2 u)
      rw [ite_eq_right (by omega)] at hsum
      have hu_mem : (⟨u.val, by omega⟩ : Fin 32) ∈ uBlock ⟨u.val / 4, by omega⟩ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hqu : F.Q (F.t2 u) ⟨u.val, by omega⟩ = 2 := by
        rw [F.Q_symm]; exact (F.t2_spec u).2
      rw [← Finset.add_sum_erase _ _ hu_mem, hqu] at hsum
      have hrest0 : ∑ z ∈ (uBlock ⟨u.val / 4, by omega⟩).erase ⟨u.val, by omega⟩,
          F.Q (F.t2 u) z = 0 := by omega
      exact Finset.sum_eq_zero_iff.mp hrest0 w (Finset.mem_erase.mpr ⟨hne, hw⟩)
    have hother : ∀ r' : Fin 3, r'.val ≠ u.val / 4 →
        (∀ w ∈ uBlock r', F.Q (F.t2 u) w ≤ 1) ∧
        ((uBlock r').filter fun w => F.Q (F.t2 u) w = 1).card = 2 := by
      intro r' hr'
      have hle1 : ∀ w ∈ uBlock r', F.Q (F.t2 u) w ≤ 1 := by
        intro w hw
        have hdiv : w.val / 4 = r'.val := (Finset.mem_filter.mp hw).2
        have hw12 : w.val < 12 := by omega
        have hle2 := F.Q_le_two (F.t2 u) w
        have hne2 : F.Q (F.t2 u) w ≠ 2 := fun hq2 => by
          have ht2w : F.t2 ⟨w.val, hw12⟩ = F.t2 u :=
            (F.t2_eq_iff ⟨w.val, hw12⟩ (F.t2 u)).mpr (by rw [F.Q_symm]; exact hq2)
          have heq := congrArg Fin.val (hinj ht2w); dsimp at heq; omega
        omega
      exact ⟨hle1, (F.uBlock_two_ones_of_le_one (by omega) r' hle1).1⟩
    exact ⟨huniq, by rw [hu_fib_eq, hfib1], hdegI1, ⟨u, rfl, hzero_same, hother⟩⟩
  -- Properties of `I₀`
  have hI0 : ∀ x ∈ F.i0Set,
      (∀ u : Fin 12, F.t2 u ≠ x) ∧
      (uAll.filter fun u => F.Q x u = 2).card = 0 ∧
      (iBlock.filter fun j => F.Q x j = 2).card = 2 ∧
      (∀ r : Fin 3, (∀ w ∈ uBlock r, F.Q x w ≤ 1) ∧
        ((uBlock r).filter fun w => F.Q x w = 1).card = 2) := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxI, hxnot1⟩
    have hx14 : 14 ≤ x.val := (Finset.mem_filter.mp hxI).2
    have hno : ∀ u : Fin 12, F.t2 u ≠ x := fun u hu =>
      hxnot1 (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩)
    have hfib0 : (Finset.univ.filter fun u : Fin 12 => F.t2 u = x).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu; exact hno u (Finset.mem_filter.mp hu).2
    have hbud := F.iBlock_q2_budget hxI
    have hdegI2 : (iBlock.filter fun j => F.Q x j = 2).card = 2 := by omega
    have hblk : ∀ r : Fin 3, (∀ w ∈ uBlock r, F.Q x w ≤ 1) ∧
        ((uBlock r).filter fun w => F.Q x w = 1).card = 2 := by
      intro r
      have hle1 : ∀ w ∈ uBlock r, F.Q x w ≤ 1 := by
        intro w hw
        have hdiv : w.val / 4 = r.val := (Finset.mem_filter.mp hw).2
        have hw12 : w.val < 12 := by omega
        have hle2 := F.Q_le_two x w
        have hne2 : F.Q x w ≠ 2 := fun hq2 =>
          hno ⟨w.val, hw12⟩ ((F.t2_eq_iff ⟨w.val, hw12⟩ x).mpr (by rw [F.Q_symm]; exact hq2))
        omega
      exact ⟨hle1, (F.uBlock_two_ones_of_le_one (by omega) r hle1).1⟩
    exact ⟨hno, by rw [hu_fib_eq, hfib0], hdegI2, hblk⟩
  -- `F.q2IGraph` degrees and edge counts
  have hnb_card : ∀ x : Fin 18,
      (F.q2IGraph.neighborFinset x).card = (iBlock.filter fun j => F.Q (case2IOrb x) j = 2).card := by
    intro x
    refine Finset.card_bij (fun (y : Fin 18) _ => case2IOrb y)
      (fun y hy => Finset.mem_filter.mpr
        ⟨case2IOrb_mem_iBlock y, (SimpleGraph.mem_neighborFinset _ _ _).mp hy⟩)
      (fun _ _ _ _ h => case2IOrb_inj h)
      (fun j hj => ?_)
    rcases Finset.mem_filter.mp hj with ⟨hjI, hq2⟩
    have hj14 : 14 ≤ j.val := (Finset.mem_filter.mp hjI).2
    have hjk : case2IOrb ⟨j.val - 14, by omega⟩ = j := Fin.ext (by dsimp [case2IOrb]; omega)
    have hadj_x : F.q2IGraph.Adj x ⟨j.val - 14, by omega⟩ := by
      change F.Q (case2IOrb x) (case2IOrb ⟨j.val - 14, by omega⟩) = 2
      rw [hjk]; exact hq2
    exact ⟨⟨j.val - 14, by omega⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_x, hjk⟩
  have hdeg_if : ∀ x : Fin 18,
      (F.q2IGraph.neighborFinset x).card = if case2IOrb x ∈ F.i1Set then 1 else 2 := by
    intro x
    rw [hnb_card x]
    by_cases hx1 : case2IOrb x ∈ F.i1Set
    · rw [ite_eq_left hx1]; exact (hI1 (case2IOrb x) hx1).2.2.1
    · rw [ite_eq_right hx1]
      exact (hI0 (case2IOrb x) (Finset.mem_sdiff.mpr ⟨case2IOrb_mem_iBlock x, hx1⟩)).2.2.1
  have hdeg_sum : ∑ x : Fin 18, F.q2IGraph.degree x = 24 := by
    have hpt : ∀ x : Fin 18, F.q2IGraph.degree x = if case2IOrb x ∈ F.i1Set then 1 else 2 := fun x => by
      rw [← F.q2IGraph.card_neighborFinset_eq_degree, hdeg_if x]
    simp_rw [hpt]
    have hbij : ∑ x : Fin 18, (if case2IOrb x ∈ F.i1Set then (1 : ℕ) else 2) =
        ∑ j ∈ iBlock, (if j ∈ F.i1Set then (1 : ℕ) else 2) := by
      refine Finset.sum_bij (fun (x : Fin 18) _ => case2IOrb x) (fun x _ => case2IOrb_mem_iBlock x)
        (fun _ _ _ _ h => case2IOrb_inj h)
        (fun j hj => by
          have hj14 : 14 ≤ j.val := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.val - 14, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [case2IOrb]; omega)⟩)
        (fun _ _ => rfl)
    rw [hbij, ← hunion, Finset.sum_union hdisj]
    have s1 : ∑ j ∈ F.i1Set, (if j ∈ F.i1Set then (1 : ℕ) else 2) = 12 := by
      calc ∑ j ∈ F.i1Set, (if j ∈ F.i1Set then (1 : ℕ) else 2)
          = ∑ _j ∈ F.i1Set, (1 : ℕ) := Finset.sum_congr rfl fun j hj => by simp [hj]
        _ = 12 := by rw [Finset.sum_const, smul_eq_mul, hi1_card]
    have s0 : ∑ j ∈ F.i0Set, (if j ∈ F.i1Set then (1 : ℕ) else 2) = 12 := by
      calc ∑ j ∈ F.i0Set, (if j ∈ F.i1Set then (1 : ℕ) else 2)
          = ∑ _j ∈ F.i0Set, (2 : ℕ) :=
            Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_sdiff.mp hj).2]
        _ = 12 := by rw [Finset.sum_const, smul_eq_mul, hi0_card]
    omega
  have hedge12 : F.q2IGraph.edgeFinset.card = 12 := by
    have hh := F.q2IGraph.sum_degrees_eq_twice_card_edges
    rw [hdeg_sum] at hh; omega
  have hdir24 : ((iBlock ×ˢ iBlock).filter fun p => F.Q p.1 p.2 = 2).card = 24 := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (iBlock ×ˢ iBlock).filter fun p => F.Q p.1 p.2 = 2)
      (t := iBlock) (f := Prod.fst)
      (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    rw [hfib]
    have hrow : ∀ x ∈ iBlock,
        (((iBlock ×ˢ iBlock).filter fun p => F.Q p.1 p.2 = 2).filter fun p => p.1 = x).card =
          (iBlock.filter fun j => F.Q x j = 2).card := by
      intro x hx
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, hpx⟩
        rcases Finset.mem_filter.mp hp1 with ⟨hprod, hq2⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).2, hpx ▸ hq2⟩
      · intro p₁ hp₁ p₂ hp₂ h2
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h2
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjI, hq2⟩
        exact ⟨(x, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx, hjI⟩, hq2⟩, rfl⟩, rfl⟩
    rw [Finset.sum_congr rfl hrow]
    have s1 : ∑ x ∈ F.i1Set, (iBlock.filter fun j => F.Q x j = 2).card = 12 := by
      calc ∑ x ∈ F.i1Set, (iBlock.filter fun j => F.Q x j = 2).card
          = ∑ _x ∈ F.i1Set, 1 := Finset.sum_congr rfl fun x hx => (hI1 x hx).2.2.1
        _ = 12 := by rw [Finset.sum_const, smul_eq_mul, hi1_card]
    have s0 : ∑ x ∈ F.i0Set, (iBlock.filter fun j => F.Q x j = 2).card = 12 := by
      calc ∑ x ∈ F.i0Set, (iBlock.filter fun j => F.Q x j = 2).card
          = ∑ _x ∈ F.i0Set, 2 := Finset.sum_congr rfl fun x hx => (hI0 x hx).2.2.1
        _ = 12 := by rw [Finset.sum_const, smul_eq_mul, hi0_card]
    have hsum_eq : ∑ x ∈ iBlock, (iBlock.filter fun j => F.Q x j = 2).card =
        ∑ x ∈ F.i1Set ∪ F.i0Set, (iBlock.filter fun j => F.Q x j = 2).card :=
      congrArg (fun s => ∑ x ∈ s, (iBlock.filter fun j => F.Q x j = 2).card) hunion.symm
    rw [hsum_eq, Finset.sum_union hdisj, s1, s0]
  have hd1_12 : (Finset.univ.filter fun x : Fin 18 => (F.q2IGraph.neighborFinset x).card = 1).card = 12 := by
    have hbij : (Finset.univ.filter fun x : Fin 18 => (F.q2IGraph.neighborFinset x).card = 1).card =
        F.i1Set.card := by
      refine Finset.card_bij (fun x _ => case2IOrb x) ?_ (fun _ _ _ _ h => case2IOrb_inj h) ?_
      · intro x hx
        have h1 := (Finset.mem_filter.mp hx).2
        rw [hdeg_if x] at h1
        by_contra hnot; rw [ite_eq_right hnot] at h1; omega
      · intro j hj
        have hj14 : 14 ≤ j.val := (Finset.mem_filter.mp (hi1_sub hj)).2
        have hjk : case2IOrb ⟨j.val - 14, by omega⟩ = j := Fin.ext (by dsimp [case2IOrb]; omega)
        exact ⟨⟨j.val - 14, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hdeg_if, hjk]; simp [hj]⟩, hjk⟩
    rw [hbij, hi1_card]
  have hd2_6 : (Finset.univ.filter fun x : Fin 18 => (F.q2IGraph.neighborFinset x).card = 2).card = 6 := by
    have hbij : (Finset.univ.filter fun x : Fin 18 => (F.q2IGraph.neighborFinset x).card = 2).card =
        F.i0Set.card := by
      refine Finset.card_bij (fun x _ => case2IOrb x) ?_ (fun _ _ _ _ h => case2IOrb_inj h) ?_
      · intro x hx
        have h2 := (Finset.mem_filter.mp hx).2
        rw [hdeg_if x] at h2
        have hnot1 : case2IOrb x ∉ F.i1Set := fun h => by rw [ite_eq_left h] at h2; omega
        exact Finset.mem_sdiff.mpr ⟨case2IOrb_mem_iBlock x, hnot1⟩
      · intro j hj
        rcases Finset.mem_sdiff.mp hj with ⟨hjI, hjnot1⟩
        have hj14 : 14 ≤ j.val := (Finset.mem_filter.mp hjI).2
        have hjk : case2IOrb ⟨j.val - 14, by omega⟩ = j := Fin.ext (by dsimp [case2IOrb]; omega)
        exact ⟨⟨j.val - 14, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hdeg_if, hjk]; simp [hjnot1]⟩, hjk⟩
    rw [hbij, hi0_card]
  exact ⟨hi1_sub, hdisj, hunion, hi1_card, hi0_card, hI1, hI0, hdir24, hedge12, hdeg_if, hd1_12, hd2_6⟩

/-! ### Section 6: Path-and-Cycle Component Decomposition of `Q₂(I)` -/

section DegOneTwoComponents

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (H : SimpleGraph α) [DecidableRel H.Adj]

/-- One greedy step along a graph of max degree `≤ 2`: from `(prev, cur)`, move to a neighbor of
`cur` distinct from `prev` if one exists, otherwise stay at `(cur, cur)`. -/
private noncomputable def greedyStep (p : α × α) : α × α :=
  if h : ∃ z : α, H.Adj p.2 z ∧ z ≠ p.1 then (p.2, Classical.choose h) else (p.2, p.2)

/-- Iterated greedy-walk state pairs `(w_k, w_{k+1})`. -/
private noncomputable def greedyPair (a b : α) : ℕ → α × α
  | 0 => (a, b)
  | n + 1 => greedyStep H (greedyPair a b n)

/-- Vertex `w_k` at step `k` of the greedy walk starting with edge `a ~ b`. -/
private noncomputable def greedyWalk (a b : α) (n : ℕ) : α :=
  (greedyPair H a b n).1

private lemma greedyPair_fst (a b : α) (n : ℕ) :
    (greedyPair H a b n).1 = greedyWalk H a b n := rfl

private lemma greedyPair_snd (a b : α) (n : ℕ) :
    (greedyPair H a b n).2 = greedyWalk H a b (n + 1) := by
  dsimp only [greedyWalk, greedyPair, greedyStep]
  split_ifs <;> rfl

private lemma greedyWalk_zero (a b : α) : greedyWalk H a b 0 = a := rfl

private lemma greedyWalk_one (a b : α) : greedyWalk H a b 1 = b := by
  rw [← greedyPair_snd H a b 0]; rfl

private lemma greedyWalk_step_deg2 {a b : α} (n : ℕ)
    (hadj : H.Adj (greedyWalk H a b n) (greedyWalk H a b (n + 1)))
    (hdeg2 : (H.neighborFinset (greedyWalk H a b (n + 1))).card = 2) :
    H.Adj (greedyWalk H a b (n + 1)) (greedyWalk H a b (n + 2)) ∧
    greedyWalk H a b (n + 2) ≠ greedyWalk H a b n ∧
    H.neighborFinset (greedyWalk H a b (n + 1)) =
      {greedyWalk H a b n, greedyWalk H a b (n + 2)} := by
  have hex : ∃ z : α, H.Adj (greedyWalk H a b (n + 1)) z ∧ z ≠ greedyWalk H a b n := by
    have hm : greedyWalk H a b n ∈ H.neighborFinset (greedyWalk H a b (n + 1)) :=
      (SimpleGraph.mem_neighborFinset H _ _).mpr hadj.symm
    have hcard : ((H.neighborFinset (greedyWalk H a b (n + 1))).erase (greedyWalk H a b n)).card = 1 := by
      rw [Finset.card_erase_of_mem hm, hdeg2]
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hcard]; norm_num)
    rcases Finset.mem_erase.mp hz with ⟨hne, hmem⟩
    exact ⟨z, (SimpleGraph.mem_neighborFinset H _ _).mp hmem, hne⟩
  have hnext : greedyWalk H a b (n + 2) = Classical.choose hex := by
    rw [← greedyPair_snd H a b (n + 1)]
    dsimp only [greedyPair, greedyStep]
    have hp1 : (greedyPair H a b n).1 = greedyWalk H a b n := rfl
    have hp2 : (greedyPair H a b n).2 = greedyWalk H a b (n + 1) := greedyPair_snd H a b n
    simp only [hp1, hp2, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  rw [← hnext] at hspec
  refine ⟨hspec.1, hspec.2, ?_⟩
  have hsub : ({greedyWalk H a b n, greedyWalk H a b (n + 2)} : Finset α) ⊆
      H.neighborFinset (greedyWalk H a b (n + 1)) := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (SimpleGraph.mem_neighborFinset H _ _).mpr hadj.symm
    · exact (SimpleGraph.mem_neighborFinset H _ _).mpr hspec.1
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hspec.2.symm, hdeg2])).symm

omit [Fintype α] [DecidableEq α] [DecidableRel H.Adj] in
private lemma walk_mem_of_closed {T : Finset α}
    (hclosed : ∀ u ∈ T, ∀ v : α, H.Adj u v → v ∈ T) :
    ∀ {u v : α}, H.Walk u v → u ∈ T → v ∈ T
  | _, _, .nil, hu => hu
  | _, _, .cons hadj w, hu => walk_mem_of_closed hclosed w (hclosed _ hu _ hadj)

omit [Fintype α] [DecidableEq α] [DecidableRel H.Adj] in
private lemma closed_subset_eq_comp {C : H.ConnectedComponent} {S T : Finset α}
    (hS : ∀ v : α, v ∈ S ↔ H.connectedComponentMk v = C)
    (hTS : T ⊆ S) (hTne : T.Nonempty)
    (hclosed : ∀ u ∈ T, ∀ v : α, H.Adj u v → v ∈ T) : T = S := by
  refine Finset.Subset.antisymm hTS fun v hv => ?_
  obtain ⟨u₀, hu₀T⟩ := hTne
  have hu₀C : H.connectedComponentMk u₀ = C := (hS u₀).mp (hTS hu₀T)
  have hvC : H.connectedComponentMk v = C := (hS v).mp hv
  have hreach : H.Reachable u₀ v := SimpleGraph.ConnectedComponent.eq.mp (hu₀C.trans hvC.symm)
  obtain ⟨walk⟩ := hreach
  exact walk_mem_of_closed H hclosed walk hu₀T

/-- Every connected component of a finite simple graph with all vertex degrees in `{1, 2}` is
either a path (`IsPathComp`) whose endpoints are the degree-`1` vertices or a cycle
(`IsCycleComp`) of degree-`2` vertices. -/
private lemma deg_one_two_component_classification
    (hdeg : ∀ v : α, (H.neighborFinset v).card = 1 ∨ (H.neighborFinset v).card = 2)
    (EndSet : Finset α)
    (hEnd : ∀ v : α, v ∈ EndSet ↔ (H.neighborFinset v).card = 1)
    (C : H.ConnectedComponent) (S : Finset α)
    (hS : ∀ v : α, v ∈ S ↔ H.connectedComponentMk v = C) :
    IsPathComp H S EndSet ∨ IsCycleComp H S EndSet := by
  have hS_closed : ∀ u ∈ S, ∀ v : α, H.Adj u v → v ∈ S := by
    intro u hu v huv
    have huC : H.connectedComponentMk u = C := (hS u).mp hu
    refine (hS v).mpr ?_
    rw [← huC]
    exact (SimpleGraph.ConnectedComponent.eq.mpr huv.reachable).symm
  by_cases hex1 : ∃ a ∈ S, (H.neighborFinset a).card = 1
  · -- Case 1: Path component starting at a degree-1 vertex `a ∈ S`
    left
    obtain ⟨a, haS, ha1⟩ := hex1
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp ha1
    have hab : H.Adj a b := (SimpleGraph.mem_neighborFinset H a b).mp (by rw [hb_eq]; simp)
    let w := greedyWalk H a b
    have hw0 : w 0 = a := greedyWalk_zero H a b
    have hw1 : w 1 = b := greedyWalk_one H a b
    have hstep_upto : ∀ k : ℕ, (∀ i : ℕ, 0 < i → i < k → (H.neighborFinset (w i)).card = 2) →
        (∀ i : ℕ, i < k → H.Adj (w i) (w (i + 1))) ∧
        (∀ i : ℕ, i ≤ k → w i ∈ S) ∧
        (∀ i : ℕ, 0 < i → i < k → w (i + 1) ≠ w (i - 1) ∧
          H.neighborFinset (w i) = {w (i - 1), w (i + 1)}) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨fun i hi => by omega, fun i hi => by
          have : i = 0 := by omega
          subst this; rw [hw0]; exact haS, fun i h0 hk => by omega⟩
      | succ k ih =>
        intro h2
        rcases eq_or_ne k 0 with rfl | hk0
        · refine ⟨fun i hi => by
              have : i = 0 := by omega
              subst this; rw [hw0, hw1]; exact hab,
            fun i hi => by
              rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
              · rw [hw0]; exact haS
              · rw [hw1]; exact hS_closed a haS b hab,
            fun i h0 h1 => by omega⟩
        · obtain ⟨hadj_k, hmem_k, hnb_k⟩ := ih (fun i h0 hi => h2 i h0 (by omega))
          have hadj_prev : H.Adj (w (k - 1)) (w k) := by
            have := hadj_k (k - 1) (by omega); rwa [show k - 1 + 1 = k by omega] at this
          have hdeg_k : (H.neighborFinset (w k)).card = 2 := h2 k (by omega) (by omega)
          have hst := greedyWalk_step_deg2 H (k - 1)
            (by rwa [show k - 1 + 1 = k by omega]) (by rwa [show k - 1 + 1 = k by omega])
          have hk1 : k - 1 + 1 = k := by omega
          have hk2 : k - 1 + 2 = k + 1 := by omega
          rw [hk1, hk2] at hst
          refine ⟨fun i hi => ?_, fun i hi => ?_, fun i h0 hi => ?_⟩
          · rcases (by omega : i < k ∨ i = k) with hlt | rfl
            · exact hadj_k i hlt
            · exact hst.1
          · rcases (by omega : i ≤ k ∨ i = k + 1) with hle | rfl
            · exact hmem_k i hle
            · exact hS_closed (w k) (hmem_k k le_rfl) (w (k + 1)) hst.1
          · rcases (by omega : i < k ∨ i = k) with hlt | rfl
            · exact hnb_k i h0 hlt
            · exact ⟨hst.2.1, hst.2.2⟩
    have hinj_upto : ∀ k : ℕ, (∀ i : ℕ, 0 < i → i < k → (H.neighborFinset (w i)).card = 2) →
        ∀ i j : ℕ, i < j → j ≤ k → w i ≠ w j := by
      intro k h2
      obtain ⟨hadj_k, _, hnb_k⟩ := hstep_upto k h2
      intro i j hij hjk
      induction j using Nat.strongRecOn generalizing i with
      | ind j ihj =>
        intro heq
        by_cases hj1 : j = i + 1
        · subst hj1; exact H.loopless.irrefl _ (heq ▸ hadj_k i (by omega))
        · by_cases hj2 : j = i + 2
          · subst hj2
            have hne := (hnb_k (i + 1) (by omega) (by omega)).1
            exact hne (by simpa using heq.symm)
          · have hadj_jm1 : H.Adj (w (j - 1)) (w j) := by
              have := hadj_k (j - 1) (by omega); rwa [show j - 1 + 1 = j by omega] at this
            have hprev_nb : w (j - 1) ∈ H.neighborFinset (w j) :=
              (SimpleGraph.mem_neighborFinset H _ _).mpr hadj_jm1.symm
            rw [← heq] at hprev_nb
            by_cases hi0 : i = 0
            · subst hi0
              rw [hw0, hb_eq, Finset.mem_singleton] at hprev_nb
              exact ihj (j - 1) (by omega) 1 (by omega) (by omega) (hw1.trans hprev_nb.symm)
            · rw [(hnb_k i (by omega) (by omega)).2, Finset.mem_insert, Finset.mem_singleton] at hprev_nb
              rcases hprev_nb with h1 | h2'
              · exact ihj (j - 1) (by omega) (i - 1) (by omega) (by omega) h1.symm
              · exact ihj (j - 1) (by omega) (i + 1) (by omega) (by omega) h2'.symm
    have hex_end : ∃ k : ℕ, 1 ≤ k ∧ (H.neighborFinset (w k)).card = 1 := by
      by_contra hno; push Not at hno
      have hall2 : ∀ i : ℕ, 0 < i → (H.neighborFinset (w i)).card = 2 := fun i hi =>
        (hdeg (w i)).resolve_left (hno i hi)
      let N := Fintype.card α + 1
      have hinjN : Set.InjOn w (Finset.range N : Set ℕ) := by
        intro i hi j hj heq
        have hi' : i < N := Finset.mem_range.mp hi
        have hj' : j < N := Finset.mem_range.mp hj
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hinj_upto N (fun m hm _ => hall2 m hm) i j hlt (by omega) heq
        · exact hinj_upto N (fun m hm _ => hall2 m hm) j i hgt (by omega) heq.symm
      have hcard := Finset.card_image_of_injOn hinjN
      have hle : ((Finset.range N).image w).card ≤ Fintype.card α := Finset.card_le_univ _
      rw [hcard, Finset.card_range] at hle; omega
    let L := Nat.find hex_end
    have hL_spec : 1 ≤ L ∧ (H.neighborFinset (w L)).card = 1 := Nat.find_spec hex_end
    have hL_min : ∀ i : ℕ, 0 < i → i < L → (H.neighborFinset (w i)).card = 2 := fun i h0 hi =>
      (hdeg (w i)).resolve_left fun h1 => Nat.find_min hex_end hi ⟨h0, h1⟩
    obtain ⟨hadjL, hmemL, hnbL⟩ := hstep_upto L hL_min
    have hinjL : ∀ i j : ℕ, i < j → j ≤ L → w i ≠ w j := hinj_upto L hL_min
    have hnb_end : H.neighborFinset (w L) = {w (L - 1)} := by
      have hadj_Lm1 : H.Adj (w (L - 1)) (w L) := by
        have := hadjL (L - 1) (by omega); rwa [show L - 1 + 1 = L by omega] at this
      have hm : w (L - 1) ∈ H.neighborFinset (w L) :=
        (SimpleGraph.mem_neighborFinset H _ _).mpr hadj_Lm1.symm
      exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hm)
        (by rw [Finset.card_singleton, hL_spec.2])).symm
    let T : Finset α := (Finset.range (L + 1)).image w
    have hTS : T ⊆ S := by
      intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact hmemL i (by have := Finset.mem_range.mp hi; omega)
    have hTclosed : ∀ u ∈ T, ∀ v : α, H.Adj u v → v ∈ T := by
      intro u hu v huv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      have hiL : i ≤ L := by have := Finset.mem_range.mp hi; omega
      have hvm : v ∈ H.neighborFinset (w i) := (SimpleGraph.mem_neighborFinset H _ _).mpr huv
      by_cases hi0 : i = 0
      · subst hi0
        rw [hw0, hb_eq, Finset.mem_singleton] at hvm
        exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), hw1.trans hvm.symm⟩
      · by_cases hiEq : i = L
        · subst hiEq; rw [hnb_end, Finset.mem_singleton] at hvm
          exact Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr (by omega), hvm.symm⟩
        · rw [(hnbL i (by omega) (by omega)).2, Finset.mem_insert, Finset.mem_singleton] at hvm
          rcases hvm with rfl | rfl
          · exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), rfl⟩
          · exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩
    have hTeqS : T = S := closed_subset_eq_comp H hS hTS
      ⟨a, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hw0⟩⟩ hTclosed
    have hbij : Function.Bijective (fun k : Fin (L + 1) =>
        (⟨w k.val, hTeqS ▸ Finset.mem_image.mpr ⟨k.val, Finset.mem_range.mpr k.isLt, rfl⟩⟩ : S)) := by
      refine ⟨fun i j heq => ?_, fun ⟨v, hv⟩ => ?_⟩
      · have hval : w i.val = w j.val := congrArg Subtype.val heq
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hinjL i.val j.val hlt (by omega) hval
        · exact hinjL j.val i.val hgt (by omega) hval.symm
      · rw [← hTeqS] at hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨⟨i, Finset.mem_range.mp hi⟩, Subtype.ext rfl⟩
    let p : Fin (L + 1) ≃ S := Equiv.ofBijective _ hbij
    refine ⟨L + 1, by omega, p, (hEnd _).mpr (by change (H.neighborFinset (w 0)).card = 1; rw [hw0]; exact ha1),
      (hEnd _).mpr hL_spec.2,
      fun k h0 hk => fun hm => by
        have h1 := (hEnd _).mp hm
        have h2 := hL_min k.val h0 (by omega)
        change (H.neighborFinset (w k.val)).card = 1 at h1
        omega,
      fun i j => ?_⟩
    change H.Adj (w i.val) (w j.val) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val
    have hEq_of_w : ∀ r s : ℕ, r ≤ L → s ≤ L → w r = w s → r = s := fun r s hr hs heq => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hinjL r s hlt hs heq
      · exact hinjL s r hgt hr heq.symm
    constructor
    · intro hij
      have hjm : w j.val ∈ H.neighborFinset (w i.val) := (SimpleGraph.mem_neighborFinset H _ _).mpr hij
      by_cases hi0 : i.val = 0
      · rw [hi0, hw0, hb_eq, Finset.mem_singleton] at hjm
        have hj1 : j.val = 1 := hEq_of_w j.val 1 (by omega) (by omega) (hjm.trans hw1.symm)
        omega
      · by_cases hiL : i.val = L
        · rw [hiL, hnb_end, Finset.mem_singleton] at hjm
          have hjL : j.val = L - 1 := hEq_of_w j.val (L - 1) (by omega) (by omega) hjm
          omega
        · rw [(hnbL i.val (by omega) (by omega)).2, Finset.mem_insert, Finset.mem_singleton] at hjm
          rcases hjm with h1 | h2'
          · have := hEq_of_w j.val (i.val - 1) (by omega) (by omega) h1; omega
          · have := hEq_of_w j.val (i.val + 1) (by omega) (by omega) h2'; omega
    · rintro (h | h)
      · rw [← h]; exact hadjL i.val (by omega)
      · rw [← h]; exact (hadjL j.val (by omega)).symm
  · -- Case 2: Cycle component (all vertices in `S` have degree `2`)
    right
    push Not at hex1
    have hall2S : ∀ v ∈ S, (H.neighborFinset v).card = 2 := fun v hv =>
      (hdeg v).resolve_left (hex1 v hv)
    obtain ⟨a, haC⟩ := C.exists_rep
    have haS : a ∈ S := (hS a).mpr haC
    have ha2 : (H.neighborFinset a).card = 2 := hall2S a haS
    obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (by rw [ha2]; norm_num)
    have hab : H.Adj a b := (SimpleGraph.mem_neighborFinset H a b).mp hb_mem
    let w := greedyWalk H a b
    have hw0 : w 0 = a := greedyWalk_zero H a b
    have hw1 : w 1 = b := greedyWalk_one H a b
    have hstep_all : ∀ k : ℕ,
        w k ∈ S ∧ H.Adj (w k) (w (k + 1)) ∧
        (0 < k → w (k + 1) ≠ w (k - 1) ∧ H.neighborFinset (w k) = {w (k - 1), w (k + 1)}) := by
      intro k
      induction k with
      | zero => exact ⟨hw0.symm ▸ haS, by rw [hw0, hw1]; exact hab, fun h => by omega⟩
      | succ k ih =>
        obtain ⟨hkS, hkadj, _⟩ := ih
        have hk1S : w (k + 1) ∈ S := hS_closed (w k) hkS (w (k + 1)) hkadj
        have hst := greedyWalk_step_deg2 H k hkadj (hall2S (w (k + 1)) hk1S)
        exact ⟨hk1S, hst.1, fun _ => ⟨hst.2.1, hst.2.2⟩⟩
    have hex_rep : ∃ j : ℕ, 1 ≤ j ∧ ∃ i : ℕ, i < j ∧ w i = w j := by
      let N := Fintype.card α + 1
      by_contra hno; push Not at hno
      have hinjN : Set.InjOn w (Finset.range N : Set ℕ) := by
        intro i hi j hj heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hno j (by omega) i hlt heq
        · exact hno i (by omega) j hgt heq.symm
      have hcard := Finset.card_image_of_injOn hinjN
      have hle : ((Finset.range N).image w).card ≤ Fintype.card α := Finset.card_le_univ _
      rw [hcard, Finset.card_range] at hle; omega
    let n := Nat.find hex_rep
    obtain ⟨hn1, i₀, hi₀_lt, hi₀_eq⟩ := Nat.find_spec hex_rep
    have hinj_n : ∀ i j : ℕ, i < j → j < n → w i ≠ w j := fun i j hij hjn heq =>
      Nat.find_min hex_rep hjn ⟨by omega, i, hij, heq⟩
    have hi₀_zero : i₀ = 0 := by
      by_contra hi₀_pos
      have hne1 : n ≠ i₀ + 1 := fun h => by
        have hadj := (hstep_all i₀).2.1
        rw [← h, ← hi₀_eq] at hadj
        exact H.loopless.irrefl _ hadj
      have hne2 : n ≠ i₀ + 2 := fun h => by
        have hst := ((hstep_all (i₀ + 1)).2.2 (by omega)).1
        have hst' : w (i₀ + 2) ≠ w i₀ := by simpa using hst
        rw [← h] at hst'
        exact hst' hi₀_eq.symm
      have hadj_nm1 : H.Adj (w (n - 1)) (w n) := by
        have := (hstep_all (n - 1)).2.1; rwa [show n - 1 + 1 = n by omega] at this
      have hprev_nb : w (n - 1) ∈ H.neighborFinset (w n) :=
        (SimpleGraph.mem_neighborFinset H _ _).mpr hadj_nm1.symm
      rw [← hi₀_eq, ((hstep_all i₀).2.2 (by omega)).2, Finset.mem_insert, Finset.mem_singleton] at hprev_nb
      rcases hprev_nb with h1 | h2'
      · exact hinj_n (i₀ - 1) (n - 1) (by omega) (by omega) h1.symm
      · exact hinj_n (i₀ + 1) (n - 1) (by omega) (by omega) h2'.symm
    subst hi₀_zero
    have hn_ge3 : 3 ≤ n := by
      by_contra hlt
      rcases (by omega : n = 1 ∨ n = 2) with h1 | h2
      · have hadj := (hstep_all 0).2.1
        rw [show (0 : ℕ) + 1 = n by omega, ← hi₀_eq] at hadj
        exact H.loopless.irrefl _ hadj
      · have hst := ((hstep_all 1).2.2 (by omega)).1
        have hst' : w 2 ≠ w 0 := by simpa using hst
        rw [← h2] at hst'
        exact hst' hi₀_eq.symm
    have hnb0 : H.neighborFinset (w 0) = {w 1, w (n - 1)} := by
      have h1 : w 1 ∈ H.neighborFinset (w 0) :=
        (SimpleGraph.mem_neighborFinset H _ _).mpr (hstep_all 0).2.1
      have hadj_nm1 : H.Adj (w (n - 1)) (w 0) := by
        have := (hstep_all (n - 1)).2.1
        rwa [show n - 1 + 1 = n by omega, ← hi₀_eq] at this
      have hnm1 : w (n - 1) ∈ H.neighborFinset (w 0) :=
        (SimpleGraph.mem_neighborFinset H _ _).mpr hadj_nm1.symm
      have hsub : ({w 1, w (n - 1)} : Finset α) ⊆ H.neighborFinset (w 0) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hne : w 1 ≠ w (n - 1) := hinj_n 1 (n - 1) (by omega) (by omega)
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hw0, ha2])).symm
    let T : Finset α := (Finset.range n).image w
    have hTS : T ⊆ S := by
      intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact (hstep_all i).1
    have hTclosed : ∀ u ∈ T, ∀ v : α, H.Adj u v → v ∈ T := by
      intro u hu v huv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      have hin : i < n := Finset.mem_range.mp hi
      have hvm : v ∈ H.neighborFinset (w i) := (SimpleGraph.mem_neighborFinset H _ _).mpr huv
      by_cases hi0 : i = 0
      · subst hi0; rw [hnb0, Finset.mem_insert, Finset.mem_singleton] at hvm
        rcases hvm with rfl | rfl
        · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
        · exact Finset.mem_image.mpr ⟨n - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · rw [((hstep_all i).2.2 (by omega)).2, Finset.mem_insert, Finset.mem_singleton] at hvm
        rcases hvm with rfl | rfl
        · exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), rfl⟩
        · by_cases hiLast : i + 1 = n
          · rw [hiLast, ← hi₀_eq]
            exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
          · exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩
    have hTeqS : T = S := closed_subset_eq_comp H hS hTS
      ⟨a, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hw0⟩⟩ hTclosed
    have hbij : Function.Bijective (fun k : Fin n =>
        (⟨w k.val, hTeqS ▸ Finset.mem_image.mpr ⟨k.val, Finset.mem_range.mpr k.isLt, rfl⟩⟩ : S)) := by
      refine ⟨fun i j heq => ?_, fun ⟨v, hv⟩ => ?_⟩
      · have hval : w i.val = w j.val := congrArg Subtype.val heq
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hinj_n i.val j.val hlt j.isLt hval
        · exact hinj_n j.val i.val hgt i.isLt hval.symm
      · rw [← hTeqS] at hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨⟨i, Finset.mem_range.mp hi⟩, Subtype.ext rfl⟩
    let p : Fin n ≃ S := Equiv.ofBijective _ hbij
    refine ⟨n, hn_ge3, p, fun k hm => by
        have h1 := (hEnd _).mp hm
        have h2 := hall2S (p k).1 (p k).2
        omega,
      fun i j => ?_⟩
    change H.Adj (w i.val) (w j.val) ↔ (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val
    have hEq_of_w : ∀ r s : ℕ, r < n → s < n → w r = w s → r = s := fun r s hr hs heq => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hinj_n r s hlt hs heq
      · exact hinj_n s r hgt hr heq.symm
    have hmod_step : ∀ {k : ℕ}, k < n → (k + 1) % n = if k + 1 = n then 0 else k + 1 := fun hk => by
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    constructor
    · intro hij
      have hjm : w j.val ∈ H.neighborFinset (w i.val) := (SimpleGraph.mem_neighborFinset H _ _).mpr hij
      rw [hmod_step i.isLt, hmod_step j.isLt]
      by_cases hi0 : i.val = 0
      · rw [hi0, hnb0, Finset.mem_insert, Finset.mem_singleton] at hjm
        rcases hjm with h1 | h2'
        · have hj1 := hEq_of_w j.val 1 j.isLt (by omega) h1
          left; split_ifs <;> omega
        · have hjL := hEq_of_w j.val (n - 1) j.isLt (by omega) h2'
          right; split_ifs <;> omega
      · rw [((hstep_all i.val).2.2 (by omega)).2, Finset.mem_insert, Finset.mem_singleton] at hjm
        rcases hjm with h1 | h2'
        · have hj1 := hEq_of_w j.val (i.val - 1) j.isLt (by omega) h1
          right; split_ifs <;> omega
        · by_cases hiLast : i.val + 1 = n
          · rw [hiLast, ← hi₀_eq] at h2'
            have hj0 := hEq_of_w j.val 0 j.isLt (by omega) h2'
            left; rw [ite_eq_left hiLast]; omega
          · have hj2 := hEq_of_w j.val (i.val + 1) j.isLt (by omega) h2'
            left; rw [ite_eq_right hiLast]; omega
    · rw [hmod_step i.isLt, hmod_step j.isLt]
      rintro (h | h)
      · by_cases hiLast : i.val + 1 = n
        · rw [ite_eq_left hiLast] at h
          have hstep := (hstep_all i.val).2.1
          rw [hiLast, ← hi₀_eq] at hstep
          rwa [← h]
        · rw [ite_eq_right hiLast] at h
          rw [← h]; exact (hstep_all i.val).2.1
      · by_cases hjLast : j.val + 1 = n
        · rw [ite_eq_left hjLast] at h
          have hstep := (hstep_all j.val).2.1.symm
          rw [hjLast, ← hi₀_eq] at hstep
          rwa [← h]
        · rw [ite_eq_right hjLast] at h
          rw [← h]; exact (hstep_all j.val).2.1.symm

omit [Fintype α] [DecidableRel H.Adj] in
private lemma isPathComp_inter_card_two {S EndSet : Finset α}
    (hP : IsPathComp H S EndSet) : (S ∩ EndSet).card = 2 := by
  rcases hP with ⟨n, hn, p, hp0, hpn, hmid, _⟩
  have hne_end : (p ⟨0, by omega⟩).1 ≠ (p ⟨n - 1, by omega⟩).1 := fun h => by
    have := p.injective (Subtype.ext h)
    have hv := congrArg Fin.val this; dsimp at hv; omega
  have heq : S ∩ EndSet = {(p ⟨0, by omega⟩).1, (p ⟨n - 1, by omega⟩).1} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxS, hx1⟩
      let k := p.symm ⟨x, hxS⟩
      have hpk : (p k).1 = x := congrArg Subtype.val (p.apply_symm_apply ⟨x, hxS⟩)
      by_cases hk0 : k.val = 0
      · left; rw [← hpk]; exact congrArg (fun j : Fin n => (p j).1) (Fin.ext hk0)
      · by_cases hkn : k.val + 1 = n
        · right; rw [← hpk]; exact congrArg (fun j : Fin n => (p j).1) (Fin.ext (by dsimp; omega))
        · exfalso; exact hmid k (by omega) (by omega) (hpk.symm ▸ hx1)
    · rintro (rfl | rfl)
      · exact ⟨(p ⟨0, by omega⟩).2, hp0⟩
      · exact ⟨(p ⟨n - 1, by omega⟩).2, hpn⟩
  rw [heq, Finset.card_pair hne_end]

omit [Fintype α] [DecidableRel H.Adj] in
private lemma isCycleComp_inter_empty_and_ge_four {S EndSet : Finset α}
    (hk3 : ∀ a b c : α, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c))
    (hC : IsCycleComp H S EndSet) : (S ∩ EndSet).card = 0 ∧ 4 ≤ S.card := by
  rcases hC with ⟨n, hn3, p, hno1, hadj⟩
  have h0 : (S ∩ EndSet).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx; rcases Finset.mem_inter.mp hx with ⟨hxS, hx1⟩
    let k := p.symm ⟨x, hxS⟩
    have hpk : (p k).1 = x := congrArg Subtype.val (p.apply_symm_apply ⟨x, hxS⟩)
    exact hno1 k (hpk.symm ▸ hx1)
  have hScard : S.card = n := by
    have h := Fintype.card_congr p
    simpa [Fintype.card_coe] using h.symm
  have hne3 : n ≠ 3 := by
    intro h3; subst h3
    have h01 : H.Adj (p ⟨0, by decide⟩).1 (p ⟨1, by decide⟩).1 :=
      (hadj ⟨0, by decide⟩ ⟨1, by decide⟩).mpr (Or.inl (by decide))
    have h12 : H.Adj (p ⟨1, by decide⟩).1 (p ⟨2, by decide⟩).1 :=
      (hadj ⟨1, by decide⟩ ⟨2, by decide⟩).mpr (Or.inl (by decide))
    have h02 : H.Adj (p ⟨0, by decide⟩).1 (p ⟨2, by decide⟩).1 :=
      (hadj ⟨0, by decide⟩ ⟨2, by decide⟩).mpr (Or.inr (by decide))
    exact hk3 _ _ _ ⟨h01, h12, h02⟩
  exact ⟨h0, by omega⟩

omit [DecidableRel H.Adj] in
private lemma mem_graphCompVerts (C : H.ConnectedComponent) (x : α) :
    x ∈ graphCompVerts H C ↔ H.connectedComponentMk x = C := by
  classical simp [graphCompVerts]

omit [DecidableRel H.Adj] in
private lemma mem_graphCompSet (S : Finset α) :
    S ∈ graphCompSet H ↔ ∃ x : α, graphCompVerts H (H.connectedComponentMk x) = S := by
  classical simp [graphCompSet]

omit [DecidableRel H.Adj] in
private lemma mem_graphPathComps (EndSet S : Finset α) :
    S ∈ graphPathComps H EndSet ↔ S ∈ graphCompSet H ∧ IsPathComp H S EndSet := by
  classical simp [graphPathComps]

omit [DecidableRel H.Adj] in
private lemma mem_graphCycleComps (EndSet S : Finset α) :
    S ∈ graphCycleComps H EndSet ↔ S ∈ graphCompSet H ∧ IsCycleComp H S EndSet := by
  classical simp [graphCycleComps]

/-- Abstract path-and-cycle component counting for any `K₃`-free `18`-vertex graph with `12`
degree-`1` vertices (`EndSet`) and `6` degree-`2` vertices (`Finset.univ \ EndSet`). -/
private lemma deg_one_two_comp_counts_18 (EndSet : Finset α)
    (hcard_α : Fintype.card α = 18)
    (hEnd_card : EndSet.card = 12)
    (hdeg : ∀ v : α, (H.neighborFinset v).card = 1 ∨ (H.neighborFinset v).card = 2)
    (hEnd : ∀ v : α, v ∈ EndSet ↔ (H.neighborFinset v).card = 1)
    (hk3 : ∀ a b c : α, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj a c)) :
    (∀ C : H.ConnectedComponent, graphCompVerts H C ∈ graphCompSet H) ∧
    Disjoint (graphPathComps H EndSet) (graphCycleComps H EndSet) ∧
    graphPathComps H EndSet ∪ graphCycleComps H EndSet = graphCompSet H ∧
    (∀ S ∈ graphPathComps H EndSet, IsPathComp H S EndSet ∧ (S ∩ EndSet).card = 2) ∧
    (∀ S ∈ graphCycleComps H EndSet,
      IsCycleComp H S EndSet ∧ (S ∩ EndSet).card = 0 ∧ 4 ≤ S.card ∧ S.card ≤ 6) ∧
    (graphPathComps H EndSet).card = 6 ∧
    (graphCycleComps H EndSet).card ≤ 1 := by
  have hC_mem : ∀ C : H.ConnectedComponent, graphCompVerts H C ∈ graphCompSet H := fun C => by
    obtain ⟨x, rfl⟩ := C.exists_rep
    exact (mem_graphCompSet H _).mpr ⟨x, rfl⟩
  have hclass : ∀ S ∈ graphCompSet H, IsPathComp H S EndSet ∨ IsCycleComp H S EndSet := by
    intro S hS
    obtain ⟨x, rfl⟩ := (mem_graphCompSet H S).mp hS
    exact deg_one_two_component_classification H hdeg EndSet hEnd
      (H.connectedComponentMk x) (graphCompVerts H (H.connectedComponentMk x))
      (mem_graphCompVerts H _)
  have hcard_sdiff : (Finset.univ \ EndSet).card = 6 := by
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ EndSet)
    rw [Finset.card_univ, hcard_α, hEnd_card] at hsd
    omega
  have hcyc_props : ∀ S : Finset α, IsCycleComp H S EndSet →
      (S ∩ EndSet).card = 0 ∧ 4 ≤ S.card ∧ S.card ≤ 6 := by
    intro S hC
    obtain ⟨h0, hge4⟩ := isCycleComp_inter_empty_and_ge_four H hk3 hC
    have hsub : S ⊆ Finset.univ \ EndSet := by
      intro x hxS
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hx1 => ?_⟩
      have hm : x ∈ S ∩ EndSet := Finset.mem_inter.mpr ⟨hxS, hx1⟩
      rw [Finset.card_eq_zero.mp h0] at hm; exact Finset.notMem_empty x hm
    have hle := Finset.card_le_card hsub
    exact ⟨h0, hge4, by omega⟩
  have hdisjPC : Disjoint (graphPathComps H EndSet) (graphCycleComps H EndSet) := by
    rw [Finset.disjoint_left]; intro S hP hC
    have h2 := isPathComp_inter_card_two H ((mem_graphPathComps H EndSet S).mp hP).2
    have h0 := (hcyc_props S ((mem_graphCycleComps H EndSet S).mp hC).2).1
    omega
  have hunionPC : graphPathComps H EndSet ∪ graphCycleComps H EndSet = graphCompSet H := by
    ext S
    rw [Finset.mem_union, mem_graphPathComps, mem_graphCycleComps]
    constructor
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
    · intro hS
      rcases hclass S hS with hP | hC
      · exact Or.inl ⟨hS, hP⟩
      · exact Or.inr ⟨hS, hC⟩
  have hpw_disj : (graphCompSet H : Set (Finset α)).PairwiseDisjoint id := by
    intro S₁ h1 S₂ h2 hne
    obtain ⟨x₁, rfl⟩ := (mem_graphCompSet H S₁).mp h1
    obtain ⟨x₂, rfl⟩ := (mem_graphCompSet H S₂).mp h2
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]; intro y hy1 hy2
    have h1' : H.connectedComponentMk y = H.connectedComponentMk x₁ :=
      (mem_graphCompVerts H _ y).mp hy1
    have h2' : H.connectedComponentMk y = H.connectedComponentMk x₂ :=
      (mem_graphCompVerts H _ y).mp hy2
    exact hne (by rw [← h1', h2'])
  have hsum_end : ∑ S ∈ graphCompSet H, (S ∩ EndSet).card = 12 := by
    have hpw' : (graphCompSet H : Set (Finset α)).PairwiseDisjoint (fun S => S ∩ EndSet) :=
      fun S₁ h1 S₂ h2 hne =>
        (hpw_disj h1 h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_biUnion hpw']
    have heq : (graphCompSet H).biUnion (fun S => S ∩ EndSet) = EndSet := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · rintro ⟨_, _, _, hx1⟩; exact hx1
      · intro hx1
        exact ⟨graphCompVerts H (H.connectedComponentMk x),
          (mem_graphCompSet H _).mpr ⟨x, rfl⟩,
          (mem_graphCompVerts H _ x).mpr rfl, hx1⟩
    rw [heq, hEnd_card]
  have hpath6 : (graphPathComps H EndSet).card = 6 := by
    rw [← hunionPC, Finset.sum_union hdisjPC] at hsum_end
    have hPsum : ∑ S ∈ graphPathComps H EndSet, (S ∩ EndSet).card =
        2 * (graphPathComps H EndSet).card := by
      calc ∑ S ∈ graphPathComps H EndSet, (S ∩ EndSet).card
          = ∑ _S ∈ graphPathComps H EndSet, 2 :=
            Finset.sum_congr rfl fun S hS =>
              isPathComp_inter_card_two H ((mem_graphPathComps H EndSet S).mp hS).2
        _ = 2 * (graphPathComps H EndSet).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hCsum : ∑ S ∈ graphCycleComps H EndSet, (S ∩ EndSet).card = 0 :=
      Finset.sum_eq_zero fun S hS => (hcyc_props S ((mem_graphCycleComps H EndSet S).mp hS).2).1
    rw [hPsum, hCsum] at hsum_end; omega
  have hcyc_le1 : (graphCycleComps H EndSet).card ≤ 1 := by
    have hpwC : (graphCycleComps H EndSet : Set (Finset α)).PairwiseDisjoint id :=
      fun S₁ h1 S₂ h2 hne =>
        hpw_disj ((mem_graphCycleComps H EndSet S₁).mp h1).1
          ((mem_graphCycleComps H EndSet S₂).mp h2).1 hne
    have hsubI0 : (graphCycleComps H EndSet).biUnion id ⊆ Finset.univ \ EndSet := by
      intro x hx
      obtain ⟨S, hSC, hxS⟩ := Finset.mem_biUnion.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hx1 => ?_⟩
      have h0 := (hcyc_props S ((mem_graphCycleComps H EndSet S).mp hSC).2).1
      have hm : x ∈ S ∩ EndSet := Finset.mem_inter.mpr ⟨hxS, hx1⟩
      rw [Finset.card_eq_zero.mp h0] at hm; exact Finset.notMem_empty x hm
    have hsum4 : 4 * (graphCycleComps H EndSet).card ≤ ((graphCycleComps H EndSet).biUnion id).card := by
      rw [Finset.card_biUnion hpwC]
      calc 4 * (graphCycleComps H EndSet).card = ∑ _S ∈ graphCycleComps H EndSet, 4 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ S ∈ graphCycleComps H EndSet, S.card :=
            Finset.sum_le_sum fun S hS => (hcyc_props S ((mem_graphCycleComps H EndSet S).mp hS).2).2.1
    have hle := Finset.card_le_card hsubI0
    omega
  exact ⟨hC_mem, hdisjPC, hunionPC,
    fun S hS => ⟨((mem_graphPathComps H EndSet S).mp hS).2,
      isPathComp_inter_card_two H ((mem_graphPathComps H EndSet S).mp hS).2⟩,
    fun S hS => ⟨((mem_graphCycleComps H EndSet S).mp hS).2,
      hcyc_props S ((mem_graphCycleComps H EndSet S).mp hS).2⟩,
    hpath6, hcyc_le1⟩

end DegOneTwoComponents

/-- **Theorem 5 (`case2_injective_t2_q2I_components` — Injective-`t₂` `Q₂(I)` Path-and-Cycle
Decomposition & Cross-Block Endgame Corollary):**
On **ANY** `Case2Frame G g`:
1. Unconditionally, `F.q2IGraph` is `K₃`-free (by `p3Case2_q2_graph_k3_free`).
2. Whenever `Function.Injective F.t2` (equivalently, whenever no cross-block pair `u/4 ≠ v/4`
   collides under `F.t2`):
   - Every connected component `C` of `F.q2IGraph` has `F.q2ICompVerts C ∈ F.q2ICompSet`, and
     `F.q2ICompSet` partitions disjointly into `F.q2IPathComps` and `F.q2ICycleComps`;
   - Every `S ∈ F.q2IPathComps` is a genuine path (`IsPathComp F.q2IGraph S F.i1Sub`) with
     exact `2` endpoints in `I₁` (`(S ∩ F.i1Sub).card = 2`) and all interior vertices in `I₀`;
   - Every `S ∈ F.q2ICycleComps` is a genuine cycle (`IsCycleComp F.q2IGraph S F.i1Sub`) entirely
     inside `I₀` (`(S ∩ F.i1Sub).card = 0`) of length **`4 ≤ S.card ≤ 6`**;
   - **Exact `6` path components (`F.q2IPathComps.card = 6`)** and **at most `1` cycle component
     (`F.q2ICycleComps.card ≤ 1`)**;
   - **Cross-block endgame corollary:** if `∀ u v : Fin 12, u.val / 4 ≠ v.val / 4 → F.t2 u ≠ F.t2 v`,
     then `Function.Injective F.t2`, `F.i1Set.card = 12`, `F.i0Set.card = 6`,
     `F.q2IGraph.edgeFinset.card = 12`, `F.q2IPathComps.card = 6`, and `F.q2ICycleComps.card ≤ 1`. -/
theorem case2_injective_t2_q2I_components :
    (∀ a b c : Fin 18, ¬ (F.q2IGraph.Adj a b ∧ F.q2IGraph.Adj b c ∧ F.q2IGraph.Adj a c)) ∧
    (Function.Injective F.t2 →
      (∀ C : F.q2IGraph.ConnectedComponent, F.q2ICompVerts C ∈ F.q2ICompSet) ∧
      Disjoint F.q2IPathComps F.q2ICycleComps ∧
      F.q2IPathComps ∪ F.q2ICycleComps = F.q2ICompSet ∧
      (∀ S ∈ F.q2IPathComps, IsPathComp F.q2IGraph S F.i1Sub ∧ (S ∩ F.i1Sub).card = 2) ∧
      (∀ S ∈ F.q2ICycleComps,
        IsCycleComp F.q2IGraph S F.i1Sub ∧ (S ∩ F.i1Sub).card = 0 ∧ 4 ≤ S.card ∧ S.card ≤ 6) ∧
      F.q2IPathComps.card = 6 ∧
      F.q2ICycleComps.card ≤ 1) ∧
    ((∀ u v : Fin 12, u.val / 4 ≠ v.val / 4 → F.t2 u ≠ F.t2 v) →
      Function.Injective F.t2 ∧
      F.i1Set.card = 12 ∧
      F.i0Set.card = 6 ∧
      F.q2IGraph.edgeFinset.card = 12 ∧
      F.q2IPathComps.card = 6 ∧
      F.q2ICycleComps.card ≤ 1) := by
  have hk3free : ∀ a b c : Fin 18,
      ¬ (F.q2IGraph.Adj a b ∧ F.q2IGraph.Adj b c ∧ F.q2IGraph.Adj a c) := by
    rintro a b c ⟨hab, hbc, hac⟩
    have hab_ne : case2IOrb a ≠ case2IOrb b := fun h => F.q2IGraph.ne_of_adj hab (case2IOrb_inj h)
    have hbc_ne : case2IOrb b ≠ case2IOrb c := fun h => F.q2IGraph.ne_of_adj hbc (case2IOrb_inj h)
    have hac_ne : case2IOrb a ≠ case2IOrb c := fun h => F.q2IGraph.ne_of_adj hac (case2IOrb_inj h)
    exact p3Case2_q2_graph_k3_free F hab_ne hbc_ne hac_ne ⟨hab, hbc, hac⟩
  have hmain : Function.Injective F.t2 →
      (∀ C : F.q2IGraph.ConnectedComponent, F.q2ICompVerts C ∈ F.q2ICompSet) ∧
      Disjoint F.q2IPathComps F.q2ICycleComps ∧
      F.q2IPathComps ∪ F.q2ICycleComps = F.q2ICompSet ∧
      (∀ S ∈ F.q2IPathComps, IsPathComp F.q2IGraph S F.i1Sub ∧ (S ∩ F.i1Sub).card = 2) ∧
      (∀ S ∈ F.q2ICycleComps,
        IsCycleComp F.q2IGraph S F.i1Sub ∧ (S ∩ F.i1Sub).card = 0 ∧ 4 ≤ S.card ∧ S.card ≤ 6) ∧
      F.q2IPathComps.card = 6 ∧
      F.q2ICycleComps.card ≤ 1 := by
    intro hinj
    obtain ⟨_, _, _, _, _, _, _, _, _, hdeg_if, hd1_12, _⟩ :=
      case2_injective_t2_i1_i0_structure F hinj
    have hdeg12 : ∀ x : Fin 18,
        (F.q2IGraph.neighborFinset x).card = 1 ∨ (F.q2IGraph.neighborFinset x).card = 2 := by
      intro x; rw [hdeg_if x]; split_ifs <;> simp
    have hEnd : ∀ x : Fin 18, x ∈ F.i1Sub ↔ (F.q2IGraph.neighborFinset x).card = 1 := by
      intro x
      rw [F.mem_i1Sub, hdeg_if x]
      split_ifs with h <;> simp [h]
    have hcard_i1Sub : F.i1Sub.card = 12 := by
      have heq : F.i1Sub = Finset.univ.filter fun x : Fin 18 =>
          (F.q2IGraph.neighborFinset x).card = 1 := by
        ext x; rw [Finset.mem_filter]; exact ⟨fun hx => ⟨Finset.mem_univ _, (hEnd x).mp hx⟩,
          fun ⟨_, h⟩ => (hEnd x).mpr h⟩
      rw [heq, hd1_12]
    exact deg_one_two_comp_counts_18 F.q2IGraph F.i1Sub (Fintype.card_fin 18) hcard_i1Sub
      hdeg12 hEnd hk3free
  refine ⟨hk3free, hmain, ?_⟩
  intro hnocross
  have hinj : Function.Injective F.t2 := (case2_t2_collision_bridge F).2.2.2.2.2.1.mpr hnocross
  obtain ⟨_, _, _, hi1_card, hi0_card, _, _, _, hedge12, _, _, _⟩ :=
    case2_injective_t2_i1_i0_structure F hinj
  obtain ⟨_, _, _, _, _, hpath6, hcyc_le1⟩ := hmain hinj
  exact ⟨hinj, hi1_card, hi0_card, hedge12, hpath6, hcyc_le1⟩

end FrameDefs

end P3Case2InjectiveT2

end Graphs.Conway99
