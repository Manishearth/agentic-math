import Graphs.Conway99.G8915Profile1
import Graphs.Conway99.P2Turan19
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conway-99 `p = 2` `K_{1,3}`-Global Rank-1 `V_+` Spectral Refutation of All `36` `E(0, R) × E(R, R)` `q₂`-Pairs

Formalizes the Wave-28 `K_{1,3}`-global `V_+` spectral refutation
(`moore57/conway99/p2/spectral/certs/k13_global_0r_rr_{1_q10_38,0_q10_36}.json`, `verify_wave28.py`)
in pure integer arithmetic — **zero floating point, zero Cholesky, zero `√2`, zero `native_decide`,
zero `M_{0L}` conditioning, and zero `s12`/`s16` branching**:

1. **Canonical `42`-Orbit Coordinates & `Q`-Matrix (`orbitTable`, `orbitRep`, `orbitSet`,
   `orbitQNat`, `orbitQ`, `IsOrbitQ2`):**
   Indexes the `42` `t`-orbits of `Γ₂(v₀)` in any Conway-99 involution frame `F : InvolutionFrame G t`
   in the exact lexicographic order `(i, j, side)` (`0 ≤ i < j < 7`, `side ∈ {false, true}`), proves
   `orbitQNat_le_two`, `orbitQNat_self_eq_zero`, `orbitQNat_symm`, `isOrbitQ2_iff_orbitQNat_eq_two`,
   and the `q₂`-matching exclusion (`orbitQNat_le_one_of_eq_two`).
2. **Exact `42` Degree & `294` `N(v₀)`-Codegree Linear Equations (`orbitQ_sum_deg`, `orbitQ_sum_cn`):**
   Proves `∑_v Q(u, v) = 12` for all `u : Fin 42` and
   `∑_{w : touch(i, w)} Q(u, w) = if touch(i, u) then 2 else 4` for all `i : Fin 7`, `u : Fin 42`.
3. **Pure-`ℤ` `50`-Dimensional `V_+` Involution-Quotient Rayleigh Inequality
   (`involutionFrame_vplus_rayleigh_int`, `involutionFrame_gamma2_rayleigh_int`):**
   Directly from `conway99_rayleigh_le_three_int` (`Graphs.Conway99.G8915Profile1`), proves the
   exact `50`-coordinate `V_+ = {v₀} ⊕ 7 K₂ ⊕ 42 Γ₂`-orbit Rayleigh bound over `ℤ` (without `√2`)
   and its `Γ₂`-supported specialization
   `2 * ∑_{u < v} Q(u, v) w(u) w(v) ≤ 3 * ∑_u w(u)²` for every `w : Fin 42 → ℤ` with `∑ w = 0`.
4. **Pure-`ℤ` Rank-1 Spectral + LP-Dual Refutation Engine & Both Orbit-Rep Certificates
   (`k13_spectral_dual_refute`, `k13_cert_10_38_valid`, `k13_cert_10_36_valid`,
   `k13_global_no_q2_10_38`, `k13_global_no_q2_10_36`):**
   Collapses both Wave-28 `120`-dps certificates to tiny pure-integer (`D = 1`, `M_lo = 0`,
   `w₀ = 0`, `w₁ = 0`, `y_deg = 0`) rank-1 dual proofs verified by kernel `decide`:
   - `(10, 38)` (`('0R', 'RR', 1)`, `24` pairs): `3 ∑ w² = 3018 < 3082 = LB` (margin `+64`).
   - `(10, 36)` (`('0R', 'RR', 0)`, `12` pairs): `3 ∑ w² = 2406 < 2450 = LB` (margin `+44`).
5. **`Aut(K_{1,3})` Frame Relabeling & All `36 / 36` `E(c, R) × E(R, R)` Exclusions
   (`InvolutionFrame.relabel`, `k13_orbit_decomp_36`, `k13_global_no_q2_all36`,
   `k13_subgraph_no_q2_all36`):**
   Proves that whenever `K_{1,3} ⊆ l23PairGraph F`, **all `36 / 36`** orbit pairs between center–
   remainder spokes `E(c, R)` and remainder–remainder blocks `E(R, R)` satisfy `q₂(u, v) = 0`
   (`orbitQNat F u v ≤ 1`, `¬ IsOrbitQ2 F u v`).
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Canonical `Fin 42` Orbit Coordinates for `Γ₂(v₀)` -/

section OrbitCoords

/-- Canonical lexicographic enumeration of the `42` `Γ₂(v₀)` `t`-orbits `(i, j, side)`
with `0 ≤ i < j < 7` and `side : Bool` (`false` = `sameOrbit`, `true` = `oppOrbit`),
matching Wave 28's `orep = [(2*i, 2*j + side)]` (2-level `6 × 7` dispatch for O(1) kernel depth). -/
def orbitTable (u : Fin 42) : Fin 7 × Fin 7 × Bool :=
  match u.val / 7 with
  | 0 => match u.val % 7 with
    | 0 => (0, 1, false) | 1 => (0, 1, true)  | 2 => (0, 2, false) | 3 => (0, 2, true)
    | 4 => (0, 3, false) | 5 => (0, 3, true)  | _ => (0, 4, false)
  | 1 => match u.val % 7 with
    | 0 => (0, 4, true)  | 1 => (0, 5, false) | 2 => (0, 5, true)  | 3 => (0, 6, false)
    | 4 => (0, 6, true)  | 5 => (1, 2, false) | _ => (1, 2, true)
  | 2 => match u.val % 7 with
    | 0 => (1, 3, false) | 1 => (1, 3, true)  | 2 => (1, 4, false) | 3 => (1, 4, true)
    | 4 => (1, 5, false) | 5 => (1, 5, true)  | _ => (1, 6, false)
  | 3 => match u.val % 7 with
    | 0 => (1, 6, true)  | 1 => (2, 3, false) | 2 => (2, 3, true)  | 3 => (2, 4, false)
    | 4 => (2, 4, true)  | 5 => (2, 5, false) | _ => (2, 5, true)
  | 4 => match u.val % 7 with
    | 0 => (2, 6, false) | 1 => (2, 6, true)  | 2 => (3, 4, false) | 3 => (3, 4, true)
    | 4 => (3, 5, false) | 5 => (3, 5, true)  | _ => (3, 6, false)
  | _ => match u.val % 7 with
    | 0 => (3, 6, true)  | 1 => (4, 5, false) | 2 => (4, 5, true)  | 3 => (4, 6, false)
    | 4 => (4, 6, true)  | 5 => (5, 6, false) | _ => (5, 6, true)

/-- Lower `N(v₀)`-edge index `i` of orbit `u : Fin 42`. -/
def orbitI (u : Fin 42) : Fin 7 := (orbitTable u).1

/-- Upper `N(v₀)`-edge index `j` of orbit `u : Fin 42`. -/
def orbitJ (u : Fin 42) : Fin 7 := (orbitTable u).2.1

/-- Sign parity (`false` = `sameOrbit`, `true` = `oppOrbit`) of orbit `u : Fin 42`. -/
def orbitSide (u : Fin 42) : Bool := (orbitTable u).2.2

/-- Whether orbit `u : Fin 42` attaches to `N(v₀)`-edge `i : Fin 7`. -/
def orbitTouch (i : Fin 7) (u : Fin 42) : Bool :=
  (orbitI u == i) || (orbitJ u == i)

/-- Inverse lookup: given `i < j : Fin 7` and `side : Bool`, returns its canonical `Fin 42` index. -/
def orbitIdx (i j : Fin 7) (s : Bool) : Fin 42 :=
  ⟨(2 * ((i.val * (13 - i.val)) / 2 + (j.val - i.val - 1)) + if s then 1 else 0) % 42,
    Nat.mod_lt _ (by decide)⟩

/-- Unordered orbit index for any distinct `i ≠ j : Fin 7` and `side : Bool`. -/
def orbitIdxUnord (i j : Fin 7) (s : Bool) : Fin 42 :=
  if i < j then orbitIdx i j s else orbitIdx j i s

lemma orbitI_lt_orbitJ (u : Fin 42) : orbitI u < orbitJ u :=
  (by decide : ∀ x : Fin 42, orbitI x < orbitJ x) u

lemma orbitI_ne_orbitJ (u : Fin 42) : orbitI u ≠ orbitJ u :=
  ne_of_lt (orbitI_lt_orbitJ u)

lemma orbitTable_injective : Function.Injective orbitTable := by
  decide

lemma orbitTable_orbitIdx {i j : Fin 7} (hij : i < j) (s : Bool) :
    orbitTable (orbitIdx i j s) = (i, j, s) :=
  (by decide : ∀ a b : Fin 7, ∀ c : Bool, a < b → orbitTable (orbitIdx a b c) = (a, b, c)) i j s hij

lemma orbitIdx_orbitTable (u : Fin 42) :
    orbitIdx (orbitI u) (orbitJ u) (orbitSide u) = u :=
  (by decide : ∀ x : Fin 42, orbitIdx (orbitI x) (orbitJ x) (orbitSide x) = x) u

lemma orbitTouch_iff (i : Fin 7) (u : Fin 42) :
    orbitTouch i u = true ↔ orbitI u = i ∨ orbitJ u = i := by
  simp [orbitTouch, Bool.or_eq_true, beq_iff_eq]

/-- Exact `Aut(K_{1,3})` orbit decomposition of the `36` pairs in `{6..11} × {36..41}`:
`24` pairs share `1` index in `{4, 5, 6}` (`('0R', 'RR', 1)`, rep `(10, 38)`) and
`12` pairs share `0` indices in `{4, 5, 6}` (`('0R', 'RR', 0)`, rep `(10, 36)`). -/
theorem k13_orbit_decomp_36 :
    ((Finset.univ : Finset (Fin 42 × Fin 42)).filter fun p =>
      6 ≤ p.1.val ∧ p.1.val < 12 ∧ 36 ≤ p.2.val).card = 36 ∧
    ((Finset.univ : Finset (Fin 42 × Fin 42)).filter fun p =>
      6 ≤ p.1.val ∧ p.1.val < 12 ∧ 36 ≤ p.2.val ∧
      (orbitJ p.1 = orbitI p.2 ∨ orbitJ p.1 = orbitJ p.2)).card = 24 ∧
    ((Finset.univ : Finset (Fin 42 × Fin 42)).filter fun p =>
      6 ≤ p.1.val ∧ p.1.val < 12 ∧ 36 ≤ p.2.val ∧
      orbitJ p.1 ≠ orbitI p.2 ∧ orbitJ p.1 ≠ orbitJ p.2).card = 12 := by
  let emb : Fin 6 × Fin 6 → Fin 42 × Fin 42 := fun q =>
    (⟨6 + q.1.val, by omega⟩, ⟨36 + q.2.val, by omega⟩)
  have hbij : ∀ (P : Fin 42 × Fin 42 → Prop) [DecidablePred P],
      ((Finset.univ : Finset (Fin 42 × Fin 42)).filter fun p =>
        6 ≤ p.1.val ∧ p.1.val < 12 ∧ 36 ≤ p.2.val ∧ P p).card =
      ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun q => P (emb q)).card := by
    intro P _
    refine Finset.card_bij
      (fun p hp => (⟨p.1.val - 6, by have := (Finset.mem_filter.mp hp).2; omega⟩,
                    ⟨p.2.val - 36, by have := (Finset.mem_filter.mp hp).2; omega⟩))
      ?_ ?_ ?_
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq : emb (⟨p.1.val - 6, by omega⟩, ⟨p.2.val - 36, by omega⟩) = p := by
        rcases p with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        dsimp only at h
        ext <;> dsimp [emb] <;> omega
      rw [heq]; exact h.2.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      rcases p₁ with ⟨⟨u₁, _⟩, ⟨v₁, _⟩⟩
      rcases p₂ with ⟨⟨u₂, _⟩, ⟨v₂, _⟩⟩
      have h1' := congrArg (fun q : Fin 6 × Fin 6 => q.1.val) heq
      have h2' := congrArg (fun q : Fin 6 × Fin 6 => q.2.val) heq
      dsimp at h1' h2' h1 h2
      ext <;> dsimp <;> omega
    · intro q hq
      have hP := (Finset.mem_filter.mp hq).2
      refine ⟨emb q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, hP⟩, ?_⟩
      · dsimp [emb]; omega
      · dsimp [emb]; omega
      · dsimp [emb]; omega
      · rcases q with ⟨⟨a, _⟩, ⟨b, _⟩⟩; ext <;> dsimp [emb] <;> omega
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hbij (fun _ => True)
    have hEq : ((Finset.univ : Finset (Fin 42 × Fin 42)).filter fun p =>
        6 ≤ p.1.val ∧ p.1.val < 12 ∧ 36 ≤ p.2.val) =
      ((Finset.univ : Finset (Fin 42 × Fin 42)).filter fun p =>
        6 ≤ p.1.val ∧ p.1.val < 12 ∧ 36 ≤ p.2.val ∧ True) := by
      ext p; simp
    rw [hEq, h0]; decide
  · rw [hbij (fun p => orbitJ p.1 = orbitI p.2 ∨ orbitJ p.1 = orbitJ p.2)]; decide
  · rw [hbij (fun p => orbitJ p.1 ≠ orbitI p.2 ∧ orbitJ p.1 ≠ orbitJ p.2)]; decide

end OrbitCoords

/-! ### Section 2: `Γ₂(v₀)` Orbits, `Q`-Matrix, and Linear Equations on `InvolutionFrame G t` -/

section OrbitQTheory

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- Canonical representative vertex `zVert F i false j side` of orbit `u : Fin 42`. -/
noncomputable def orbitRep (F : InvolutionFrame G t) (u : Fin 42) : V :=
  zVert F (orbitI u) false (orbitJ u) (orbitSide u)

/-- Both vertices of orbit `u : Fin 42`, indexed by `b : Bool`:
`false ↦ orbitRep F u`, `true ↦ t (orbitRep F u)`. -/
noncomputable def orbitVert (F : InvolutionFrame G t) (u : Fin 42) (b : Bool) : V :=
  if b then t (orbitRep F u) else orbitRep F u

/-- The `2`-element `t`-orbit set `{orbitRep F u, t (orbitRep F u)}` inside `Γ₂(v₀)`. -/
noncomputable def orbitSet (F : InvolutionFrame G t) (u : Fin 42) : Finset V :=
  {orbitRep F u, t (orbitRep F u)}

/-- Coordinate-free `2`-element `t`-orbit on unordered pair `{i, j}` with parity `side`. -/
noncomputable def orbitSetPair (F : InvolutionFrame G t) (i j : Fin 7) (side : Bool) : Finset V :=
  if side then oppOrbit F i j else sameOrbit F i j

/-- Exact count `Q(u, v) ∈ {0, 1, 2}` of neighbors of `orbitRep F u` inside `orbitSet F v`. -/
noncomputable def orbitQNat (F : InvolutionFrame G t) (u v : Fin 42) : ℕ :=
  (G.neighborFinset (orbitRep F u) ∩ orbitSet F v).card

/-- Integer-valued orbit adjacency matrix entry `Q(u, v) : ℤ`. -/
noncomputable def orbitQ (F : InvolutionFrame G t) (u v : Fin 42) : ℤ :=
  (orbitQNat F u v : ℤ)

/-- Predicate `q₂(u, v) = 1`: `orbitSet F u` and `orbitSet F v` form a `C₄` (`q₂(rep u) = orbit v`). -/
def IsOrbitQ2 (F : InvolutionFrame G t) (u v : Fin 42) : Prop :=
  q2 G t (orbitRep F u) = orbitSet F v

lemma orbitRep_mem_gamma2 (F : InvolutionFrame G t) (u : Fin 42) :
    orbitRep F u ∈ gamma2 G F.v₀ :=
  zVert_mem_gamma2 F (orbitI_ne_orbitJ u) false (orbitSide u)

lemma orbitVert_eq_zVert (F : InvolutionFrame G t) (u : Fin 42) (b : Bool) :
    orbitVert F u b = zVert F (orbitI u) b (orbitJ u) (xor b (orbitSide u)) := by
  cases b
  · simp [orbitVert, orbitRep]
  · simp only [orbitVert, orbitRep, ↓reduceIte, Bool.true_xor]
    exact zVert_t_apply F (orbitI_ne_orbitJ u) false (orbitSide u)

lemma orbitVert_t_apply (F : InvolutionFrame G t) (u : Fin 42) (b : Bool) :
    t (orbitVert F u b) = orbitVert F u (!b) := by
  cases b <;> simp [orbitVert, F.ht2]

lemma orbitVert_mem_gamma2 (F : InvolutionFrame G t) (u : Fin 42) (b : Bool) :
    orbitVert F u b ∈ gamma2 G F.v₀ := by
  rw [orbitVert_eq_zVert]
  exact zVert_mem_gamma2 F (orbitI_ne_orbitJ u) b (xor b (orbitSide u))

lemma orbitVert_injective (F : InvolutionFrame G t) :
    Function.Injective (Function.uncurry (orbitVert F)) := by
  rintro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ h
  dsimp [Function.uncurry] at h
  rw [orbitVert_eq_zVert, orbitVert_eq_zVert,
    zVert_eq_iff F (orbitI_ne_orbitJ u₁) (orbitI_ne_orbitJ u₂)] at h
  rcases h with ⟨⟨hi, hb⟩, ⟨hj, hs⟩⟩ | ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
  · subst hb
    have hs' : orbitSide u₁ = orbitSide u₂ := by
      cases b₁ <;> simpa using hs
    have htab : orbitTable u₁ = orbitTable u₂ :=
      Prod.ext hi (Prod.ext hj hs')
    exact Prod.ext (orbitTable_injective htab) rfl
  · exfalso
    have hlt1 := orbitI_lt_orbitJ u₁
    have hlt2 := orbitI_lt_orbitJ u₂
    rw [h1, h2] at hlt1
    exact lt_asymm hlt1 hlt2

lemma orbitRep_ne_t (F : InvolutionFrame G t) (u : Fin 42) :
    orbitRep F u ≠ t (orbitRep F u) := by
  intro h
  have h' : Function.uncurry (orbitVert F) (u, false) = Function.uncurry (orbitVert F) (u, true) := h
  have hEq := orbitVert_injective F h'
  simp at hEq

lemma orbitRep_nadj_t (F : InvolutionFrame G t) (u : Fin 42) :
    ¬ G.Adj (orbitRep F u) (t (orbitRep F u)) :=
  zVert_nadj_t F (orbitI_ne_orbitJ u) false (orbitSide u)

lemma orbitSet_card (F : InvolutionFrame G t) (u : Fin 42) :
    (orbitSet F u).card = 2 :=
  Finset.card_pair (orbitRep_ne_t F u)

lemma orbitSet_eq_orbitSetPair (F : InvolutionFrame G t) (u : Fin 42) :
    orbitSet F u = orbitSetPair F (orbitI u) (orbitJ u) (orbitSide u) := by
  dsimp only [orbitSet, orbitSetPair, orbitRep]
  rw [zVert_t_apply F (orbitI_ne_orbitJ u) false (orbitSide u)]
  cases orbitSide u <;> simp [sameOrbit, oppOrbit]

lemma orbitSetPair_comm (F : InvolutionFrame G t) {i j : Fin 7} (hij : i ≠ j) (s : Bool) :
    orbitSetPair F i j s = orbitSetPair F j i s := by
  cases s
  · simp only [orbitSetPair, Bool.false_eq_true, ↓reduceIte, sameOrbit]
    rw [zVert_comm F hij false false, zVert_comm F hij true true]
  · simp only [orbitSetPair, ↓reduceIte, oppOrbit]
    rw [zVert_comm F hij false true, zVert_comm F hij true false, Finset.pair_comm]

lemma mem_orbitSet_iff (F : InvolutionFrame G t) (u : Fin 42) (w : V) :
    w ∈ orbitSet F u ↔ ∃ b : Bool, w = orbitVert F u b := by
  simp only [orbitSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨b, rfl⟩
    cases b <;> simp [orbitVert]

lemma orbitSet_pairwiseDisjoint (F : InvolutionFrame G t) :
    ((Finset.univ : Finset (Fin 42)) : Set (Fin 42)).PairwiseDisjoint (orbitSet F) := by
  intro u₁ _ u₂ _ hne
  change Disjoint (orbitSet F u₁) (orbitSet F u₂)
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨b₁, rfl⟩ := (mem_orbitSet_iff F u₁ w).mp hw₁
  obtain ⟨b₂, heq⟩ := (mem_orbitSet_iff F u₂ _).mp hw₂
  exact hne (Prod.mk.inj (orbitVert_injective F (show Function.uncurry (orbitVert F) (u₁, b₁) =
    Function.uncurry (orbitVert F) (u₂, b₂) from heq))).1

lemma gamma2_eq_biUnion_orbitSet (F : InvolutionFrame G t) :
    gamma2 G F.v₀ = (Finset.univ : Finset (Fin 42)).biUnion (orbitSet F) := by
  ext w
  rw [mem_gamma2_iff_soBlock, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, j, hij, hw⟩
    obtain ⟨sa, sb, rfl⟩ := (mem_soBlock_iff F i j w).mp hw
    let s : Bool := xor sa sb
    let u : Fin 42 := orbitIdx i j s
    have htab : orbitTable u = (i, j, s) := orbitTable_orbitIdx hij s
    have hi : orbitI u = i := congrArg Prod.fst htab
    have hj : orbitJ u = j := congrArg (fun p => p.2.1) htab
    have hs : orbitSide u = s := congrArg (fun p => p.2.2) htab
    refine ⟨u, Finset.mem_univ _, (mem_orbitSet_iff F u _).mpr ⟨sa, ?_⟩⟩
    rw [orbitVert_eq_zVert, hi, hj, hs]
    have hxor : xor sa s = sb := by cases sa <;> cases sb <;> rfl
    rw [hxor]
  · rintro ⟨u, _, hw⟩
    obtain ⟨b, rfl⟩ := (mem_orbitSet_iff F u w).mp hw
    exact ⟨orbitI u, orbitJ u, orbitI_lt_orbitJ u,
      (mem_soBlock_iff F _ _ _).mpr ⟨b, xor b (orbitSide u), orbitVert_eq_zVert F u b⟩⟩

lemma orbitSet_t_mem (F : InvolutionFrame G t) (u : Fin 42) {w : V} :
    t w ∈ orbitSet F u ↔ w ∈ orbitSet F u := by
  simp only [orbitSet, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · right; rw [← F.ht2 w, h]
    · left; exact t.injective h
  · rintro (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl (F.ht2 _)

lemma orbitQNat_t_rep (F : InvolutionFrame G t) (u v : Fin 42) :
    (G.neighborFinset (t (orbitRep F u)) ∩ orbitSet F v).card = orbitQNat F u v := by
  dsimp only [orbitQNat]
  refine Finset.card_bij (fun w _ => t w) ?_ (fun _ _ _ _ h => t.injective h) ?_
  · intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hadj, hv⟩
    refine Finset.mem_inter.mpr ⟨?_, (orbitSet_t_mem F v).mpr hv⟩
    rw [SimpleGraph.mem_neighborFinset] at hadj ⊢
    have h' := t.map_rel_iff.mpr hadj
    rwa [F.ht2] at h'
  · intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hadj, hv⟩
    refine ⟨t w, Finset.mem_inter.mpr ⟨?_, (orbitSet_t_mem F v).mpr hv⟩, F.ht2 w⟩
    rw [SimpleGraph.mem_neighborFinset] at hadj ⊢
    exact t.map_rel_iff.mpr hadj

lemma orbitQNat_le_two (F : InvolutionFrame G t) (u v : Fin 42) :
    orbitQNat F u v ≤ 2 :=
  (Finset.card_le_card Finset.inter_subset_right).trans_eq (orbitSet_card F v)

lemma orbitQNat_self_eq_zero (F : InvolutionFrame G t) (u : Fin 42) :
    orbitQNat F u u = 0 := by
  rw [orbitQNat, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rcases Finset.mem_inter.mp hw with ⟨hadj, hu⟩
  rw [SimpleGraph.mem_neighborFinset] at hadj
  simp only [orbitSet, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact G.loopless.irrefl _ hadj
  · exact orbitRep_nadj_t F u hadj

lemma orbitQ_self_eq_zero (F : InvolutionFrame G t) (u : Fin 42) :
    orbitQ F u u = 0 := by
  simp [orbitQ, orbitQNat_self_eq_zero]

lemma orbitQNat_symm (F : InvolutionFrame G t) (u v : Fin 42) :
    orbitQNat F u v = orbitQNat F v u := by
  have hsum : ∀ a b : Fin 42,
      ∑ x ∈ orbitSet F a, (G.neighborFinset x ∩ orbitSet F b).card = 2 * orbitQNat F a b := by
    intro a b
    rw [show orbitSet F a = {orbitRep F a, t (orbitRep F a)} from rfl,
      Finset.sum_pair (orbitRep_ne_t F a), orbitQNat_t_rep F a b]
    dsimp only [orbitQNat]; omega
  have hcomm : ∑ x ∈ orbitSet F u, (G.neighborFinset x ∩ orbitSet F v).card =
      ∑ y ∈ orbitSet F v, (G.neighborFinset y ∩ orbitSet F u).card := by
    simp_rw [Finset.card_eq_sum_ones]
    have hL : ∀ A B : Finset V,
        ∑ a ∈ A, ∑ _b ∈ G.neighborFinset a ∩ B, (1 : ℕ) =
          ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := fun A B => by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_filter]; congr 1; ext b; simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [hL, hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    simp [G.adj_comm]
  rw [hsum u v, hsum v u] at hcomm
  omega

lemma orbitQ_symm (F : InvolutionFrame G t) (u v : Fin 42) :
    orbitQ F u v = orbitQ F v u := by
  simp [orbitQ, orbitQNat_symm]

/-- `IsOrbitQ2 F u v` (`q₂(orbitRep F u) = orbitSet F v`) holds iff `orbitQNat F u v = 2`. -/
theorem isOrbitQ2_iff_orbitQNat_eq_two (F : InvolutionFrame G t) (u v : Fin 42) :
    IsOrbitQ2 F u v ↔ orbitQNat F u v = 2 := by
  constructor
  · intro hq
    have hsub : orbitSet F v ⊆ G.neighborFinset (orbitRep F u) := by
      intro w hw
      rw [← hq] at hw
      exact (Finset.mem_inter.mp hw).1
    rw [orbitQNat, Finset.inter_eq_right.mpr hsub, orbitSet_card]
  · intro h2
    dsimp only [orbitQNat] at h2
    have hsub : orbitSet F v ⊆ G.neighborFinset (orbitRep F u) := by
      have heq : G.neighborFinset (orbitRep F u) ∩ orbitSet F v = orbitSet F v :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [orbitSet_card]; omega)
      intro w hw; rw [← heq] at hw; exact (Finset.mem_inter.mp hw).1
    have hsub_q2 : orbitSet F v ⊆ q2 G t (orbitRep F u) := by
      intro w hw
      refine Finset.mem_inter.mpr ⟨hsub hw, ?_⟩
      rw [SimpleGraph.mem_neighborFinset]
      have htw : t w ∈ orbitSet F v := (orbitSet_t_mem F v).mpr hw
      have hadj : G.Adj (orbitRep F u) (t w) :=
        (SimpleGraph.mem_neighborFinset G _ _).mp (hsub htw)
      have h' := t.map_rel_iff.mpr hadj
      rwa [F.ht2] at h'
    have hq2_card : (q2 G t (orbitRep F u)).card = 2 :=
      F.hG.srg.nonadj_common (orbitRep_ne_t F u) (orbitRep_nadj_t F u)
    exact (Finset.eq_of_subset_of_card_le hsub_q2 (by rw [hq2_card, orbitSet_card])).symm

lemma isOrbitQ2_symm (F : InvolutionFrame G t) {u v : Fin 42} (h : IsOrbitQ2 F u v) :
    IsOrbitQ2 F v u := by
  rw [isOrbitQ2_iff_orbitQNat_eq_two, orbitQNat_symm]
  exact (isOrbitQ2_iff_orbitQNat_eq_two F u v).mp h

/-- Matching exclusion: if `Q(u, u') = 2` (i.e. `q₂(u) = u'`), then `Q(u, v) ≤ 1` for all `v ≠ u'`. -/
lemma orbitQNat_le_one_of_eq_two (F : InvolutionFrame G t) {u u' v : Fin 42}
    (hq : orbitQNat F u u' = 2) (hne : v ≠ u') :
    orbitQNat F u v ≤ 1 := by
  have hle := orbitQNat_le_two F u v
  by_contra hgt
  have h2 : orbitQNat F u v = 2 := by omega
  have heq : orbitSet F v = orbitSet F u' := by
    rw [← (isOrbitQ2_iff_orbitQNat_eq_two F u v).mpr h2,
        ← (isOrbitQ2_iff_orbitQNat_eq_two F u u').mpr hq]
  have hdisj : Disjoint (orbitSet F v) (orbitSet F u') :=
    orbitSet_pairwiseDisjoint F (Finset.mem_coe.mpr (Finset.mem_univ v))
      (Finset.mem_coe.mpr (Finset.mem_univ u')) hne
  rw [heq] at hdisj
  exact Finset.disjoint_left.mp hdisj
    (by simp [orbitSet] : orbitRep F u' ∈ orbitSet F u') (by simp [orbitSet])

/-- Exact `42` degree equations on `orbitQ`: `∑_{v : Fin 42} Q(u, v) = 12`. -/
theorem orbitQ_sum_deg (F : InvolutionFrame G t) (u : Fin 42) :
    ∑ v : Fin 42, orbitQ F u v = 12 := by
  have hnat : ∑ v : Fin 42, orbitQNat F u v = 12 := by
    have hdisj : ((Finset.univ : Finset (Fin 42)) : Set (Fin 42)).PairwiseDisjoint
        (fun v => G.neighborFinset (orbitRep F u) ∩ orbitSet F v) := by
      intro a _ b _ hab
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        (orbitSet_pairwiseDisjoint F (Finset.mem_coe.mpr (Finset.mem_univ a))
          (Finset.mem_coe.mpr (Finset.mem_univ b)) hab)
    have hunion : (Finset.univ : Finset (Fin 42)).biUnion
        (fun v => G.neighborFinset (orbitRep F u) ∩ orbitSet F v) =
        G.neighborFinset (orbitRep F u) ∩ gamma2 G F.v₀ := by
      rw [gamma2_eq_biUnion_orbitSet, Finset.inter_biUnion]
    dsimp only [orbitQNat]
    rw [← Finset.card_biUnion hdisj, hunion]
    exact zVert_deg_gamma2 F (orbitRep_mem_gamma2 F u)
  have hcast : ∑ v : Fin 42, (orbitQNat F u v : ℤ) = (12 : ℕ) := by
    rw [← Nat.cast_sum, hnat]
  simpa [orbitQ] using hcast

/-- Exact `294` `N(v₀)`-codegree equations on `orbitQ`:
for every `i : Fin 7` and `u : Fin 42`,
`∑_{w : orbitTouch i w} Q(u, w) = if orbitTouch i u then 2 else 4`. -/
theorem orbitQ_sum_cn (F : InvolutionFrame G t) (i : Fin 7) (u : Fin 42) :
    (∑ w : Fin 42, if orbitTouch i w then orbitQ F u w else 0) =
      if orbitTouch i u then 2 else 4 := by
  set x := orbitRep F u
  have hx_g2 : x ∈ gamma2 G F.v₀ := orbitRep_mem_gamma2 F u
  have hx_ne_v0 : x ≠ F.v₀ ∧ ¬ G.Adj F.v₀ x := by
    have hm := hx_g2
    simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset, true_and] at hm
    push Not at hm; exact hm
  -- Partition `T_i = ⋃_{w : touch i w} orbitSet F w` into `N(e_{i,0}) ∩ Γ₂` and `N(e_{i,1}) ∩ Γ₂`
  let A₀ : Finset V := G.neighborFinset (F.edge i false) ∩ gamma2 G F.v₀
  let A₁ : Finset V := G.neighborFinset (F.edge i true) ∩ gamma2 G F.v₀
  have hdisjA : Disjoint A₀ A₁ := by
    rw [Finset.disjoint_left]
    intro y hy0 hy1
    rcases Finset.mem_inter.mp hy0 with ⟨ha0, hg2⟩
    rcases Finset.mem_inter.mp hy1 with ⟨ha1, _⟩
    have hadj01 : G.Adj (F.edge i false) (F.edge i true) := F.edge_adj_edge_same i false
    have hv0_in : F.v₀ ∈ G.neighborFinset (F.edge i false) ∩ G.neighborFinset (F.edge i true) :=
      Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (F.edge_adj i false).symm,
         (SimpleGraph.mem_neighborFinset G _ _).mpr (F.edge_adj i true).symm⟩
    have hy_in : y ∈ G.neighborFinset (F.edge i false) ∩ G.neighborFinset (F.edge i true) :=
      Finset.mem_inter.mpr ⟨ha0, ha1⟩
    have hy_eq : y = F.v₀ :=
      Finset.card_le_one.mp (by rw [F.hG.srg.adj_common hadj01]) y hy_in F.v₀ hv0_in
    simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset, true_and] at hg2
    exact hg2 (Or.inl hy_eq)
  have hTi_eq :
      (Finset.univ.filter fun w : Fin 42 => orbitTouch i w = true).biUnion (orbitSet F) =
        A₀ ∪ A₁ := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, A₀, A₁, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨w, htw, hyw⟩
      obtain ⟨b, rfl⟩ := (mem_orbitSet_iff F w y).mp hyw
      have hg2 : orbitVert F w b ∈ gamma2 G F.v₀ := orbitVert_mem_gamma2 F w b
      rw [orbitTouch_iff] at htw
      rcases htw with hwi | hwj
      · cases b
        · left; refine ⟨?_, hg2⟩
          rw [orbitVert_eq_zVert, zVert_adj_edge_iff F (orbitI_ne_orbitJ w)]
          exact Or.inl ⟨hwi.symm, rfl⟩
        · right; refine ⟨?_, hg2⟩
          rw [orbitVert_eq_zVert, zVert_adj_edge_iff F (orbitI_ne_orbitJ w)]
          exact Or.inl ⟨hwi.symm, rfl⟩
      · cases hsb : xor b (orbitSide w)
        · left; refine ⟨?_, hg2⟩
          rw [orbitVert_eq_zVert, hsb, zVert_adj_edge_iff F (orbitI_ne_orbitJ w)]
          exact Or.inr ⟨hwj.symm, rfl⟩
        · right; refine ⟨?_, hg2⟩
          rw [orbitVert_eq_zVert, hsb, zVert_adj_edge_iff F (orbitI_ne_orbitJ w)]
          exact Or.inr ⟨hwj.symm, rfl⟩
    · rintro (⟨hadj, hg2⟩ | ⟨hadj, hg2⟩)
      all_goals
        rw [gamma2_eq_biUnion_orbitSet, Finset.mem_biUnion] at hg2
        obtain ⟨w, _, hyw⟩ := hg2
        obtain ⟨b, rfl⟩ := (mem_orbitSet_iff F w y).mp hyw
        rw [orbitVert_eq_zVert, zVert_adj_edge_iff F (orbitI_ne_orbitJ w)] at hadj
        refine ⟨w, (orbitTouch_iff i w).mpr ?_, (mem_orbitSet_iff F w _).mpr ⟨b, rfl⟩⟩
        rcases hadj with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
  -- Helper: count common neighbors of `x` and `F.edge i s` inside `Γ₂(v₀)`
  have hcn_gamma2 : ∀ s : Bool,
      (G.neighborFinset x ∩ (G.neighborFinset (F.edge i s) ∩ gamma2 G F.v₀)).card =
        if G.Adj (F.edge i s) x then 1
        else if G.Adj (F.edge i (!s)) x then 1
        else 2 := by
    intro s
    have hne_xs : x ≠ F.edge i s := fun h => hx_ne_v0.2 (h ▸ F.edge_adj i s)
    have hcompl_inter :
        (G.neighborFinset x ∩ G.neighborFinset (F.edge i s)) \
          (G.neighborFinset x ∩ (G.neighborFinset (F.edge i s) ∩ gamma2 G F.v₀)) =
        if G.Adj (F.edge i (!s)) x then {F.edge i (!s)} else ∅ := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset, not_and]
      constructor
      · rintro ⟨⟨hxy, hsy⟩, hnotg2⟩
        have hy_notg2 : y ∉ gamma2 G F.v₀ := fun hg2 => hnotg2 hxy hsy hg2
        have hy_v0_or_N0 : y = F.v₀ ∨ y ∈ G.neighborFinset F.v₀ := by
          simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            true_and, not_not] at hy_notg2
          exact hy_notg2
        rcases hy_v0_or_N0 with rfl | hyN0
        · exact absurd hxy.symm hx_ne_v0.2
        · rw [F.neighborFinset_v0_eq, Finset.mem_image] at hyN0
          obtain ⟨⟨k, sk⟩, _, hk⟩ := hyN0
          dsimp only [Function.uncurry] at hk
          subst hk
          have hki : k = i := by
            by_contra hne
            exact F.edge_not_adj_of_ne hne sk s hsy.symm
          subst hki
          have hsk : sk = !s := by
            by_contra hne
            have hEq : sk = s := by cases sk <;> cases s <;> first | rfl | exact (hne rfl).elim
            subst hEq
            exact G.loopless.irrefl _ hsy
          subst hsk
          simp [hxy.symm]
      · intro hy
        split_ifs at hy with h_adj_opp
        · rw [Finset.mem_singleton] at hy; subst hy
          refine ⟨⟨h_adj_opp.symm, F.edge_adj_edge_same i s⟩, fun _ _ hg2 => ?_⟩
          simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            SimpleGraph.mem_neighborFinset, true_and] at hg2
          exact hg2 (Or.inr (F.edge_adj i (!s)))
        · exact (Finset.notMem_empty y hy).elim
    have hsub : G.neighborFinset x ∩ (G.neighborFinset (F.edge i s) ∩ gamma2 G F.v₀) ⊆
        G.neighborFinset x ∩ G.neighborFinset (F.edge i s) :=
      Finset.inter_subset_inter_left Finset.inter_subset_left
    have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub
    rw [hcompl_inter] at hcard_sdiff
    by_cases hadj_s : G.Adj (F.edge i s) x
    · have hnot_opp : ¬ G.Adj (F.edge i (!s)) x := by
        intro hopp
        have hv0_in : F.v₀ ∈ G.neighborFinset (F.edge i s) ∩ G.neighborFinset (F.edge i (!s)) :=
          Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (F.edge_adj i s).symm,
             (SimpleGraph.mem_neighborFinset G _ _).mpr (F.edge_adj i (!s)).symm⟩
        have hx_in : x ∈ G.neighborFinset (F.edge i s) ∩ G.neighborFinset (F.edge i (!s)) :=
          Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj_s,
             (SimpleGraph.mem_neighborFinset G _ _).mpr hopp⟩
        exact hx_ne_v0.1 (Finset.card_le_one.mp
          (by rw [F.hG.srg.adj_common (F.edge_adj_edge_same i s)]) x hx_in F.v₀ hv0_in)
      simp only [hadj_s, hnot_opp, ↓reduceIte, Finset.card_empty, zero_add] at hcard_sdiff ⊢
      rw [hcard_sdiff, F.hG.srg.adj_common hadj_s.symm]
    · by_cases hadj_opp : G.Adj (F.edge i (!s)) x
      · simp only [hadj_s, hadj_opp, ↓reduceIte, Finset.card_singleton] at hcard_sdiff ⊢
        have h2 := F.hG.srg.nonadj_common hne_xs (fun h => hadj_s h.symm)
        omega
      · simp only [hadj_s, hadj_opp, ↓reduceIte, Finset.card_empty, zero_add] at hcard_sdiff ⊢
        rw [hcard_sdiff, F.hG.srg.nonadj_common hne_xs (fun h => hadj_s h.symm)]
  -- Sum over `w` touching `i` equals `|N(x) ∩ A₀| + |N(x) ∩ A₁|`
  have hsum_nat :
      (∑ w ∈ Finset.univ.filter fun w : Fin 42 => orbitTouch i w = true, orbitQNat F u w) =
        (G.neighborFinset x ∩ A₀).card + (G.neighborFinset x ∩ A₁).card := by
    have hdisj_w :
        ((Finset.univ.filter fun w : Fin 42 => orbitTouch i w = true) : Set (Fin 42)).PairwiseDisjoint
          (fun w => G.neighborFinset x ∩ orbitSet F w) := by
      intro a _ b _ hab
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        (orbitSet_pairwiseDisjoint F (Finset.mem_coe.mpr (Finset.mem_univ a))
          (Finset.mem_coe.mpr (Finset.mem_univ b)) hab)
    dsimp only [orbitQNat]
    rw [← Finset.card_biUnion hdisj_w, ← Finset.inter_biUnion, hTi_eq,
      Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint
        (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisjA)]
  have hsum_val :
      (G.neighborFinset x ∩ A₀).card + (G.neighborFinset x ∩ A₁).card =
        if orbitTouch i u then 2 else 4 := by
    dsimp only [A₀, A₁]
    rw [hcn_gamma2 false, hcn_gamma2 true]
    simp only [Bool.not_false, Bool.not_true]
    have ha0 : G.Adj (F.edge i false) x ↔ i = orbitI u ∨ (i = orbitJ u ∧ orbitSide u = false) := by
      dsimp only [x, orbitRep]
      rw [zVert_adj_edge_iff F (orbitI_ne_orbitJ u)]
      simp only [and_true]
      exact ⟨fun h => h.imp id (fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩),
        fun h => h.imp id (fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩)⟩
    have ha1 : G.Adj (F.edge i true) x ↔ i = orbitJ u ∧ orbitSide u = true := by
      dsimp only [x, orbitRep]
      rw [zVert_adj_edge_iff F (orbitI_ne_orbitJ u)]
      simp only [Bool.true_eq_false, and_false, false_or]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
    by_cases ht : orbitTouch i u = true
    · simp only [ht, ↓reduceIte]
      rw [orbitTouch_iff] at ht
      rcases ht with hi | hj
      · have h0 : G.Adj (F.edge i false) x := ha0.mpr (Or.inl hi.symm)
        have h1 : ¬ G.Adj (F.edge i true) x := by
          rw [ha1]; rintro ⟨hjeq, _⟩; exact orbitI_ne_orbitJ u (hi.trans hjeq)
        simp [h0, h1]
      · cases hs : orbitSide u
        · have h0 : G.Adj (F.edge i false) x := ha0.mpr (Or.inr ⟨hj.symm, hs⟩)
          have h1 : ¬ G.Adj (F.edge i true) x := by rw [ha1]; simp [hs]
          simp [h0, h1]
        · have h1 : G.Adj (F.edge i true) x := ha1.mpr ⟨hj.symm, hs⟩
          have h0 : ¬ G.Adj (F.edge i false) x := by
            rw [ha0]; rintro (hieq | ⟨_, hsf⟩)
            · exact orbitI_ne_orbitJ u (hieq.symm.trans hj.symm)
            · simp [hs] at hsf
          simp [h0, h1]
    · have htf : orbitTouch i u = false := Bool.eq_false_iff.mpr ht
      simp only [htf, Bool.false_eq_true, ↓reduceIte]
      have hneI : i ≠ orbitI u := fun h => ht ((orbitTouch_iff i u).mpr (Or.inl h.symm))
      have hneJ : i ≠ orbitJ u := fun h => ht ((orbitTouch_iff i u).mpr (Or.inr h.symm))
      have h0 : ¬ G.Adj (F.edge i false) x := by rw [ha0]; simp [hneI, hneJ]
      have h1 : ¬ G.Adj (F.edge i true) x := by rw [ha1]; simp [hneJ]
      simp [h0, h1]
  have hfilter :
      (∑ w : Fin 42, if orbitTouch i w = true then orbitQ F u w else 0) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin 42 => orbitTouch i w = true), orbitQ F u w := by
    rw [Finset.sum_filter]
  rw [hfilter]
  dsimp only [orbitQ]
  rw [← Nat.cast_sum, hsum_nat, hsum_val]
  cases orbitTouch i u <;> simp

end OrbitQTheory

/-! ### Section 3: Pure-`ℤ` `50`-Dimensional `V_+` Involution-Quotient Rayleigh Inequality -/

section VPlusRayleigh

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- Helper: for any symmetric zero-diagonal `g : Fin 42 → Fin 42 → ℤ`,
`2 * ∑_{u < v} g u v = ∑_u ∑_v g u v`. -/
private lemma two_mul_sum_lt_eq (g : Fin 42 → Fin 42 → ℤ)
    (hdiag : ∀ u : Fin 42, g u u = 0)
    (hsymm : ∀ u v : Fin 42, g u v = g v u) :
    2 * (∑ u : Fin 42, ∑ v : Fin 42, if u < v then g u v else 0) =
      ∑ u : Fin 42, ∑ v : Fin 42, g u v := by
  have hsplit : ∀ u v : Fin 42,
      g u v = (if u < v then g u v else 0) + (if v < u then g u v else 0) := by
    intro u v
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · have hnot : ¬ v < u := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hnot]
    · simp [hdiag u]
    · have hnot : ¬ u < v := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hnot]
  have hgt_eq : (∑ u : Fin 42, ∑ v : Fin 42, if v < u then g u v else 0) =
      ∑ u : Fin 42, ∑ v : Fin 42, if u < v then g u v else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp [hsymm]
  calc
    2 * (∑ u : Fin 42, ∑ v : Fin 42, if u < v then g u v else 0)
        = (∑ u : Fin 42, ∑ v : Fin 42, if u < v then g u v else 0) +
          (∑ u : Fin 42, ∑ v : Fin 42, if v < u then g u v else 0) := by rw [hgt_eq]; ring
    _ = ∑ u : Fin 42, ∑ v : Fin 42,
          ((if u < v then g u v else 0) + (if v < u then g u v else 0)) := by
        simp_rw [← Finset.sum_add_distrib]
    _ = ∑ u : Fin 42, ∑ v : Fin 42, g u v := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => (hsplit u v).symm

/-- **Pure-`ℤ` `50`-Dimensional `V_+` Involution-Quotient Rayleigh Inequality:**
For ANY Conway-99 graph `G` with involution frame `F : InvolutionFrame G t` and ANY integer
`t`-invariant test vector `(w₀, w₁, w₂) ∈ ℤ × ℤ⁷ × ℤ⁴²` orthogonal to `1`
(`w₀ + 2 ∑ w₁ + 2 ∑ w₂ = 0`), directly from `conway99_rayleigh_le_three_int` (zero `√2`, zero FP):
```
4 w₀ (∑ w₁) + 2 ∑ w₁² + 4 ∑_u w₂(u) (w₁(i_u) + w₁(j_u)) + 4 ∑_{u < v} Q(u,v) w₂(u) w₂(v)
  ≤ 3 (w₀² + 2 ∑ w₁² + 2 ∑ w₂²).
``` -/
theorem involutionFrame_vplus_rayleigh_int (F : InvolutionFrame G t)
    (w₀ : ℤ) (w₁ : Fin 7 → ℤ) (w₂ : Fin 42 → ℤ)
    (hsum : w₀ + 2 * (∑ i : Fin 7, w₁ i) + 2 * (∑ u : Fin 42, w₂ u) = 0) :
    4 * w₀ * (∑ i : Fin 7, w₁ i) +
      2 * (∑ i : Fin 7, w₁ i * w₁ i) +
      4 * (∑ u : Fin 42, w₂ u * (w₁ (orbitI u) + w₁ (orbitJ u))) +
      4 * (∑ u : Fin 42, ∑ v : Fin 42, if u < v then orbitQ F u v * (w₂ u * w₂ v) else 0) ≤
    3 * (w₀ * w₀ + 2 * (∑ i : Fin 7, w₁ i * w₁ i) + 2 * (∑ u : Fin 42, w₂ u * w₂ u)) := by
  let f : V → ℤ := fun x =>
    (if x = F.v₀ then w₀ else 0) +
    (∑ i : Fin 7, if x = F.edge i false ∨ x = F.edge i true then w₁ i else 0) +
    (∑ u : Fin 42, if x ∈ orbitSet F u then w₂ u else 0)
  have hv0_not_N0 : F.v₀ ∉ G.neighborFinset F.v₀ := by
    simp [SimpleGraph.mem_neighborFinset]
  have hdisj_g2 : Disjoint (insert F.v₀ (G.neighborFinset F.v₀)) (gamma2 G F.v₀) :=
    Finset.disjoint_sdiff
  have huniv : (Finset.univ : Finset V) = insert F.v₀ (G.neighborFinset F.v₀) ∪ gamma2 G F.v₀ := by
    ext x; simp [gamma2]
  have hsum_univ : ∀ g : V → ℤ,
      ∑ x : V, g x =
        g F.v₀ + (∑ i : Fin 7, (g (F.edge i false) + g (F.edge i true))) +
        (∑ u : Fin 42, (g (orbitRep F u) + g (t (orbitRep F u)))) := by
    intro g
    rw [huniv, Finset.sum_union hdisj_g2, Finset.sum_insert hv0_not_N0]
    have hN0 : ∑ x ∈ G.neighborFinset F.v₀, g x =
        ∑ i : Fin 7, (g (F.edge i false) + g (F.edge i true)) := by
      rw [F.neighborFinset_v0_eq, Finset.sum_image (fun _ _ _ _ h => F.edge_inj h)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Function.uncurry, add_comm]
    have hG2 : ∑ x ∈ gamma2 G F.v₀, g x =
        ∑ u : Fin 42, (g (orbitRep F u) + g (t (orbitRep F u))) := by
      rw [gamma2_eq_biUnion_orbitSet, Finset.sum_biUnion (orbitSet_pairwiseDisjoint F)]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [orbitSet]
      rw [Finset.sum_pair (orbitRep_ne_t F u)]
    rw [hN0, hG2]
  -- Pointwise evaluations of `f`
  have hf_v0 : f F.v₀ = w₀ := by
    dsimp only [f]
    have h1 : (∑ i : Fin 7, if F.v₀ = F.edge i false ∨ F.v₀ = F.edge i true then w₁ i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [(F.edge_ne_v0 i false).symm, (F.edge_ne_v0 i true).symm]
    have h2 : (∑ u : Fin 42, if F.v₀ ∈ orbitSet F u then w₂ u else 0) = 0 :=
      Finset.sum_eq_zero fun u _ => by
        have hnot : F.v₀ ∉ orbitSet F u := by
          intro hmem
          have hg2 : F.v₀ ∈ gamma2 G F.v₀ := by
            rw [gamma2_eq_biUnion_orbitSet]; exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hmem⟩
          simp [gamma2] at hg2
        simp [hnot]
    simp [h1, h2]
  have hf_edge : ∀ i : Fin 7, ∀ s : Bool, f (F.edge i s) = w₁ i := by
    intro i s
    dsimp only [f]
    have h0 : F.edge i s ≠ F.v₀ := F.edge_ne_v0 i s
    have h1 : (∑ k : Fin 7, if F.edge i s = F.edge k false ∨ F.edge i s = F.edge k true then w₁ k else 0) = w₁ i := by
      rw [Finset.sum_eq_single i]
      · cases s <;> simp
      · intro k _ hki
        have hneF : F.edge i s ≠ F.edge k false :=
          F.edge_ne_of_ne (fun h => hki (Prod.mk.inj h).1.symm)
        have hneT : F.edge i s ≠ F.edge k true :=
          F.edge_ne_of_ne (fun h => hki (Prod.mk.inj h).1.symm)
        simp [hneF, hneT]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    have h2 : (∑ u : Fin 42, if F.edge i s ∈ orbitSet F u then w₂ u else 0) = 0 :=
      Finset.sum_eq_zero fun u _ => by
        have hnot : F.edge i s ∉ orbitSet F u := by
          intro hmem
          have hg2 : F.edge i s ∈ gamma2 G F.v₀ := by
            rw [gamma2_eq_biUnion_orbitSet]; exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hmem⟩
          simp [gamma2, SimpleGraph.mem_neighborFinset, F.edge_adj i s] at hg2
        simp [hnot]
    simp [h0, h1, h2]
  have hf_orb : ∀ u : Fin 42, ∀ x ∈ orbitSet F u, f x = w₂ u := by
    intro u x hx
    have hxg2 : x ∈ gamma2 G F.v₀ := by
      rw [gamma2_eq_biUnion_orbitSet]; exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, hx⟩
    simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset, true_and] at hxg2
    push Not at hxg2
    dsimp only [f]
    have h1 : (∑ k : Fin 7, if x = F.edge k false ∨ x = F.edge k true then w₁ k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have hneF : x ≠ F.edge k false := fun h => hxg2.2 (h ▸ F.edge_adj k false)
        have hneT : x ≠ F.edge k true := fun h => hxg2.2 (h ▸ F.edge_adj k true)
        simp [hneF, hneT]
    have h2 : (∑ v : Fin 42, if x ∈ orbitSet F v then w₂ v else 0) = w₂ u := by
      rw [Finset.sum_eq_single u]
      · simp [hx]
      · intro v _ hvu
        have hnot : x ∉ orbitSet F v :=
          Finset.disjoint_left.mp (orbitSet_pairwiseDisjoint F
            (Finset.mem_coe.mpr (Finset.mem_univ u))
            (Finset.mem_coe.mpr (Finset.mem_univ v)) hvu.symm) hx
        simp [hnot]
      · intro hu; exact (hu (Finset.mem_univ _)).elim
    simp [hxg2.1, h1, h2]
  -- 1. Zero-sum `∑ f = 0`
  have hf_sum : ∑ x : V, f x = 0 := by
    rw [hsum_univ f, hf_v0]
    have h1 : ∑ i : Fin 7, (f (F.edge i false) + f (F.edge i true)) = 2 * ∑ i : Fin 7, w₁ i := by
      simp_rw [hf_edge]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∑ u : Fin 42, (f (orbitRep F u) + f (t (orbitRep F u))) = 2 * ∑ u : Fin 42, w₂ u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hf_orb u (orbitRep F u) (by simp [orbitSet]),
          hf_orb u (t (orbitRep F u)) (by simp [orbitSet])]; ring
    rw [h1, h2]; exact hsum
  -- 2. Squared norm `∑ f²`
  have hf_sq : ∑ x : V, f x * f x =
      w₀ * w₀ + 2 * (∑ i : Fin 7, w₁ i * w₁ i) + 2 * (∑ u : Fin 42, w₂ u * w₂ u) := by
    rw [hsum_univ (fun x => f x * f x), hf_v0]
    have h1 : ∑ i : Fin 7, (f (F.edge i false) * f (F.edge i false) + f (F.edge i true) * f (F.edge i true)) =
        2 * ∑ i : Fin 7, w₁ i * w₁ i := by
      simp_rw [hf_edge]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∑ u : Fin 42, (f (orbitRep F u) * f (orbitRep F u) + f (t (orbitRep F u)) * f (t (orbitRep F u))) =
        2 * ∑ u : Fin 42, w₂ u * w₂ u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hf_orb u (orbitRep F u) (by simp [orbitSet]),
          hf_orb u (t (orbitRep F u)) (by simp [orbitSet])]; ring
    rw [h1, h2]
  -- 3. Neighbor-sum split
  have hnb_split : ∀ x : V,
      ∑ y ∈ G.neighborFinset x, f y =
        (if G.Adj x F.v₀ then w₀ else 0) +
        (∑ y ∈ G.neighborFinset x ∩ G.neighborFinset F.v₀, f y) +
        (∑ v : Fin 42, ((G.neighborFinset x ∩ orbitSet F v).card : ℤ) * w₂ v) := by
    intro x
    have hpart : G.neighborFinset x =
        (G.neighborFinset x ∩ insert F.v₀ (G.neighborFinset F.v₀)) ∪
        (G.neighborFinset x ∩ gamma2 G F.v₀) := by
      rw [← Finset.inter_union_distrib_left, ← huniv, Finset.inter_univ]
    have hdisj1 : Disjoint (G.neighborFinset x ∩ insert F.v₀ (G.neighborFinset F.v₀))
        (G.neighborFinset x ∩ gamma2 G F.v₀) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_g2
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj1]
    have hleft : ∑ y ∈ G.neighborFinset x ∩ insert F.v₀ (G.neighborFinset F.v₀), f y =
        (if G.Adj x F.v₀ then w₀ else 0) + ∑ y ∈ G.neighborFinset x ∩ G.neighborFinset F.v₀, f y := by
      by_cases hadj : G.Adj x F.v₀
      · have hmem : F.v₀ ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G _ _).mpr hadj
        have heq : G.neighborFinset x ∩ insert F.v₀ (G.neighborFinset F.v₀) =
            insert F.v₀ (G.neighborFinset x ∩ G.neighborFinset F.v₀) := by
          ext y; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => h2.imp id (fun h => ⟨h1, h⟩),
            fun h => h.elim (fun hy => ⟨hy ▸ hmem, Or.inl hy⟩) (fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩)⟩
        rw [heq, Finset.sum_insert (fun h => hv0_not_N0 (Finset.mem_inter.mp h).2), hf_v0]
        simp only [hadj, ↓reduceIte]
      · have heq : G.neighborFinset x ∩ insert F.v₀ (G.neighborFinset F.v₀) =
            G.neighborFinset x ∩ G.neighborFinset F.v₀ := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left (fun hy => hadj (hy ▸ h1))⟩,
            fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
        rw [heq]; simp only [hadj, ↓reduceIte, zero_add]
    have hright : ∑ y ∈ G.neighborFinset x ∩ gamma2 G F.v₀, f y =
        ∑ v : Fin 42, ((G.neighborFinset x ∩ orbitSet F v).card : ℤ) * w₂ v := by
      rw [gamma2_eq_biUnion_orbitSet, Finset.inter_biUnion]
      have hdisj_v : ((Finset.univ : Finset (Fin 42)) : Set (Fin 42)).PairwiseDisjoint
          (fun v => G.neighborFinset x ∩ orbitSet F v) := fun a _ b _ hab =>
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
          (orbitSet_pairwiseDisjoint F (Finset.mem_coe.mpr (Finset.mem_univ a))
            (Finset.mem_coe.mpr (Finset.mem_univ b)) hab)
      rw [Finset.sum_biUnion hdisj_v]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hconst : ∑ y ∈ G.neighborFinset x ∩ orbitSet F v, f y =
          ∑ _y ∈ G.neighborFinset x ∩ orbitSet F v, w₂ v :=
        Finset.sum_congr rfl fun y hy => hf_orb v y (Finset.mem_inter.mp hy).2
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hleft, hright]
  have hAf_v0 : ∑ y ∈ G.neighborFinset F.v₀, f y = 2 * ∑ i : Fin 7, w₁ i := by
    rw [F.neighborFinset_v0_eq, Finset.sum_image (fun _ _ _ _ h => F.edge_inj h),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Function.uncurry, hf_edge, two_mul]
  have hAf_edge : ∀ i : Fin 7, ∀ s : Bool,
      ∑ y ∈ G.neighborFinset (F.edge i s), f y =
        w₀ + w₁ i + ∑ u : Fin 42, if orbitTouch i u then w₂ u else 0 := by
    intro i s
    rw [hnb_split (F.edge i s)]
    simp only [(F.edge_adj i s).symm, ↓reduceIte]
    have hN0_eq : G.neighborFinset (F.edge i s) ∩ G.neighborFinset F.v₀ = {F.edge i (!s)} := by
      ext y
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hadj, hv0y⟩
        have hy_im : y ∈ Finset.univ.image (Function.uncurry F.edge) := by
          rw [← F.neighborFinset_v0_eq]; exact (SimpleGraph.mem_neighborFinset G _ _).mpr hv0y
        obtain ⟨⟨k, sk⟩, _, hk⟩ := Finset.mem_image.mp hy_im
        dsimp only [Function.uncurry] at hk
        subst hk
        have hki : k = i := by
          by_contra hne; exact F.edge_not_adj_of_ne hne sk s hadj.symm
        subst hki
        have hsk : sk = !s := by
          by_contra hne
          have hEq : sk = s := by cases sk <;> cases s <;> first | rfl | exact (hne rfl).elim
          subst hEq; exact G.loopless.irrefl _ hadj
        rw [hsk]
      · rintro rfl; exact ⟨F.edge_adj_edge_same i s, F.edge_adj i (!s)⟩
    rw [hN0_eq, Finset.sum_singleton, hf_edge i (!s)]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have hcard_u : (G.neighborFinset (F.edge i s) ∩ orbitSet F u).card =
        if orbitTouch i u then 1 else 0 := by
      by_cases htu : orbitTouch i u = true
      · simp only [htu, ↓reduceIte]
        have h0 : G.Adj (F.edge i s) (orbitRep F u) ↔
            (i = orbitI u ∧ s = false) ∨ (i = orbitJ u ∧ s = orbitSide u) := by
          dsimp only [orbitRep]; exact zVert_adj_edge_iff F (orbitI_ne_orbitJ u) false (orbitSide u) s
        have h1 : G.Adj (F.edge i s) (t (orbitRep F u)) ↔
            (i = orbitI u ∧ s = true) ∨ (i = orbitJ u ∧ s = !(orbitSide u)) := by
          have := zVert_t_apply F (orbitI_ne_orbitJ u) false (orbitSide u)
          dsimp only [orbitRep]; rw [this]
          exact zVert_adj_edge_iff F (orbitI_ne_orbitJ u) true (!(orbitSide u)) s
        rw [orbitTouch_iff] at htu
        have hxor : (G.Adj (F.edge i s) (orbitRep F u) ∧ ¬ G.Adj (F.edge i s) (t (orbitRep F u))) ∨
            (¬ G.Adj (F.edge i s) (orbitRep F u) ∧ G.Adj (F.edge i s) (t (orbitRep F u))) := by
          rcases htu with hi | hj
          · cases s
            · left; refine ⟨h0.mpr (Or.inl ⟨hi.symm, rfl⟩), ?_⟩
              rw [h1]; rintro (⟨_, h⟩ | ⟨hjeq, _⟩)
              · simp at h
              · exact orbitI_ne_orbitJ u (hi.trans hjeq)
            · right; refine ⟨?_, h1.mpr (Or.inl ⟨hi.symm, rfl⟩)⟩
              rw [h0]; rintro (⟨_, h⟩ | ⟨hjeq, _⟩)
              · simp at h
              · exact orbitI_ne_orbitJ u (hi.trans hjeq)
          · by_cases hs : s = orbitSide u
            · left; refine ⟨h0.mpr (Or.inr ⟨hj.symm, hs⟩), ?_⟩
              rw [h1]; rintro (⟨hieq, _⟩ | ⟨_, hne⟩)
              · exact orbitI_ne_orbitJ u (hieq.symm.trans hj.symm)
              · subst hs; cases orbitSide u <;> simp at hne
            · right
              have hs' : s = !(orbitSide u) := by
                cases hs1 : s <;> cases hs2 : orbitSide u <;>
                  first | rfl | exact (hs (hs1.trans hs2.symm)).elim
              refine ⟨?_, h1.mpr (Or.inr ⟨hj.symm, hs'⟩)⟩
              rw [h0]; rintro (⟨hieq, _⟩ | ⟨_, heq⟩)
              · exact orbitI_ne_orbitJ u (hieq.symm.trans hj.symm)
              · exact hs heq
        rcases hxor with ⟨ha, hna⟩ | ⟨hna, ha⟩
        · have heq : G.neighborFinset (F.edge i s) ∩ orbitSet F u = {orbitRep F u} := by
            ext y; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, orbitSet,
              Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hy, hyo⟩ => hyo.resolve_right (fun h => hna (h ▸ hy)),
              fun h => ⟨h ▸ ha, Or.inl h⟩⟩
          rw [heq, Finset.card_singleton]
        · have heq : G.neighborFinset (F.edge i s) ∩ orbitSet F u = {t (orbitRep F u)} := by
            ext y; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, orbitSet,
              Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hy, hyo⟩ => hyo.resolve_left (fun h => hna (h ▸ hy)),
              fun h => ⟨h ▸ ha, Or.inr h⟩⟩
          rw [heq, Finset.card_singleton]
      · have htf : orbitTouch i u = false := Bool.eq_false_iff.mpr htu
        simp only [htf, Bool.false_eq_true, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rcases Finset.mem_inter.mp hy with ⟨hadj, hyo⟩
        obtain ⟨b, rfl⟩ := (mem_orbitSet_iff F u y).mp hyo
        rw [SimpleGraph.mem_neighborFinset, orbitVert_eq_zVert,
          zVert_adj_edge_iff F (orbitI_ne_orbitJ u)] at hadj
        apply htu; rw [orbitTouch_iff]
        rcases hadj with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
    rw [hcard_u]; cases orbitTouch i u <;> simp
  have hAf_orb : ∀ u : Fin 42, ∀ b : Bool,
      ∑ y ∈ G.neighborFinset (orbitVert F u b), f y =
        w₁ (orbitI u) + w₁ (orbitJ u) + ∑ v : Fin 42, orbitQ F u v * w₂ v := by
    intro u b
    rw [hnb_split (orbitVert F u b)]
    have hna0 : ¬ G.Adj (orbitVert F u b) F.v₀ := by
      have hm := orbitVert_mem_gamma2 F u b
      simp only [gamma2, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        SimpleGraph.mem_neighborFinset, true_and] at hm
      push Not at hm; exact fun h => hm.2 h.symm
    simp only [hna0, ↓reduceIte, zero_add]
    have hN0_eq : G.neighborFinset (orbitVert F u b) ∩ G.neighborFinset F.v₀ =
        {F.edge (orbitI u) b, F.edge (orbitJ u) (xor b (orbitSide u))} := by
      rw [orbitVert_eq_zVert]
      exact zVert_neighbors_in_N0 F (orbitI_ne_orbitJ u) b (xor b (orbitSide u))
    rw [hN0_eq, Finset.sum_pair (F.edge_ne_of_ne (fun h => orbitI_ne_orbitJ u (Prod.mk.inj h).1)),
      hf_edge, hf_edge]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    cases b
    · rfl
    · have ht_eq : orbitVert F u true = t (orbitRep F u) := rfl
      rw [ht_eq, orbitQNat_t_rep F u v]; rfl
  -- Assemble `∑ x, ∑ y ∈ N(x), f x * f y`
  have hquad : ∑ x : V, ∑ y ∈ G.neighborFinset x, f x * f y =
      4 * w₀ * (∑ i : Fin 7, w₁ i) +
      2 * (∑ i : Fin 7, w₁ i * w₁ i) +
      4 * (∑ u : Fin 42, w₂ u * (w₁ (orbitI u) + w₁ (orbitJ u))) +
      4 * (∑ u : Fin 42, ∑ v : Fin 42, if u < v then orbitQ F u v * (w₂ u * w₂ v) else 0) := by
    have hfactor : ∑ x : V, ∑ y ∈ G.neighborFinset x, f x * f y =
        ∑ x : V, f x * ∑ y ∈ G.neighborFinset x, f y :=
      Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
    rw [hfactor, hsum_univ (fun x => f x * ∑ y ∈ G.neighborFinset x, f y), hf_v0, hAf_v0]
    have hmid : ∑ i : Fin 7,
        (f (F.edge i false) * ∑ y ∈ G.neighborFinset (F.edge i false), f y +
         f (F.edge i true) * ∑ y ∈ G.neighborFinset (F.edge i true), f y) =
        2 * w₀ * (∑ i : Fin 7, w₁ i) +
        2 * (∑ i : Fin 7, w₁ i * w₁ i) +
        2 * (∑ u : Fin 42, w₂ u * (w₁ (orbitI u) + w₁ (orbitJ u))) := by
      have hterm : ∀ i : Fin 7,
          f (F.edge i false) * ∑ y ∈ G.neighborFinset (F.edge i false), f y +
          f (F.edge i true) * ∑ y ∈ G.neighborFinset (F.edge i true), f y =
          2 * w₀ * w₁ i + 2 * (w₁ i * w₁ i) +
            2 * ∑ u : Fin 42, if orbitTouch i u then w₁ i * w₂ u else 0 := by
        intro i
        rw [hf_edge, hf_edge, hAf_edge, hAf_edge]
        have hmul : w₁ i * ∑ u : Fin 42, (if orbitTouch i u then w₂ u else 0) =
            ∑ u : Fin 42, if orbitTouch i u then w₁ i * w₂ u else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
        linarith
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hpair : (∑ i : Fin 7, if orbitTouch i u then w₁ i * w₂ u else 0) =
          w₁ (orbitI u) * w₂ u + w₁ (orbitJ u) * w₂ u := by
        rw [← Finset.sum_filter]
        have hflt : (Finset.univ.filter fun i : Fin 7 => orbitTouch i u = true) =
            {orbitI u, orbitJ u} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, orbitTouch_iff,
            Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
        rw [hflt, Finset.sum_pair (orbitI_ne_orbitJ u)]
      rw [hpair]; ring
    have hbot : ∑ u : Fin 42,
        (f (orbitRep F u) * ∑ y ∈ G.neighborFinset (orbitRep F u), f y +
         f (t (orbitRep F u)) * ∑ y ∈ G.neighborFinset (t (orbitRep F u)), f y) =
        2 * (∑ u : Fin 42, w₂ u * (w₁ (orbitI u) + w₁ (orbitJ u))) +
        4 * (∑ u : Fin 42, ∑ v : Fin 42, if u < v then orbitQ F u v * (w₂ u * w₂ v) else 0) := by
      have hterm : ∀ u : Fin 42,
          f (orbitRep F u) * ∑ y ∈ G.neighborFinset (orbitRep F u), f y +
          f (t (orbitRep F u)) * ∑ y ∈ G.neighborFinset (t (orbitRep F u)), f y =
          2 * (w₂ u * (w₁ (orbitI u) + w₁ (orbitJ u))) +
            2 * ∑ v : Fin 42, orbitQ F u v * (w₂ u * w₂ v) := by
        intro u
        have hrep0 : orbitRep F u = orbitVert F u false := rfl
        have hrep1 : t (orbitRep F u) = orbitVert F u true := rfl
        rw [hf_orb u (orbitRep F u) (by simp [orbitSet]),
            hf_orb u (t (orbitRep F u)) (by simp [orbitSet]),
            hrep1, hAf_orb u true, hrep0, hAf_orb u false]
        have hmul : w₂ u * ∑ v : Fin 42, orbitQ F u v * w₂ v =
            ∑ v : Fin 42, orbitQ F u v * (w₂ u * w₂ v) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        linarith
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      have h2 := two_mul_sum_lt_eq (fun u v => orbitQ F u v * (w₂ u * w₂ v))
        (fun u => by simp [orbitQ_self_eq_zero])
        (fun u v => by rw [orbitQ_symm]; ring)
      linarith
    rw [hmid, hbot]; ring
  have hray := conway99_rayleigh_le_three_int F.hG f hf_sum
  rw [hf_sq, hquad] at hray
  linarith

/-- **`Γ₂`-Supported Specialization of the `V_+` Rayleigh Inequality (`w₀ = 0, w₁ = 0`):**
For any `w : Fin 42 → ℤ` with `∑ u : Fin 42, w u = 0`,
`2 * ∑_{u < v} Q(u, v) w(u) w(v) ≤ 3 * ∑_u w(u)²`. -/
theorem involutionFrame_gamma2_rayleigh_int (F : InvolutionFrame G t)
    (w : Fin 42 → ℤ) (hsum : ∑ u : Fin 42, w u = 0) :
    2 * (∑ u : Fin 42, ∑ v : Fin 42, if u < v then orbitQ F u v * (w u * w v) else 0) ≤
      3 * (∑ u : Fin 42, w u * w u) := by
  have h := involutionFrame_vplus_rayleigh_int F 0 (fun _ => 0) w (by simp [hsum])
  simp only [Finset.sum_const_zero, mul_zero, add_zero, zero_add] at h
  linarith

end VPlusRayleigh

/-! ### Section 4: Pure-`ℤ` Rank-1 Spectral + LP-Dual Engine & Both Orbit-Rep Exclusions -/

section DualEngine

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- Exact `K_{1,3}` (`(0,1), (2,3), (4,5)`) + pinned `(u_pin, v_pin)` lower box bound on `Q(u, v)`. -/
def k13BoxLo (u_pin v_pin u v : Fin 42) : ℤ :=
  if (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = u_pin ∧ v = v_pin) then 2 else 0

/-- Exact `K_{1,3}` (`(0,1), (2,3), (4,5)`) + pinned `(u_pin, v_pin)` upper box bound on `Q(u, v)`:
pinned pairs have `Q = 2`; any other pair incident to `{0..5, u_pin, v_pin}` has `Q ≤ 1` by
`q₂`-matching exclusion; all other pairs have `Q ≤ 2`. -/
def k13BoxHi (u_pin v_pin u v : Fin 42) : ℤ :=
  if (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = u_pin ∧ v = v_pin) then 2
  else if u.val < 6 ∨ v.val < 6 ∨ u = u_pin ∨ v = u_pin ∨ u = v_pin ∨ v = v_pin then 1
  else 2

/-- Coefficient of `Q(u, v)` (`u < v`) in `A_cnᵀ y_cn`. -/
def dualCnCoeff (y_cn : Fin 7 → Fin 42 → ℤ) (u v : Fin 42) : ℤ :=
  y_cn (orbitI v) u + y_cn (orbitJ v) u + y_cn (orbitI u) v + y_cn (orbitJ u) v

/-- Computable pure-`ℤ` LP-dual lower bound for `2 * ∑_{u < v} Q(u, v) w(u) w(v)` using the
`294` `N(v₀)`-codegree equations `y_cn` and exact box bounds `[k13BoxLo, k13BoxHi]`. -/
def k13DualLB (u_pin v_pin : Fin 42) (w : Fin 42 → ℤ) (y_cn : Fin 7 → Fin 42 → ℤ) : ℤ :=
  (∑ i : Fin 7, ∑ u : Fin 42, y_cn i u * (if orbitTouch i u then 2 else 4)) +
  ∑ u : Fin 42, ∑ v : Fin 42,
    if u < v then
      let r := 2 * w u * w v - dualCnCoeff y_cn u v
      if 0 ≤ r then r * k13BoxLo u_pin v_pin u v else r * k13BoxHi u_pin v_pin u v
    else 0

/-- Exact `A_cnᵀ y_cn` linear combination identity on `InvolutionFrame G t`. -/
private lemma dualCn_eq_sum (F : InvolutionFrame G t) (y_cn : Fin 7 → Fin 42 → ℤ) :
    (∑ u : Fin 42, ∑ v : Fin 42, if u < v then dualCnCoeff y_cn u v * orbitQ F u v else 0) =
      ∑ i : Fin 7, ∑ u : Fin 42, y_cn i u * (if orbitTouch i u then 2 else 4) := by
  have h2 := two_mul_sum_lt_eq (fun u v => dualCnCoeff y_cn u v * orbitQ F u v)
    (fun u => by simp [orbitQ_self_eq_zero])
    (fun u v => by dsimp only [dualCnCoeff]; rw [orbitQ_symm]; ring)
  have hsplit : (∑ u : Fin 42, ∑ v : Fin 42, dualCnCoeff y_cn u v * orbitQ F u v) =
      2 * ∑ u : Fin 42, ∑ v : Fin 42, (y_cn (orbitI v) u + y_cn (orbitJ v) u) * orbitQ F u v := by
    have hpt : ∀ u v : Fin 42, dualCnCoeff y_cn u v * orbitQ F u v =
        (y_cn (orbitI v) u + y_cn (orbitJ v) u) * orbitQ F u v +
        (y_cn (orbitI u) v + y_cn (orbitJ u) v) * orbitQ F u v := fun u v => by
      dsimp only [dualCnCoeff]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have hswap : (∑ u : Fin 42, ∑ v : Fin 42, (y_cn (orbitI u) v + y_cn (orbitJ u) v) * orbitQ F u v) =
        ∑ u : Fin 42, ∑ v : Fin 42, (y_cn (orbitI v) u + y_cn (orbitJ v) u) * orbitQ F u v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [orbitQ_symm]
    rw [hswap]; ring
  have hhalf : (∑ u : Fin 42, ∑ v : Fin 42, if u < v then dualCnCoeff y_cn u v * orbitQ F u v else 0) =
      ∑ u : Fin 42, ∑ v : Fin 42, (y_cn (orbitI v) u + y_cn (orbitJ v) u) * orbitQ F u v := by
    linarith
  rw [hhalf]
  have htouch_expand : ∀ u v : Fin 42,
      (y_cn (orbitI v) u + y_cn (orbitJ v) u) * orbitQ F u v =
        ∑ i : Fin 7, if orbitTouch i v then y_cn i u * orbitQ F u v else 0 := by
    intro u v
    rw [← Finset.sum_filter]
    have hflt : (Finset.univ.filter fun i : Fin 7 => orbitTouch i v = true) =
        {orbitI v, orbitJ v} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, orbitTouch_iff,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
    rw [hflt, Finset.sum_pair (orbitI_ne_orbitJ v)]; ring
  simp_rw [htouch_expand]
  trans ∑ u : Fin 42, ∑ i : Fin 7, ∑ v : Fin 42,
      if orbitTouch i v then y_cn i u * orbitQ F u v else 0
  · exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
    have hfactor : (∑ v : Fin 42, if orbitTouch i v then y_cn i u * orbitQ F u v else 0) =
        y_cn i u * ∑ v : Fin 42, if orbitTouch i v then orbitQ F u v else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [hfactor, orbitQ_sum_cn]

private lemma isOrbitQ2_of_isQ2Pair_01 (F : InvolutionFrame G t) (h : IsQ2Pair F 0 1) :
    IsOrbitQ2 F 0 1 := by
  dsimp only [IsOrbitQ2, orbitRep]
  rw [orbitSet_eq_orbitSetPair F 1]
  exact h

private lemma isOrbitQ2_of_isQ2Pair_02 (F : InvolutionFrame G t) (h : IsQ2Pair F 0 2) :
    IsOrbitQ2 F 2 3 := by
  dsimp only [IsOrbitQ2, orbitRep]
  rw [orbitSet_eq_orbitSetPair F 3]
  exact h

private lemma isOrbitQ2_of_isQ2Pair_03 (F : InvolutionFrame G t) (h : IsQ2Pair F 0 3) :
    IsOrbitQ2 F 4 5 := by
  dsimp only [IsOrbitQ2, orbitRep]
  rw [orbitSet_eq_orbitSetPair F 5]
  exact h

/-- Helper: verify `k13BoxLo ≤ orbitQ ≤ k13BoxHi` for all `u < v` under `K_{1,3}` + `Q(u_pin, v_pin) = 2`. -/
private lemma k13_box_bounds (F : InvolutionFrame G t)
    (hQ01 : orbitQNat F 0 1 = 2) (hQ23 : orbitQNat F 2 3 = 2) (hQ45 : orbitQNat F 4 5 = 2)
    {u_pin v_pin : Fin 42} (huv : u_pin < v_pin) (hQpin : orbitQNat F u_pin v_pin = 2)
    {u v : Fin 42} (hlt : u < v) :
    k13BoxLo u_pin v_pin u v ≤ orbitQ F u v ∧ orbitQ F u v ≤ k13BoxHi u_pin v_pin u v := by
  have hQ0 : (0 : ℤ) ≤ orbitQ F u v := Nat.cast_nonneg _
  have hQ2 : orbitQ F u v ≤ 2 := by
    dsimp only [orbitQ]; exact_mod_cast orbitQNat_le_two F u v
  have hQ10 : orbitQNat F 1 0 = 2 := (orbitQNat_symm F 1 0).trans hQ01
  have hQ32 : orbitQNat F 3 2 = 2 := (orbitQNat_symm F 3 2).trans hQ23
  have hQ54 : orbitQNat F 5 4 = 2 := (orbitQNat_symm F 5 4).trans hQ45
  have hQvu : orbitQNat F v_pin u_pin = 2 := (orbitQNat_symm F v_pin u_pin).trans hQpin
  by_cases hfix : (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨
      (u = u_pin ∧ v = v_pin)
  · have hval : orbitQ F u v = 2 := by
      dsimp only [orbitQ]
      rcases hfix with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact_mod_cast hQ01
      · exact_mod_cast hQ23
      · exact_mod_cast hQ45
      · exact_mod_cast hQpin
    simp only [k13BoxLo, k13BoxHi, hfix, ↓reduceIte, hval, le_refl, and_self]
  · simp only [k13BoxLo, k13BoxHi, hfix, ↓reduceIte]
    refine ⟨hQ0, ?_⟩
    split_ifs with hmat
    · have hle1 : orbitQNat F u v ≤ 1 := by
        have hlt_left : u.val < 6 → orbitQNat F u v ≤ 1 := by
          intro hu6
          have hu_c : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by
            rcases h : u with ⟨uv, _⟩; rw [h] at hu6; dsimp at hu6; interval_cases uv <;> simp
          rcases hu_c with rfl | rfl | rfl | rfl | rfl | rfl
          · exact orbitQNat_le_one_of_eq_two F hQ01 (fun h => hfix (Or.inl ⟨rfl, h⟩))
          · exact orbitQNat_le_one_of_eq_two F hQ10 (fun h => by subst h; exact absurd hlt (by decide))
          · exact orbitQNat_le_one_of_eq_two F hQ23 (fun h => hfix (Or.inr (Or.inl ⟨rfl, h⟩)))
          · exact orbitQNat_le_one_of_eq_two F hQ32 (fun h => by subst h; exact absurd hlt (by decide))
          · exact orbitQNat_le_one_of_eq_two F hQ45 (fun h => hfix (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))
          · exact orbitQNat_le_one_of_eq_two F hQ54 (fun h => by subst h; exact absurd hlt (by decide))
        have hlt_right : v.val < 6 → orbitQNat F u v ≤ 1 := by
          intro hv6
          rw [orbitQNat_symm]
          have hv_c : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by
            rcases h : v with ⟨vv, _⟩; rw [h] at hv6; dsimp at hv6; interval_cases vv <;> simp
          rcases hv_c with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hlt (Nat.not_lt_zero u.val)
          · exact orbitQNat_le_one_of_eq_two F hQ10 (fun h => hfix (Or.inl ⟨h, rfl⟩))
          · exact orbitQNat_le_one_of_eq_two F hQ23 (fun h => by subst h; exact absurd hlt (by decide))
          · exact orbitQNat_le_one_of_eq_two F hQ32 (fun h => hfix (Or.inr (Or.inl ⟨h, rfl⟩)))
          · exact orbitQNat_le_one_of_eq_two F hQ45 (fun h => by subst h; exact absurd hlt (by decide))
          · exact orbitQNat_le_one_of_eq_two F hQ54 (fun h => hfix (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))))
        rcases hmat with hu6 | hv6 | rfl | rfl | rfl | rfl
        · exact hlt_left hu6
        · exact hlt_right hv6
        · exact orbitQNat_le_one_of_eq_two F hQpin (fun h => hfix (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))))
        · rw [orbitQNat_symm]
          exact orbitQNat_le_one_of_eq_two F hQpin (ne_of_lt (lt_trans hlt huv))
        · exact orbitQNat_le_one_of_eq_two F hQvu (ne_of_gt (lt_trans huv hlt))
        · rw [orbitQNat_symm]
          exact orbitQNat_le_one_of_eq_two F hQvu (fun h => hfix (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))))
      dsimp only [orbitQ]; exact_mod_cast hle1
    · exact hQ2

/-- **Master Pure-`ℤ` `K_{1,3}` Rank-1 Spectral + LP-Dual Refutation Engine:**
Whenever an involution frame `F` satisfies `K_{1,3}` (`IsQ2Pair F 0 1`, `IsQ2Pair F 0 2`,
`IsQ2Pair F 0 3`), any integer witness `(w, y_cn)` with `∑ w = 0` and `3 ∑ w² < k13DualLB`
unconditionally refutes `IsOrbitQ2 F u_pin v_pin` (forcing `orbitQNat F u_pin v_pin ≤ 1`). -/
theorem k13_spectral_dual_refute (F : InvolutionFrame G t)
    (h01 : IsQ2Pair F 0 1) (h02 : IsQ2Pair F 0 2) (h03 : IsQ2Pair F 0 3)
    {u_pin v_pin : Fin 42} (huv : u_pin < v_pin)
    (w : Fin 42 → ℤ) (y_cn : Fin 7 → Fin 42 → ℤ)
    (hw_sum : ∑ u : Fin 42, w u = 0)
    (hcert : 3 * (∑ u : Fin 42, w u * w u) < k13DualLB u_pin v_pin w y_cn) :
    ¬ IsOrbitQ2 F u_pin v_pin ∧ orbitQNat F u_pin v_pin ≤ 1 := by
  have hQ01 : orbitQNat F 0 1 = 2 :=
    (isOrbitQ2_iff_orbitQNat_eq_two F 0 1).mp (isOrbitQ2_of_isQ2Pair_01 F h01)
  have hQ23 : orbitQNat F 2 3 = 2 :=
    (isOrbitQ2_iff_orbitQNat_eq_two F 2 3).mp (isOrbitQ2_of_isQ2Pair_02 F h02)
  have hQ45 : orbitQNat F 4 5 = 2 :=
    (isOrbitQ2_iff_orbitQNat_eq_two F 4 5).mp (isOrbitQ2_of_isQ2Pair_03 F h03)
  suffices hnot2 : orbitQNat F u_pin v_pin ≠ 2 by
    have hle := orbitQNat_le_two F u_pin v_pin
    exact ⟨fun h => hnot2 ((isOrbitQ2_iff_orbitQNat_eq_two F u_pin v_pin).mp h), by omega⟩
  intro hQpin
  have hpt_le : ∀ u v : Fin 42,
      (if u < v then
        let r := 2 * w u * w v - dualCnCoeff y_cn u v
        if 0 ≤ r then r * k13BoxLo u_pin v_pin u v else r * k13BoxHi u_pin v_pin u v
      else 0) ≤
      (if u < v then (2 * w u * w v - dualCnCoeff y_cn u v) * orbitQ F u v else 0) := by
    intro u v
    by_cases hlt : u < v
    · simp only [hlt, ↓reduceIte]
      by_cases hr : 0 ≤ 2 * w u * w v - dualCnCoeff y_cn u v
      · simp only [hr, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (k13_box_bounds F hQ01 hQ23 hQ45 huv hQpin hlt).1 hr
      · simp only [hr, ↓reduceIte]
        exact mul_le_mul_of_nonpos_left (k13_box_bounds F hQ01 hQ23 hQ45 huv hQpin hlt).2 (le_of_not_ge hr)
    · simp only [hlt, ↓reduceIte, le_refl]
  have hsum_le :
      (∑ u : Fin 42, ∑ v : Fin 42,
        if u < v then
          let r := 2 * w u * w v - dualCnCoeff y_cn u v
          if 0 ≤ r then r * k13BoxLo u_pin v_pin u v else r * k13BoxHi u_pin v_pin u v
        else 0) ≤
      ∑ u : Fin 42, ∑ v : Fin 42,
        if u < v then (2 * w u * w v - dualCnCoeff y_cn u v) * orbitQ F u v else 0 :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt_le u v
  have hrhs_eq :
      (∑ u : Fin 42, ∑ v : Fin 42,
        if u < v then (2 * w u * w v - dualCnCoeff y_cn u v) * orbitQ F u v else 0) =
      2 * (∑ u : Fin 42, ∑ v : Fin 42, if u < v then orbitQ F u v * (w u * w v) else 0) -
      (∑ u : Fin 42, ∑ v : Fin 42, if u < v then dualCnCoeff y_cn u v * orbitQ F u v else 0) := by
    have hpt : ∀ u v : Fin 42,
        (if u < v then (2 * w u * w v - dualCnCoeff y_cn u v) * orbitQ F u v else 0) =
          (if u < v then 2 * (orbitQ F u v * (w u * w v)) else 0) -
          (if u < v then dualCnCoeff y_cn u v * orbitQ F u v else 0) := fun u v => by
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  have hLB_le : k13DualLB u_pin v_pin w y_cn ≤
      2 * (∑ u : Fin 42, ∑ v : Fin 42, if u < v then orbitQ F u v * (w u * w v) else 0) := by
    dsimp only [k13DualLB]
    rw [← dualCn_eq_sum F y_cn]
    linarith
  have hray := involutionFrame_gamma2_rayleigh_int F w hw_sum
  linarith

/-! #### Balanced-Tree `Fin 6 × Fin 7` Sum Helpers & Exact Pure-`ℤ` Certificates (`D = 1`, `y_deg = 0`) -/

private def idx7 (a0 a1 a2 a3 a4 a5 a6 : ℤ) (k : ℕ) : ℤ :=
  match k with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | _ => a6

/-- Balanced-tree `Fin 6` sum (depth 3 in kernel `whnf`). -/
private def sumFin6 (f : Fin 6 → ℤ) : ℤ :=
  ((f 0 + f 1) + f 2) + ((f 3 + f 4) + f 5)

/-- Balanced-tree `Fin 7` sum (depth 3 in kernel `whnf`). -/
private def sumFin7 (f : Fin 7 → ℤ) : ℤ :=
  ((f 0 + f 1) + (f 2 + f 3)) + ((f 4 + f 5) + f 6)

/-- Balanced-tree `Fin 42` sum via `Fin 6 × Fin 7` (depth 6 in kernel `whnf`). -/
private def sumFin42 (f : Fin 42 → ℤ) : ℤ :=
  sumFin6 fun a => sumFin7 fun b => f ⟨7 * a.val + b.val, by omega⟩

private def equivFin67 : Fin 6 × Fin 7 ≃ Fin 42 where
  toFun p := ⟨7 * p.1.val + p.2.val, by omega⟩
  invFun u := (⟨u.val / 7, by omega⟩, ⟨u.val % 7, by omega⟩)
  left_inv := by rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; ext <;> dsimp <;> omega
  right_inv := by rintro ⟨u, hu⟩; ext; dsimp; omega

private lemma sum_fin6_eq (f : Fin 6 → ℤ) : (∑ i : Fin 6, f i) = sumFin6 f := by
  simp only [Fin.sum_univ_six, sumFin6]; ring

private lemma sum_fin7_eq (f : Fin 7 → ℤ) : (∑ i : Fin 7, f i) = sumFin7 f := by
  simp only [Fin.sum_univ_seven, sumFin7]; ring

private lemma sum_fin42_eq (f : Fin 42 → ℤ) : (∑ u : Fin 42, f u) = sumFin42 f := by
  rw [← Equiv.sum_comp equivFin67 f, Fintype.sum_prod_type]
  dsimp only [sumFin42, equivFin67, Equiv.coe_fn_mk]
  rw [sum_fin6_eq]
  congr 1; funext a; exact sum_fin7_eq _

/-- Single `7`-row block `a : Fin 6` of the dual residual sum in `k13DualLB`. -/
private def k13DualBlock (u_pin v_pin : Fin 42) (w : Fin 42 → ℤ) (y_cn : Fin 7 → Fin 42 → ℤ)
    (a : Fin 6) : ℤ :=
  sumFin7 fun b =>
    let u : Fin 42 := ⟨7 * a.val + b.val, by omega⟩
    sumFin42 fun v =>
      if u < v then
        let r := 2 * w u * w v - dualCnCoeff y_cn u v
        if 0 ≤ r then r * k13BoxLo u_pin v_pin u v else r * k13BoxHi u_pin v_pin u v
      else 0

private lemma k13DualLB_eq_blocks (u_pin v_pin : Fin 42) (w : Fin 42 → ℤ) (y_cn : Fin 7 → Fin 42 → ℤ) :
    k13DualLB u_pin v_pin w y_cn =
      (sumFin7 fun i => sumFin42 fun u => y_cn i u * (if orbitTouch i u then 2 else 4)) +
      sumFin6 (k13DualBlock u_pin v_pin w y_cn) := by
  dsimp only [k13DualLB]
  rw [sum_fin7_eq]
  have h1 : (sumFin7 fun i => ∑ u : Fin 42, y_cn i u * (if orbitTouch i u then 2 else 4)) =
      (sumFin7 fun i => sumFin42 fun u => y_cn i u * (if orbitTouch i u then 2 else 4)) := by
    congr 1; funext i; exact sum_fin42_eq _
  rw [h1, sum_fin42_eq]
  congr 1
  dsimp only [sumFin42, k13DualBlock]
  congr 1; funext a; congr 1; funext b
  exact sum_fin42_eq _

/-- Exact integer test vector `w ∈ ℤ⁴²` (`∑ w = 0`, `3 ∑ w² = 3018`) for `(10, 38)`. -/
def certW38 (u : Fin 42) : ℤ :=
  match u.val / 7 with
  | 0 => idx7 (-7) (-7) (-7) (-7) (-7) (-7) 6 (u.val % 7)
  | 1 => idx7 6 7 7 14 6 4 4 (u.val % 7)
  | 2 => idx7 4 4 (-1) (-1) 1 1 (-2) (u.val % 7)
  | 3 => idx7 (-2) 4 4 0 0 1 1 (u.val % 7)
  | 4 => idx7 (-2) (-2) (-1) (-1) 1 1 (-2) (u.val % 7)
  | _ => idx7 (-2) (-4) (-4) 7 (-7) (-5) (-5) (u.val % 7)

private def certY38_0 (u : Fin 42) : ℤ :=
  match u.val / 7 with
  | 0 => idx7 (-518) (-518) (-518) (-518) (-518) (-518) 81 (u.val % 7)
  | 1 => idx7 81 63 63 194 97 0 0 (u.val % 7)
  | 2 => 0
  | 3 => idx7 0 0 0 (-18) (-18) 0 0 (u.val % 7)
  | 4 => 0
  | _ => idx7 0 0 0 (-252) 0 0 0 (u.val % 7)

private def certY38_1 (u : Fin 42) : ℤ :=
  match u.val / 7 with
  | 0 => idx7 (-32) (-32) (-32) (-32) (-32) (-32) 32 (u.val % 7)
  | 1 => idx7 32 28 28 68 36 8 8 (u.val % 7)
  | 2 => idx7 8 8 0 0 0 0 0 (u.val % 7)
  | 3 => idx7 0 8 8 4 4 0 0 (u.val % 7)
  | 4 => 0
  | _ => idx7 0 (-8) (-8) 48 (-8) (-8) (-8) (u.val % 7)

private def certY38_2 (u : Fin 42) : ℤ :=
  match u.val / 7 with
  | 0 => idx7 (-32) (-32) (-32) (-32) (-32) (-32) 30 (u.val % 7)
  | 1 => idx7 30 28 28 68 36 8 8 (u.val % 7)
  | 2 => idx7 8 8 (-2) (-2) 0 0 0 (u.val % 7)
  | 3 => idx7 0 8 8 2 2 0 0 (u.val % 7)
  | 4 => idx7 0 0 (-2) (-2) 0 0 0 (u.val % 7)
  | _ => idx7 0 (-10) (-10) 46 (-10) (-8) (-8) (u.val % 7)

private def certY38_4 (u : Fin 42) : ℤ :=
  match u.val / 7 with
  | 0 => idx7 46 46 48 48 46 46 (-45) (u.val % 7)
  | 1 => idx7 (-45) (-42) (-42) (-100) (-52) (-14) (-14) (u.val % 7)
  | 2 => idx7 (-16) (-16) 1 1 (-2) (-2) 0 (u.val % 7)
  | 3 => idx7 0 (-14) (-14) (-3) (-3) 0 0 (u.val % 7)
  | 4 => idx7 2 2 1 1 (-2) (-2) 0 (u.val % 7)
  | _ => idx7 0 15 15 (-67) 17 14 14 (u.val % 7)

private def certY38_5 (u : Fin 42) : ℤ :=
  match u.val / 7 with
  | 0 => idx7 18 18 18 18 18 18 (-18) (u.val % 7)
  | 1 => idx7 (-18) (-15) (-15) (-36) (-20) 0 0 (u.val % 7)
  | 2 => idx7 0 0 0 0 1 1 0 (u.val % 7)
  | 3 => idx7 0 0 0 (-2) (-2) 1 1 (u.val % 7)
  | 4 => idx7 0 0 0 0 1 1 0 (u.val % 7)
  | _ => idx7 0 1 1 (-28) 0 1 1 (u.val % 7)

private def certY38_6 (u : Fin 42) : ℤ :=
  match u.val / 7 with
  | 0 => idx7 60 60 60 60 60 60 (-56) (u.val % 7)
  | 1 => idx7 (-56) (-56) (-56) (-128) (-64) (-24) (-24) (u.val % 7)
  | 2 => idx7 (-24) (-24) 4 4 (-4) (-4) 4 (u.val % 7)
  | 3 => idx7 4 (-24) (-24) (-4) (-4) (-4) (-4) (u.val % 7)
  | 4 => idx7 4 4 4 4 (-4) (-4) 4 (u.val % 7)
  | _ => idx7 4 24 24 (-80) 32 24 24 (u.val % 7)

/-- Exact integer dual multipliers `y_cn ∈ ℤ^{7 × 42}` (`y_cn[3] = y_cn[1]`) for `(10, 38)`. -/
def certY38 (i : Fin 7) (u : Fin 42) : ℤ :=
  match i.val with
  | 0 => certY38_0 u
  | 1 => certY38_1 u
  | 2 => certY38_2 u
  | 3 => certY38_1 u
  | 4 => certY38_4 u
  | 5 => certY38_5 u
  | _ => certY38_6 u

/-- Exact integer test vector `w ∈ ℤ⁴²` (`∑ w = 0`, `3 ∑ w² = 2406`) for `(10, 36)`. -/
def certW36 (u : Fin 42) : ℤ :=
  match u.val / 7 with
  | 0 => idx7 (-7) (-7) (-7) (-7) (-7) (-7) 6 (u.val % 7)
  | 1 => idx7 6 6 6 11 6 4 4 (u.val % 7)
  | 2 => idx7 4 4 (-1) (-1) 0 0 0 (u.val % 7)
  | 3 => idx7 0 4 4 (-1) (-1) 0 0 (u.val % 7)
  | 4 => idx7 0 0 (-1) (-1) 0 0 0 (u.val % 7)
  | _ => idx7 0 4 (-5) (-4) (-4) (-4) (-4) (u.val % 7)

private def certY36_0 (u : Fin 42) : ℤ :=
  match u.val / 7 with
  | 0 => idx7 (-355) (-355) (-355) (-355) (-355) (-355) 80 (u.val % 7)
  | 1 => idx7 80 64 64 121 64 0 0 (u.val % 7)
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | _ => idx7 0 (-162) 0 (-18) (-18) 0 0 (u.val % 7)

private def certY36_1 (u : Fin 42) : ℤ :=
  match u.val / 7 with
  | 0 => idx7 (-32) (-32) (-32) (-32) (-32) (-32) 32 (u.val % 7)
  | 1 => idx7 32 28 28 48 28 8 8 (u.val % 7)
  | 2 => idx7 8 8 0 0 0 0 0 (u.val % 7)
  | 3 => idx7 0 8 8 0 0 0 0 (u.val % 7)
  | 4 => 0
  | _ => idx7 0 28 (-8) (-4) (-4) (-8) (-8) (u.val % 7)

private def certY36_4 (u : Fin 42) : ℤ :=
  match u.val / 7 with
  | 0 => idx7 46 46 46 46 46 46 (-45) (u.val % 7)
  | 1 => idx7 (-45) (-40) (-40) (-70) (-40) (-16) (-16) (u.val % 7)
  | 2 => idx7 (-16) (-16) 1 1 0 0 0 (u.val % 7)
  | 3 => idx7 0 (-16) (-16) 1 1 0 0 (u.val % 7)
  | 4 => idx7 0 0 1 1 0 0 0 (u.val % 7)
  | _ => idx7 0 (-37) 17 11 11 16 16 (u.val % 7)

/-- Exact integer dual multipliers `y_cn ∈ ℤ^{7 × 42}` (`y₁ = y₂ = y₃ = -y₅ = -y₆`) for `(10, 36)`. -/
def certY36 (i : Fin 7) (u : Fin 42) : ℤ :=
  match i.val with
  | 0 => certY36_0 u
  | 1 => certY36_1 u
  | 2 => certY36_1 u
  | 3 => certY36_1 u
  | 4 => certY36_4 u
  | 5 => -(certY36_1 u)
  | _ => -(certY36_1 u)

/-- Pure kernel verification of the `(10, 38)` (`('0R', 'RR', 1)`) integer certificate:
`∑ w = 0`, `3 ∑ w² = 3018`, `k13DualLB = -5618 + 7188 + 1512 + 0 + 0 + 0 + 0 = 3082` (margin `+64`). -/
theorem k13_cert_10_38_valid :
    (∑ u : Fin 42, certW38 u) = 0 ∧
    3 * (∑ u : Fin 42, certW38 u * certW38 u) = 3018 ∧
    k13DualLB 10 38 certW38 certY38 = 3082 := by
  rw [sum_fin42_eq, sum_fin42_eq, k13DualLB_eq_blocks]
  have hw0 : sumFin42 certW38 = 0 := by decide
  have hw2 : 3 * sumFin42 (fun u => certW38 u * certW38 u) = 3018 := by decide
  have hyb : (sumFin7 fun i => sumFin42 fun u => certY38 i u * (if orbitTouch i u then 2 else 4)) = -5618 := by decide
  have hb0 : k13DualBlock 10 38 certW38 certY38 0 = 7188 := by decide
  have hb1 : k13DualBlock 10 38 certW38 certY38 1 = 1512 := by decide
  have hb2 : k13DualBlock 10 38 certW38 certY38 2 = 0 := by decide
  have hb3 : k13DualBlock 10 38 certW38 certY38 3 = 0 := by decide
  have hb4 : k13DualBlock 10 38 certW38 certY38 4 = 0 := by decide
  have hb5 : k13DualBlock 10 38 certW38 certY38 5 = 0 := by decide
  refine ⟨hw0, hw2, ?_⟩
  rw [hyb]; dsimp only [sumFin6]; rw [hb0, hb1, hb2, hb3, hb4, hb5]
  norm_num

/-- Pure kernel verification of the `(10, 36)` (`('0R', 'RR', 0)`) integer certificate:
`∑ w = 0`, `3 ∑ w² = 2406`, `k13DualLB = -3574 + 5232 + 792 + 0 + 0 + 0 + 0 = 2450` (margin `+44`). -/
theorem k13_cert_10_36_valid :
    (∑ u : Fin 42, certW36 u) = 0 ∧
    3 * (∑ u : Fin 42, certW36 u * certW36 u) = 2406 ∧
    k13DualLB 10 36 certW36 certY36 = 2450 := by
  rw [sum_fin42_eq, sum_fin42_eq, k13DualLB_eq_blocks]
  have hw0 : sumFin42 certW36 = 0 := by decide
  have hw2 : 3 * sumFin42 (fun u => certW36 u * certW36 u) = 2406 := by decide
  have hyb : (sumFin7 fun i => sumFin42 fun u => certY36 i u * (if orbitTouch i u then 2 else 4)) = -3574 := by decide
  have hb0 : k13DualBlock 10 36 certW36 certY36 0 = 5232 := by decide
  have hb1 : k13DualBlock 10 36 certW36 certY36 1 = 792 := by decide
  have hb2 : k13DualBlock 10 36 certW36 certY36 2 = 0 := by decide
  have hb3 : k13DualBlock 10 36 certW36 certY36 3 = 0 := by decide
  have hb4 : k13DualBlock 10 36 certW36 certY36 4 = 0 := by decide
  have hb5 : k13DualBlock 10 36 certW36 certY36 5 = 0 := by decide
  refine ⟨hw0, hw2, ?_⟩
  rw [hyb]; dsimp only [sumFin6]; rw [hb0, hb1, hb2, hb3, hb4, hb5]
  norm_num

/-- **Orbit-Representative Exclusion 1 (`('0R', 'RR', 1)`, `24` pairs):**
Under `K_{1,3}` (`IsQ2Pair F 0 1 ∧ IsQ2Pair F 0 2 ∧ IsQ2Pair F 0 3`) alone,
`q₂(10, 38) = 0` (`¬ IsOrbitQ2 F 10 38` and `orbitQNat F 10 38 ≤ 1`). -/
theorem k13_global_no_q2_10_38 (F : InvolutionFrame G t)
    (h01 : IsQ2Pair F 0 1) (h02 : IsQ2Pair F 0 2) (h03 : IsQ2Pair F 0 3) :
    ¬ IsOrbitQ2 F 10 38 ∧ orbitQNat F 10 38 ≤ 1 := by
  obtain ⟨hsum, hrhs, hlb⟩ := k13_cert_10_38_valid
  exact k13_spectral_dual_refute F h01 h02 h03 (by decide) certW38 certY38 hsum (by omega)

/-- **Orbit-Representative Exclusion 2 (`('0R', 'RR', 0)`, `12` pairs):**
Under `K_{1,3}` (`IsQ2Pair F 0 1 ∧ IsQ2Pair F 0 2 ∧ IsQ2Pair F 0 3`) alone,
`q₂(10, 36) = 0` (`¬ IsOrbitQ2 F 10 36` and `orbitQNat F 10 36 ≤ 1`). -/
theorem k13_global_no_q2_10_36 (F : InvolutionFrame G t)
    (h01 : IsQ2Pair F 0 1) (h02 : IsQ2Pair F 0 2) (h03 : IsQ2Pair F 0 3) :
    ¬ IsOrbitQ2 F 10 36 ∧ orbitQNat F 10 36 ≤ 1 := by
  obtain ⟨hsum, hrhs, hlb⟩ := k13_cert_10_36_valid
  exact k13_spectral_dual_refute F h01 h02 h03 (by decide) certW36 certY36 hsum (by omega)

end DualEngine

/-! ### Section 5: `Aut(K_{1,3})` Frame Relabeling & All `36 / 36` Pairs in `E(c, R) × E(R, R)` -/

section SymmetryTransport

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- Reparameterize an `InvolutionFrame G t` by a `Fin 7` permutation `σ` of the `7` `K₂`-edges
in `N(v₀)` and an independent per-edge sign flip `τ : Fin 7 → Bool`. -/
def InvolutionFrame.relabel (F : InvolutionFrame G t)
    (σ : Equiv.Perm (Fin 7)) (τ : Fin 7 → Bool) : InvolutionFrame G t where
  hG := F.hG
  ht2 := F.ht2
  ht_ne := F.ht_ne
  v₀ := F.v₀
  fix_iff := F.fix_iff
  adj_t_iff := F.adj_t_iff
  edge := fun i s => F.edge (σ i) (xor (τ i) s)
  edge_adj := fun i s => F.edge_adj (σ i) (xor (τ i) s)
  edge_swap := fun i s => by
    rw [F.edge_swap]
    congr 1
    cases τ i <;> cases s <;> rfl
  edge_inj := by
    rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ h
    have h' := Prod.mk.inj (F.edge_inj h)
    have hi : i₁ = i₂ := σ.injective h'.1
    subst hi
    have hs : s₁ = s₂ := by
      have h2 := h'.2
      cases hti : τ i₁ <;> cases s₁ <;> cases s₂ <;> simp_all
    exact Prod.ext rfl hs

lemma zVert_relabel (F : InvolutionFrame G t) (σ : Equiv.Perm (Fin 7)) (τ : Fin 7 → Bool)
    {i j : Fin 7} (hij : i ≠ j) (s₁ s₂ : Bool) :
    zVert (F.relabel σ τ) i s₁ j s₂ =
      zVert F (σ i) (xor (τ i) s₁) (σ j) (xor (τ j) s₂) := by
  have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
  obtain ⟨hne0, h1, h2⟩ := zVert_spec F hσ (xor (τ i) s₁) (xor (τ j) s₂)
  exact (zVert_unique (F.relabel σ τ) hij s₁ s₂ hne0 h1 h2).symm

/-- `IsQ2Pair` is invariant under arbitrary `(σ, τ)` frame reparameterizations. -/
lemma isQ2Pair_relabel (F : InvolutionFrame G t) (σ : Equiv.Perm (Fin 7)) (τ : Fin 7 → Bool)
    {i j : Fin 7} (hij : i ≠ j) :
    IsQ2Pair (F.relabel σ τ) i j ↔ IsQ2Pair F (σ i) (σ j) := by
  have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
  rw [isQ2Pair_iff_adj (F.relabel σ τ) hij, isQ2Pair_iff_adj F hσ,
    zVert_relabel F σ τ hij, zVert_relabel F σ τ hij, zVert_relabel F σ τ hij]
  have hgen : ∀ a b : Bool,
      (G.Adj (zVert F (σ i) a (σ j) b) (zVert F (σ i) a (σ j) (!b)) ∧
       G.Adj (zVert F (σ i) a (σ j) b) (zVert F (σ i) (!a) (σ j) b)) ↔
      (G.Adj (zVert F (σ i) false (σ j) false) (zVert F (σ i) false (σ j) true) ∧
       G.Adj (zVert F (σ i) false (σ j) false) (zVert F (σ i) true (σ j) false)) := by
    intro a b
    have ht00 : t (zVert F (σ i) false (σ j) false) = zVert F (σ i) true (σ j) true :=
      zVert_t_apply F hσ false false
    have ht01 : t (zVert F (σ i) false (σ j) true) = zVert F (σ i) true (σ j) false :=
      zVert_t_apply F hσ false true
    have ht10 : t (zVert F (σ i) true (σ j) false) = zVert F (σ i) false (σ j) true :=
      zVert_t_apply F hσ true false
    have ht11 : t (zVert F (σ i) true (σ j) true) = zVert F (σ i) false (σ j) false :=
      zVert_t_apply F hσ true true
    cases a <;> cases b <;> simp only [Bool.not_false, Bool.not_true]
    · constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1.symm, ?_⟩
        have h' := t.map_rel_iff.mpr h2
        rw [ht01, ht11] at h'
        exact h'.symm
      · rintro ⟨h1, h2⟩
        refine ⟨h1.symm, ?_⟩
        have h' := t.map_rel_iff.mpr h2
        rw [ht00, ht10] at h'
        exact h'.symm
    · constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2.symm⟩
        have h' := t.map_rel_iff.mpr h1
        rw [ht10, ht11] at h'
        exact h'.symm
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2.symm⟩
        have h' := t.map_rel_iff.mpr h1
        rw [ht00, ht01] at h'
        exact h'.symm
    · constructor
      · rintro ⟨h1, h2⟩
        have h1' := t.map_rel_iff.mpr h1
        have h2' := t.map_rel_iff.mpr h2
        rw [ht11, ht10] at h1'
        rw [ht11, ht01] at h2'
        exact ⟨h1', h2'⟩
      · rintro ⟨h1, h2⟩
        have h1' := t.map_rel_iff.mpr h1
        have h2' := t.map_rel_iff.mpr h2
        rw [ht00, ht01] at h1'
        rw [ht00, ht10] at h2'
        exact ⟨h1', h2'⟩
  have h1 : xor (τ j) true = !(xor (τ j) false) := by cases τ j <;> rfl
  have h2 : xor (τ i) true = !(xor (τ i) false) := by cases τ i <;> rfl
  rw [h1, h2]
  exact hgen (xor (τ i) false) (xor (τ j) false)

/-- Induced action of `(σ, τ)` on the `42` `Γ₂(v₀)` orbits. -/
def relabelOrbit (σ : Equiv.Perm (Fin 7)) (τ : Fin 7 → Bool) (u : Fin 42) : Fin 42 :=
  orbitIdxUnord (σ (orbitI u)) (σ (orbitJ u)) (xor (xor (τ (orbitI u)) (τ (orbitJ u))) (orbitSide u))

lemma orbitSet_relabel (F : InvolutionFrame G t) (σ : Equiv.Perm (Fin 7)) (τ : Fin 7 → Bool)
    (u : Fin 42) :
    orbitSet (F.relabel σ τ) u = orbitSet F (relabelOrbit σ τ u) := by
  have hij := orbitI_ne_orbitJ u
  have hσ : σ (orbitI u) ≠ σ (orbitJ u) := fun h => hij (σ.injective h)
  set s' := xor (xor (τ (orbitI u)) (τ (orbitJ u))) (orbitSide u)
  have hLHS : orbitSet (F.relabel σ τ) u = orbitSetPair F (σ (orbitI u)) (σ (orbitJ u)) s' := by
    dsimp only [orbitSet, orbitRep]
    rw [zVert_relabel F σ τ hij, zVert_t_apply F hσ]
    have hx : xor (τ (orbitI u)) false = τ (orbitI u) := by cases τ (orbitI u) <;> rfl
    rw [hx]
    cases hti : τ (orbitI u) <;> cases htj : τ (orbitJ u) <;> cases hs : orbitSide u
    all_goals
      simp [s', hti, htj, hs, orbitSetPair, sameOrbit, oppOrbit, Finset.pair_comm]
  rw [hLHS, orbitSet_eq_orbitSetPair]
  dsimp only [relabelOrbit, orbitIdxUnord]
  rcases lt_or_gt_of_ne hσ with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    have htab := orbitTable_orbitIdx hlt s'
    have hi : orbitI (orbitIdx (σ (orbitI u)) (σ (orbitJ u)) s') = σ (orbitI u) :=
      congrArg Prod.fst htab
    have hj : orbitJ (orbitIdx (σ (orbitI u)) (σ (orbitJ u)) s') = σ (orbitJ u) :=
      congrArg (fun p => p.2.1) htab
    have hs : orbitSide (orbitIdx (σ (orbitI u)) (σ (orbitJ u)) s') = s' :=
      congrArg (fun p => p.2.2) htab
    rw [hi, hj, hs]
  · have hnot : ¬ σ (orbitI u) < σ (orbitJ u) := not_lt.mpr (le_of_lt hgt)
    simp only [hnot, ↓reduceIte]
    have htab := orbitTable_orbitIdx hgt s'
    have hi : orbitI (orbitIdx (σ (orbitJ u)) (σ (orbitI u)) s') = σ (orbitJ u) :=
      congrArg Prod.fst htab
    have hj : orbitJ (orbitIdx (σ (orbitJ u)) (σ (orbitI u)) s') = σ (orbitI u) :=
      congrArg (fun p => p.2.1) htab
    have hs : orbitSide (orbitIdx (σ (orbitJ u)) (σ (orbitI u)) s') = s' :=
      congrArg (fun p => p.2.2) htab
    rw [hi, hj, hs, orbitSetPair_comm F hσ s']

lemma orbitQNat_relabel (F : InvolutionFrame G t) (σ : Equiv.Perm (Fin 7)) (τ : Fin 7 → Bool)
    (u v : Fin 42) :
    orbitQNat (F.relabel σ τ) u v = orbitQNat F (relabelOrbit σ τ u) (relabelOrbit σ τ v) := by
  have hmem : orbitRep (F.relabel σ τ) u ∈ orbitSet F (relabelOrbit σ τ u) := by
    rw [← orbitSet_relabel F σ τ u]; simp [orbitSet]
  simp only [orbitSet, Finset.mem_insert, Finset.mem_singleton] at hmem
  dsimp only [orbitQNat]
  rw [orbitSet_relabel F σ τ v]
  rcases hmem with h | h
  · rw [h]
  · rw [h]; exact orbitQNat_t_rep F (relabelOrbit σ τ u) (relabelOrbit σ τ v)

lemma isOrbitQ2_relabel (F : InvolutionFrame G t) (σ : Equiv.Perm (Fin 7)) (τ : Fin 7 → Bool)
    (u v : Fin 42) :
    IsOrbitQ2 (F.relabel σ τ) u v ↔ IsOrbitQ2 F (relabelOrbit σ τ u) (relabelOrbit σ τ v) := by
  rw [isOrbitQ2_iff_orbitQNat_eq_two, isOrbitQ2_iff_orbitQNat_eq_two, orbitQNat_relabel]

/-- Helper: transport `¬ IsOrbitQ2 ∧ orbitQNat ≤ 1` along any `(σ, τ)` fixing `{0, 1, 2, 3}`. -/
private lemma transport_from_rep (F : InvolutionFrame G t)
    (h01 : IsQ2Pair F 0 1) (h02 : IsQ2Pair F 0 2) (h03 : IsQ2Pair F 0 3)
    (σ : Equiv.Perm (Fin 7)) (τ : Fin 7 → Bool)
    (hfix : σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3)
    {u₀ v₀ u v : Fin 42}
    (hrep : ∀ F' : InvolutionFrame G t,
      IsQ2Pair F' 0 1 → IsQ2Pair F' 0 2 → IsQ2Pair F' 0 3 →
      ¬ IsOrbitQ2 F' u₀ v₀ ∧ orbitQNat F' u₀ v₀ ≤ 1)
    (hu : relabelOrbit σ τ u₀ = u) (hv : relabelOrbit σ τ v₀ = v) :
    ¬ IsOrbitQ2 F u v ∧ orbitQNat F u v ≤ 1 := by
  have h01' : IsQ2Pair (F.relabel σ τ) 0 1 :=
    (isQ2Pair_relabel F σ τ (by decide)).mpr (by rw [hfix.1, hfix.2.1]; exact h01)
  have h02' : IsQ2Pair (F.relabel σ τ) 0 2 :=
    (isQ2Pair_relabel F σ τ (by decide)).mpr (by rw [hfix.1, hfix.2.2.1]; exact h02)
  have h03' : IsQ2Pair (F.relabel σ τ) 0 3 :=
    (isQ2Pair_relabel F σ τ (by decide)).mpr (by rw [hfix.1, hfix.2.2.2]; exact h03)
  obtain ⟨hno, hle⟩ := hrep (F.relabel σ τ) h01' h02' h03'
  rw [isOrbitQ2_relabel, hu, hv] at hno
  rw [orbitQNat_relabel, hu, hv] at hle
  exact ⟨hno, hle⟩

/-- **Wave-28 Main Theorem (`36 / 36` `K_{1,3}`-Global `q₂`-Exclusions on `{6..11} × {36..41}`):**
In ANY Conway-99 graph with involution frame `F` carrying `K_{1,3}` on `(0, 1), (0, 2), (0, 3)`
(zero `M_{0L}`, zero `s12`/`s16` conditioning), **ALL `36 / 36` orbit pairs** `(u, v)` with
`u ∈ {6..11}` (`E(0, {4,5,6})`) and `v ∈ {36..41}` (`E({4,5,6}, {4,5,6})`) satisfy
`¬ IsOrbitQ2 F u v` and `orbitQNat F u v ≤ 1` (`q₂(u, v) = 0`). -/
theorem k13_global_no_q2_all36 (F : InvolutionFrame G t)
    (h01 : IsQ2Pair F 0 1) (h02 : IsQ2Pair F 0 2) (h03 : IsQ2Pair F 0 3)
    (u v : Fin 42) (hu_lo : 6 ≤ u.val) (hu_hi : u.val < 12) (hv_lo : 36 ≤ v.val) :
    ¬ IsOrbitQ2 F u v ∧ orbitQNat F u v ≤ 1 := by
  have hu_cases : u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 := by
    rcases h : u with ⟨uv, _⟩; rw [h] at hu_lo hu_hi; dsimp at hu_lo hu_hi; interval_cases uv <;> simp
  have hv_cases : v = 36 ∨ v = 37 ∨ v = 38 ∨ v = 39 ∨ v = 40 ∨ v = 41 := by
    rcases h : v with ⟨vv, hvv⟩; rw [h] at hv_lo; dsimp at hv_lo; interval_cases vv <;> simp
  let τ36 : Bool → Bool → Fin 7 → Bool := fun su sv i =>
    if i = 6 then su else if i = 5 then sv else false
  let τ38 : Bool → Bool → Fin 7 → Bool := fun su sv i =>
    if i = 6 then su else if i = 4 then xor su sv else false
  let σ_id : Equiv.Perm (Fin 7) := Equiv.refl _
  let σ_45 : Equiv.Perm (Fin 7) := Equiv.swap 4 5
  let σ_56 : Equiv.Perm (Fin 7) := Equiv.swap 5 6
  let σ_46 : Equiv.Perm (Fin 7) := Equiv.swap 4 6
  let σ_56_46 : Equiv.Perm (Fin 7) := (Equiv.swap 5 6).trans (Equiv.swap 4 6)
  let σ_46_56 : Equiv.Perm (Fin 7) := (Equiv.swap 4 6).trans (Equiv.swap 5 6)
  have hfix_id : σ_id 0 = 0 ∧ σ_id 1 = 1 ∧ σ_id 2 = 2 ∧ σ_id 3 = 3 := by decide
  have hfix_45 : σ_45 0 = 0 ∧ σ_45 1 = 1 ∧ σ_45 2 = 2 ∧ σ_45 3 = 3 := by decide
  have hfix_56 : σ_56 0 = 0 ∧ σ_56 1 = 1 ∧ σ_56 2 = 2 ∧ σ_56 3 = 3 := by decide
  have hfix_46 : σ_46 0 = 0 ∧ σ_46 1 = 1 ∧ σ_46 2 = 2 ∧ σ_46 3 = 3 := by decide
  have hfix_56_46 : σ_56_46 0 = 0 ∧ σ_56_46 1 = 1 ∧ σ_56_46 2 = 2 ∧ σ_56_46 3 = 3 := by decide
  have hfix_46_56 : σ_46_56 0 = 0 ∧ σ_46_56 1 = 1 ∧ σ_46_56 2 = 2 ∧ σ_46_56 3 = 3 := by decide
  rcases hu_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl
  -- u = 6 (0,4,F)
  · exact transport_from_rep F h01 h02 h03 σ_46_56 (τ38 false false) hfix_46_56 k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_46_56 (τ38 false true)  hfix_46_56 k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_46    (τ38 false false) hfix_46    k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_46    (τ38 false true)  hfix_46    k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_46    (τ36 false false) hfix_46    k13_global_no_q2_10_36 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_46    (τ36 false true)  hfix_46    k13_global_no_q2_10_36 (by decide) (by decide)
  -- u = 7 (0,4,T)
  · exact transport_from_rep F h01 h02 h03 σ_46_56 (τ38 true  false) hfix_46_56 k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_46_56 (τ38 true  true)  hfix_46_56 k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_46    (τ38 true  false) hfix_46    k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_46    (τ38 true  true)  hfix_46    k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_46    (τ36 true  false) hfix_46    k13_global_no_q2_10_36 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_46    (τ36 true  true)  hfix_46    k13_global_no_q2_10_36 (by decide) (by decide)
  -- u = 8 (0,5,F)
  · exact transport_from_rep F h01 h02 h03 σ_56    (τ38 false false) hfix_56    k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_56    (τ38 false true)  hfix_56    k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_56    (τ36 false false) hfix_56    k13_global_no_q2_10_36 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_56    (τ36 false true)  hfix_56    k13_global_no_q2_10_36 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_56_46 (τ38 false false) hfix_56_46 k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_56_46 (τ38 false true)  hfix_56_46 k13_global_no_q2_10_38 (by decide) (by decide)
  -- u = 9 (0,5,T)
  · exact transport_from_rep F h01 h02 h03 σ_56    (τ38 true  false) hfix_56    k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_56    (τ38 true  true)  hfix_56    k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_56    (τ36 true  false) hfix_56    k13_global_no_q2_10_36 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_56    (τ36 true  true)  hfix_56    k13_global_no_q2_10_36 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_56_46 (τ38 true  false) hfix_56_46 k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_56_46 (τ38 true  true)  hfix_56_46 k13_global_no_q2_10_38 (by decide) (by decide)
  -- u = 10 (0,6,F)
  · exact transport_from_rep F h01 h02 h03 σ_id    (τ36 false false) hfix_id    k13_global_no_q2_10_36 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_id    (τ36 false true)  hfix_id    k13_global_no_q2_10_36 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_id    (τ38 false false) hfix_id    k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_id    (τ38 false true)  hfix_id    k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_45    (τ38 false false) hfix_45    k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_45    (τ38 false true)  hfix_45    k13_global_no_q2_10_38 (by decide) (by decide)
  -- u = 11 (0,6,T)
  · exact transport_from_rep F h01 h02 h03 σ_id    (τ36 true  false) hfix_id    k13_global_no_q2_10_36 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_id    (τ36 true  true)  hfix_id    k13_global_no_q2_10_36 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_id    (τ38 true  false) hfix_id    k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_id    (τ38 true  true)  hfix_id    k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_45    (τ38 true  false) hfix_45    k13_global_no_q2_10_38 (by decide) (by decide)
  · exact transport_from_rep F h01 h02 h03 σ_45    (τ38 true  true)  hfix_45    k13_global_no_q2_10_38 (by decide) (by decide)

/-- **Coordinate-Free `K_{1,3} ⊆ G_{L₂(3)}` Exclusion Theorem (`36 / 36` `E(c, R) × E(R, R)` Pairs):**
Whenever `l23PairGraph F` contains ANY `K_{1,3}` star with center `c : Fin 7` and `3` pairwise
distinct leaves `l₁, l₂, l₃`, let `R = Fin 7 \ {c, l₁, l₂, l₃}` (`|R| = 3`). Then for EVERY
`r ∈ R`, EVERY distinct `a, b ∈ R` (`a ≠ b`), and ALL `4` orbit-side combinations `su, sv : Bool`,
the `q₂`-partner of `zVert F c false r su` is NEVER `orbitSetPair F a b sv` (i.e., all `36 / 36`
pairs in `E(c, R) × E(R, R)` have `q₂ = 0`). -/
theorem k13_subgraph_no_q2_all36 (F : InvolutionFrame G t)
    {c l₁ l₂ l₃ : Fin 7}
    (hl12 : l₁ ≠ l₂) (hl13 : l₁ ≠ l₃) (hl23 : l₂ ≠ l₃)
    (he1 : (l23PairGraph F).Adj c l₁)
    (he2 : (l23PairGraph F).Adj c l₂)
    (he3 : (l23PairGraph F).Adj c l₃)
    {r a b : Fin 7}
    (hr : r ∉ ({c, l₁, l₂, l₃} : Finset (Fin 7)))
    (ha : a ∉ ({c, l₁, l₂, l₃} : Finset (Fin 7)))
    (hb : b ∉ ({c, l₁, l₂, l₃} : Finset (Fin 7)))
    (hab : a ≠ b) (su sv : Bool) :
    q2 G t (zVert F c false r su) ≠ orbitSetPair F a b sv := by
  let S : Finset (Fin 7) := {c, l₁, l₂, l₃}
  have hc1 : c ≠ l₁ := he1.1
  have hc2 : c ≠ l₂ := he2.1
  have hc3 : c ≠ l₃ := he3.1
  have hS_card : S.card = 4 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [hc1, hc2, hc3]),
        Finset.card_insert_of_notMem (by simp [hl12, hl13]),
        Finset.card_pair hl23]
  let R : Finset (Fin 7) := Finset.univ \ S
  have hR_card : R.card = 3 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin, hS_card] at h
    change R.card + 4 = 7 at h; omega
  let eR : Fin 3 ≃ {x : Fin 7 // x ∈ R} := (R.equivFinOfCardEq hR_card).symm
  let f : Fin 7 → Fin 7 := fun i =>
    match i.val with
    | 0 => c
    | 1 => l₁
    | 2 => l₂
    | 3 => l₃
    | 4 => (eR 0).1
    | 5 => (eR 1).1
    | _ => (eR 2).1
  have hf_notS : ∀ k : Fin 3, (eR k).1 ∉ S := fun k => (Finset.mem_sdiff.mp (eR k).2).2
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hneR : ∀ k : Fin 3, (eR k).1 ≠ c ∧ (eR k).1 ≠ l₁ ∧ (eR k).1 ≠ l₂ ∧ (eR k).1 ≠ l₃ := by
      intro k
      have hm := hf_notS k
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact hm
    fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢
    all_goals first
      | exact absurd hij hc1 | exact absurd hij.symm hc1
      | exact absurd hij hc2 | exact absurd hij.symm hc2
      | exact absurd hij hc3 | exact absurd hij.symm hc3
      | exact absurd hij hl12 | exact absurd hij.symm hl12
      | exact absurd hij hl13 | exact absurd hij.symm hl13
      | exact absurd hij hl23 | exact absurd hij.symm hl23
      | exact absurd hij (hneR _).1.symm | exact absurd hij (hneR _).1
      | exact absurd hij (hneR _).2.1.symm | exact absurd hij (hneR _).2.1
      | exact absurd hij (hneR _).2.2.1.symm | exact absurd hij (hneR _).2.2.1
      | exact absurd hij (hneR _).2.2.2.symm | exact absurd hij (hneR _).2.2.2
      | (have hEq := eR.injective (Subtype.ext hij); simp at hEq)
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ0 : σ 0 = c := rfl
  have hσ1 : σ 1 = l₁ := rfl
  have hσ2 : σ 2 = l₂ := rfl
  have hσ3 : σ 3 = l₃ := rfl
  let F' : InvolutionFrame G t := F.relabel σ (fun _ => false)
  have h01' : IsQ2Pair F' 0 1 :=
    (isQ2Pair_relabel F σ (fun _ => false) (by decide)).mpr (by rw [hσ0, hσ1]; exact he1.2)
  have h02' : IsQ2Pair F' 0 2 :=
    (isQ2Pair_relabel F σ (fun _ => false) (by decide)).mpr (by rw [hσ0, hσ2]; exact he2.2)
  have h03' : IsQ2Pair F' 0 3 :=
    (isQ2Pair_relabel F σ (fun _ => false) (by decide)).mpr (by rw [hσ0, hσ3]; exact he3.2)
  let r' : Fin 7 := σ.symm r
  let a' : Fin 7 := σ.symm a
  let b' : Fin 7 := σ.symm b
  have hpre_ge4 : ∀ x : Fin 7, x ∉ S → 4 ≤ (σ.symm x).val := by
    intro x hx
    by_contra hlt
    have hlt' : (σ.symm x).val < 4 := Nat.lt_of_not_le hlt
    have hcases : σ.symm x = 0 ∨ σ.symm x = 1 ∨ σ.symm x = 2 ∨ σ.symm x = 3 := by
      rcases h : σ.symm x with ⟨v, _⟩; rw [h] at hlt'; dsimp at hlt'; interval_cases v <;> simp
    apply hx
    have hxeq : x = σ (σ.symm x) := (σ.apply_symm_apply x).symm
    rcases hcases with h | h | h | h <;> rw [hxeq, h]
    · exact Finset.mem_insert.mpr (Or.inl hσ0)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl hσ1)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl hσ2)))))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hσ3))))))
  have hr'_ge4 : 4 ≤ r'.val := hpre_ge4 r hr
  have ha'_ge4 : 4 ≤ a'.val := hpre_ge4 a ha
  have hb'_ge4 : 4 ≤ b'.val := hpre_ge4 b hb
  have hab' : a' ≠ b' := fun h => hab (σ.symm.injective h)
  let u : Fin 42 := orbitIdx 0 r' su
  let v : Fin 42 := orbitIdxUnord a' b' sv
  have hu_bounds : 6 ≤ u.val ∧ u.val < 12 := by
    have hr'_cases : r' = 4 ∨ r' = 5 ∨ r' = 6 := by
      rcases h : r' with ⟨rv, hrv⟩; rw [h] at hr'_ge4; dsimp at hr'_ge4; interval_cases rv <;> simp
    rcases hr'_cases with h | h | h <;> cases su <;> simp [u, h, orbitIdx]
  have hv_bounds : 36 ≤ v.val := by
    have ha'_cases : a' = 4 ∨ a' = 5 ∨ a' = 6 := by
      rcases h : a' with ⟨av, hav⟩; rw [h] at ha'_ge4; dsimp at ha'_ge4; interval_cases av <;> simp
    have hb'_cases : b' = 4 ∨ b' = 5 ∨ b' = 6 := by
      rcases h : b' with ⟨bv, hbv⟩; rw [h] at hb'_ge4; dsimp at hb'_ge4; interval_cases bv <;> simp
    rcases ha'_cases with ha' | ha' | ha' <;> rcases hb'_cases with hb' | hb' | hb'
    all_goals first
      | exact absurd (ha'.trans hb'.symm) hab'
      | (cases sv <;> simp [v, ha', hb', orbitIdxUnord, orbitIdx])
  have hno := (k13_global_no_q2_all36 F' h01' h02' h03' u v hu_bounds.1 hu_bounds.2 hv_bounds).1
  have h0r' : (0 : Fin 7) < r' := by
    change 0 < r'.val; omega
  have hu_tab : orbitTable u = (0, r', su) := orbitTable_orbitIdx h0r' su
  have hrep_eq : orbitRep F' u = zVert F c false r su := by
    have hi : orbitI u = 0 := congrArg Prod.fst hu_tab
    have hj : orbitJ u = r' := congrArg (fun p => p.2.1) hu_tab
    have hs : orbitSide u = su := congrArg (fun p => p.2.2) hu_tab
    dsimp only [orbitRep, F']
    rw [hi, hj, hs, zVert_relabel F σ (fun _ => false) (ne_of_lt h0r')]
    simp [hσ0, r']
  have hset_eq : orbitSet F' v = orbitSetPair F a b sv := by
    rw [orbitSet_eq_orbitSetPair]
    dsimp only [v, orbitIdxUnord]
    rcases lt_or_gt_of_ne hab' with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      have htab := orbitTable_orbitIdx hlt sv
      have hi : orbitI (orbitIdx a' b' sv) = a' := congrArg Prod.fst htab
      have hj : orbitJ (orbitIdx a' b' sv) = b' := congrArg (fun p => p.2.1) htab
      have hs : orbitSide (orbitIdx a' b' sv) = sv := congrArg (fun p => p.2.2) htab
      rw [hi, hj, hs]
      cases sv <;> simp only [orbitSetPair, Bool.false_eq_true, ↓reduceIte, sameOrbit, oppOrbit, F'] <;>
        rw [zVert_relabel F σ (fun _ => false) hab', zVert_relabel F σ (fun _ => false) hab'] <;>
        simp [a', b']
    · have hnot : ¬ a' < b' := not_lt.mpr (le_of_lt hgt)
      simp only [hnot, ↓reduceIte]
      have htab := orbitTable_orbitIdx hgt sv
      have hi : orbitI (orbitIdx b' a' sv) = b' := congrArg Prod.fst htab
      have hj : orbitJ (orbitIdx b' a' sv) = a' := congrArg (fun p => p.2.1) htab
      have hs : orbitSide (orbitIdx b' a' sv) = sv := congrArg (fun p => p.2.2) htab
      rw [hi, hj, hs, orbitSetPair_comm F' hab'.symm sv]
      cases sv <;> simp only [orbitSetPair, Bool.false_eq_true, ↓reduceIte, sameOrbit, oppOrbit, F'] <;>
        rw [zVert_relabel F σ (fun _ => false) hab', zVert_relabel F σ (fun _ => false) hab'] <;>
        simp [a', b']
  intro hq
  apply hno
  change q2 G t (orbitRep F' u) = orbitSet F' v
  rw [hrep_eq, hset_eq]
  exact hq

end SymmetryTransport

end Graphs.Conway99
