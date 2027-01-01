import Graphs.Conway99.K13MPlusKernel
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wave-30 Conway-99 `p = 2` Exact Forest Kernel Equations & Pure-`ℚ` Rank Law

Formalizes the Wave-30 `p = 2` involution-frame forest kernel equations and exact pure-`ℚ`
linear-algebra rank law (`moore57/conway99/p2/runs/wave30_ker/FINDINGS.md`,
`wave30_forest_ker.py`, `verify_wave30.py`) — **zero floating point, zero `861 × 861` matrix
brute force, zero `native_decide`, zero extra axioms**:

1. **General Forest `F1` / `Z0` / `F2` Soundness (`p2_forest_ker_equations_sound`)**:
   For **ANY** Conway-99 involution frame `F : InvolutionFrame G t` and **ANY** edge subset
   `E : Finset (Fin 21)` of `l23PairGraph F`:
   - Every `e ∈ E` satisfies the `L₂(3)` pin `Q(u₀(e), u₁(e)) = 2`;
   - **Family 1 (`F1`) & Zero-pairs (`Z0`):** for every `e ∈ E` and `w ∉ fOrbs E`,
     `Q(u₀(e), w) + Q(u₁(e), w) = if edgeDisj e (orbEdge w) then 1 else 0`;
   - **Family 2 (`F2`):** for every `a : Fin 7` incident to `E` and `v ∉ fOrbs E` not touching `a`,
     `∑_{u ∈ remOrbs E a} Q(u, v) = 4 - |{e ∈ E : a ∈ e ∧ otherEnd(e, a) ∉ v}|`.
2. **Exact `861`-Variable `QSpace ≃ₗ[ℚ] Sym21 × Hollow21 × Sym0_21` Decomposition & Base Rank `273`
   (`p2_qspace_base_rank_273`)**:
   Decomposes the `861`-dimensional space `QSpace` of symmetric hollow `42 × 42` matrices over `ℚ`
   into the `231`-dim symmetric twin-sum block `X ∈ Sym(E(K₇))`, the `420`-dim decoupled twin-diff
   block `Y ∈ Hollow(E(K₇))` (`21` independent `20`-dim blocks), and the `210`-dim unconstrained
   `DD` block `Z ∈ Sym₀(E(K₇))`, proving:
   - `finrank ℚ QSpace = 861`,
   - `finrank ℚ (QSpace ⧸ subAq) = 273` (`126` from `Sym(E(K₇)) / Sym(ker B)` + `147 = 21 × 7`
     from `Y`).
3. **Conceptual Pure-`ℚ` Star-Forest Rank Law (`p2_star_forest_rank_law`)**:
   For **ANY** `K₃/P₄`-free forest `E` on `Fin 7` (`IsK3P4FreeForest E`, proved equivalent to no
   `K₃` and no `P₄`) with `E.card ≤ 5` and `∀ a, edgeDeg E a ≤ 4` (covering `empty`, all `9`
   Wave-30 forests, and `K_{1,4}`):
   - `sysRank (subAb E) = 273 + E.card`;
   - `subAb E ⊓ subF1 E ⊓ subF2 E ⊓ subZ0 E = subAb E ⊓ subF1 E ⊓ subZ0 E` (`F2` is algebraically
     redundant modulo `Ab + F1 + Z0`);
   - **`Δrank_all(E) = sysRank (subAll E) - sysRank (subAb E) = 3 * E.card * (23 - E.card) / 2`**
     (splitting cleanly into `|E|(27 - |E|)/2` from `Sym` and `|E|(21 - |E|)` from `Y`);
   - **`Z0` Rank Gap:**
     **`sysRank (subAll E) - sysRank (subF1F2 E) = ∑ a : Fin 7, (edgeDeg E a).choose 2`**
     (proving `0` gap in the `Sym` block via the `3`-line `-t = +t ⇒ t = 0` symmetry argument,
     and exact gap `+1` per cherry `e' ∉ E` in the `Y` block!).
4. **Exact Wave-30 `9`-Forest Verification (`p2_wave30_nine_forests_table`)**:
   Instantiates exact `(n_f1, n_z0, n_f2, rk_base, rk_f1_f2, rk_all, Δrank_all, z0_gap)` across
   all `9` nonempty `K₃/P₄`-free `7`-vertex forests (`K2, P3, 2K2, K13, P3_K2, 3K2, K13_K2, 2P3,
   K13_P3`).
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: `Fin 21` (`K₇` Edges) ↔ `Fin 42` Orbit Indexing & Star Forests -/

section Edge21Primitives

/-- Twin-pair edge index `e : Fin 21` of orbit `u : Fin 42` (`u = 2e + s`). -/
def orbEdge (u : Fin 42) : Fin 21 := ⟨u.val / 2, by omega⟩

/-- Side bit of orbit `u : Fin 42` (`false` for even, `true` for odd). -/
def orbSideBool (u : Fin 42) : Bool := u.val % 2 == 1

/-- Canonical `Fin 42` orbit index of `(e : Fin 21, s : Bool)`. -/
def orbPair (e : Fin 21) (s : Bool) : Fin 42 :=
  ⟨2 * e.val + if s then 1 else 0, by cases s <;> dsimp <;> omega⟩

/-- Lower vertex `i < j` of `K₇`-edge `e : Fin 21`. -/
def edgeI (e : Fin 21) : Fin 7 := orbitI (orbPair e false)

/-- Upper vertex `i < j` of `K₇`-edge `e : Fin 21`. -/
def edgeJ (e : Fin 21) : Fin 7 := orbitJ (orbPair e false)

/-- Whether vertex `i : Fin 7` is an endpoint of `K₇`-edge `e : Fin 21`. -/
def edgeTouch (i : Fin 7) (e : Fin 21) : Bool :=
  (edgeI e == i) || (edgeJ e == i)

/-- Whether two `K₇`-edges `e₁, e₂ : Fin 21` are vertex-disjoint. -/
def edgeDisj (e₁ e₂ : Fin 21) : Bool :=
  !edgeTouch (edgeI e₁) e₂ && !edgeTouch (edgeJ e₁) e₂

/-- Canonical `Fin 21` edge index for any distinct pair `a ≠ b : Fin 7`. -/
def edgeOfPair (a b : Fin 7) : Fin 21 :=
  orbEdge (orbitIdxUnord a b false)

/-- Other endpoint of `e : Fin 21` when `a` is one of its endpoints. -/
def edgeOther (e : Fin 21) (a : Fin 7) : Fin 7 :=
  if edgeI e = a then edgeJ e else edgeI e

/-- Degree of vertex `a : Fin 7` in an edge set `E : Finset (Fin 21)`. -/
def edgeDeg (E : Finset (Fin 21)) (a : Fin 7) : ℕ :=
  (E.filter fun e => edgeTouch a e = true).card

/-- `Fin 42` orbits belonging to an edge set `E : Finset (Fin 21)`. -/
def forestOrbs (E : Finset (Fin 21)) : Finset (Fin 42) :=
  Finset.univ.filter fun u : Fin 42 => orbEdge u ∈ E

/-- Remaining `Fin 42` orbits touching vertex `a : Fin 7` outside `E`. -/
def forestRemOrbs (E : Finset (Fin 21)) (a : Fin 7) : Finset (Fin 42) :=
  Finset.univ.filter fun u : Fin 42 => orbitTouch a u = true ∧ orbEdge u ∉ E

/-- A `K₃/P₄`-free forest (equivalently, star forest) on `Fin 7`: every edge has at least one
degree-`1` endpoint. -/
abbrev IsK3P4FreeForest (E : Finset (Fin 21)) : Prop :=
  ∀ e ∈ E, edgeDeg E (edgeI e) = 1 ∨ edgeDeg E (edgeJ e) = 1

/-- Set of cherries `e' ∉ E` whose endpoints share a common `E`-neighbor. -/
def forestCherries (E : Finset (Fin 21)) : Finset (Fin 21) :=
  Finset.univ.filter fun e' : Fin 21 =>
    e' ∉ E ∧ ∃ a : Fin 7, a ≠ edgeI e' ∧ a ≠ edgeJ e' ∧
      edgeOfPair a (edgeI e') ∈ E ∧ edgeOfPair a (edgeJ e') ∈ E

/-- Bijection `Fin 42 ≃ Fin 21 × Bool`. -/
def orbEquiv : Fin 42 ≃ Fin 21 × Bool where
  toFun u := (orbEdge u, orbSideBool u)
  invFun p := orbPair p.1 p.2
  left_inv := by decide
  right_inv := by decide

private lemma orbPair_orbEdge_orbSideBool (u : Fin 42) :
    orbPair (orbEdge u) (orbSideBool u) = u := by
  revert u; decide

private lemma orbEdge_orbPair (e : Fin 21) (s : Bool) : orbEdge (orbPair e s) = e := by
  revert e s; decide

private lemma orbSideBool_orbPair (e : Fin 21) (s : Bool) : orbSideBool (orbPair e s) = s := by
  revert e s; decide

private lemma edgeI_lt_edgeJ (e : Fin 21) : edgeI e < edgeJ e := by
  revert e; decide

private lemma edgeI_ne_edgeJ (e : Fin 21) : edgeI e ≠ edgeJ e :=
  ne_of_lt (edgeI_lt_edgeJ e)

private lemma orbitTouch_eq_edgeTouch (i : Fin 7) (u : Fin 42) :
    orbitTouch i u = edgeTouch i (orbEdge u) := by
  revert i u; decide

private lemma orbitTouch_orbPair (i : Fin 7) (e : Fin 21) (s : Bool) :
    orbitTouch i (orbPair e s) = edgeTouch i e := by
  rw [orbitTouch_eq_edgeTouch, orbEdge_orbPair]

private lemma orbPair_eq_orbitIdxUnord (e : Fin 21) (s : Bool) :
    orbPair e s = orbitIdxUnord (edgeI e) (edgeJ e) s := by
  revert e s; decide

private lemma edgeTouch_iff (i : Fin 7) (e : Fin 21) :
    edgeTouch i e = true ↔ edgeI e = i ∨ edgeJ e = i := by
  revert i e; decide

private lemma edgeDisj_iff (e₁ e₂ : Fin 21) :
    edgeDisj e₁ e₂ = true ↔
      edgeTouch (edgeI e₁) e₂ = false ∧ edgeTouch (edgeJ e₁) e₂ = false := by
  revert e₁ e₂; decide

private lemma edgeDisj_symm (e₁ e₂ : Fin 21) : edgeDisj e₁ e₂ = edgeDisj e₂ e₁ := by
  revert e₁ e₂; decide

private lemma edgeDisj_self_false (e : Fin 21) : edgeDisj e e = false := by
  revert e; decide

private lemma edgeTouch_edgeOfPair {a b : Fin 7} (hab : a ≠ b) :
    edgeTouch a (edgeOfPair a b) = true ∧ edgeTouch b (edgeOfPair a b) = true :=
  (by decide : ∀ x y : Fin 7, x ≠ y →
    edgeTouch x (edgeOfPair x y) = true ∧ edgeTouch y (edgeOfPair x y) = true) a b hab

private lemma edgeOfPair_symm (a b : Fin 7) : edgeOfPair a b = edgeOfPair b a := by
  revert a b; decide

private lemma edge_eq_edgeOfPair {e : Fin 21} {a b : Fin 7} (hab : a ≠ b)
    (ha : edgeTouch a e = true) (hb : edgeTouch b e = true) :
    e = edgeOfPair a b :=
  (by decide : ∀ x : Fin 21, ∀ u v : Fin 7, u ≠ v →
    edgeTouch u x = true → edgeTouch v x = true → x = edgeOfPair u v) e a b hab ha hb

private lemma edgeTouch_other {e : Fin 21} {a : Fin 7} (ha : edgeTouch a e = true) :
    edgeOther e a ≠ a ∧ edgeTouch (edgeOther e a) e = true ∧ e = edgeOfPair a (edgeOther e a) :=
  (by decide : ∀ x : Fin 21, ∀ u : Fin 7, edgeTouch u x = true →
    edgeOther x u ≠ u ∧ edgeTouch (edgeOther x u) x = true ∧ x = edgeOfPair u (edgeOther x u))
    e a ha

private lemma edgeTouch_eq_iff_mem {e : Fin 21} {a b : Fin 7} (hab : a ≠ b)
    (ha : edgeTouch a e = true) (hb : edgeTouch b e = true) (k : Fin 7) :
    edgeTouch k e = true ↔ k = a ∨ k = b :=
  (by decide : ∀ x : Fin 21, ∀ u v : Fin 7, u ≠ v →
    edgeTouch u x = true → edgeTouch v x = true → ∀ w : Fin 7,
      edgeTouch w x = true ↔ w = u ∨ w = v) e a b hab ha hb k

private lemma edgeTouch_count (e : Fin 21) :
    (Finset.univ.filter fun i : Fin 7 => edgeTouch i e = true).card = 2 := by
  revert e; decide

private lemma orbPair_inj {e₁ e₂ : Fin 21} {s₁ s₂ : Bool}
    (h : orbPair e₁ s₁ = orbPair e₂ s₂) : e₁ = e₂ ∧ s₁ = s₂ := by
  have := orbEquiv.symm.injective (show orbEquiv.symm (e₁, s₁) = orbEquiv.symm (e₂, s₂) from h)
  exact Prod.mk.inj this

/-- Exact characterization: `IsK3P4FreeForest E` holds iff `E` contains neither a triangle `K₃`
nor a `3`-edge path `P₄`. -/
theorem isK3P4FreeForest_iff_no_k3_no_p4 (E : Finset (Fin 21)) :
    IsK3P4FreeForest E ↔
      (∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
        ¬ (edgeOfPair a b ∈ E ∧ edgeOfPair b c ∈ E ∧ edgeOfPair a c ∈ E)) ∧
      (∀ a b c d : Fin 7, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ¬ (edgeOfPair a b ∈ E ∧ edgeOfPair b c ∈ E ∧ edgeOfPair c d ∈ E)) := by
  have hdeg_ge2 : ∀ {u v w : Fin 7}, u ≠ v → u ≠ w → v ≠ w →
      edgeOfPair u v ∈ E → edgeOfPair u w ∈ E → 2 ≤ edgeDeg E u := by
    intro u v w huv huw hvw h1 h2
    have hne : edgeOfPair u v ≠ edgeOfPair u w := by
      intro heq
      have htw := (edgeTouch_edgeOfPair huw).2
      rw [← heq] at htw
      rcases (edgeTouch_eq_iff_mem huv (edgeTouch_edgeOfPair huv).1 (edgeTouch_edgeOfPair huv).2 w).mp
        htw with rfl | rfl
      · exact huw rfl
      · exact hvw.symm rfl
    have hsub : ({edgeOfPair u v, edgeOfPair u w} : Finset (Fin 21)) ⊆
        E.filter (fun e => edgeTouch u e = true) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h1, (edgeTouch_edgeOfPair huv).1⟩
      · exact Finset.mem_filter.mpr ⟨h2, (edgeTouch_edgeOfPair huw).1⟩
    calc 2 = ({edgeOfPair u v, edgeOfPair u w} : Finset (Fin 21)).card := (Finset.card_pair hne).symm
      _ ≤ edgeDeg E u := Finset.card_le_card hsub
  constructor
  · intro hF
    refine ⟨?_, ?_⟩
    · intro a b c hab hac hbc ⟨h1, h2, h3⟩
      have ha2 : 2 ≤ edgeDeg E a := hdeg_ge2 hab hac hbc h1 h3
      have hb2 : 2 ≤ edgeDeg E b := hdeg_ge2 hab.symm hbc hac
        (by rwa [edgeOfPair_symm]) h2
      have hab_e := hF (edgeOfPair a b) h1
      have hta := (edgeTouch_edgeOfPair hab).1
      have htb := (edgeTouch_edgeOfPair hab).2
      rcases hab_e with hi | hj
      · rcases (edgeTouch_eq_iff_mem hab hta htb (edgeI (edgeOfPair a b))).mp
            ((edgeTouch_iff _ _).mpr (Or.inl rfl)) with h | h <;> rw [h] at hi <;> omega
      · rcases (edgeTouch_eq_iff_mem hab hta htb (edgeJ (edgeOfPair a b))).mp
            ((edgeTouch_iff _ _).mpr (Or.inr rfl)) with h | h <;> rw [h] at hj <;> omega
    · intro a b c d hab hac had hbc hbd hcd ⟨h1, h2, h3⟩
      have hb2 : 2 ≤ edgeDeg E b := hdeg_ge2 hab.symm hbc hac
        (by rwa [edgeOfPair_symm]) h2
      have hc2 : 2 ≤ edgeDeg E c := hdeg_ge2 hbc.symm hcd hbd
        (by rwa [edgeOfPair_symm]) h3
      have hbc_e := hF (edgeOfPair b c) h2
      have htb := (edgeTouch_edgeOfPair hbc).1
      have htc := (edgeTouch_edgeOfPair hbc).2
      rcases hbc_e with hi | hj
      · rcases (edgeTouch_eq_iff_mem hbc htb htc (edgeI (edgeOfPair b c))).mp
            ((edgeTouch_iff _ _).mpr (Or.inl rfl)) with h | h <;> rw [h] at hi <;> omega
      · rcases (edgeTouch_eq_iff_mem hbc htb htc (edgeJ (edgeOfPair b c))).mp
            ((edgeTouch_iff _ _).mpr (Or.inr rfl)) with h | h <;> rw [h] at hj <;> omega
  · rintro ⟨hnok3, hnop4⟩ e he
    by_contra hboth
    push Not at hboth
    have hi_in : e ∈ E.filter (fun x => edgeTouch (edgeI e) x = true) :=
      Finset.mem_filter.mpr ⟨he, (edgeTouch_iff _ _).mpr (Or.inl rfl)⟩
    have hj_in : e ∈ E.filter (fun x => edgeTouch (edgeJ e) x = true) :=
      Finset.mem_filter.mpr ⟨he, (edgeTouch_iff _ _).mpr (Or.inr rfl)⟩
    have hdi_pos : 1 ≤ edgeDeg E (edgeI e) := Finset.card_pos.mpr ⟨e, hi_in⟩
    have hdj_pos : 1 ≤ edgeDeg E (edgeJ e) := Finset.card_pos.mpr ⟨e, hj_in⟩
    have hdi2 : 2 ≤ edgeDeg E (edgeI e) := by omega
    have hdj2 : 2 ≤ edgeDeg E (edgeJ e) := by omega
    obtain ⟨e1, he1_in, he1_ne⟩ :=
      Finset.exists_mem_ne (by exact hdi2) e
    obtain ⟨e2, he2_in, he2_ne⟩ :=
      Finset.exists_mem_ne (by exact hdj2) e
    obtain ⟨he1E, he1t⟩ := Finset.mem_filter.mp he1_in
    obtain ⟨he2E, he2t⟩ := Finset.mem_filter.mp he2_in
    set b := edgeI e
    set c := edgeJ e
    have hbc : b ≠ c := edgeI_ne_edgeJ e
    have he_eq : e = edgeOfPair b c :=
      edge_eq_edgeOfPair hbc ((edgeTouch_iff _ _).mpr (Or.inl rfl))
        ((edgeTouch_iff _ _).mpr (Or.inr rfl))
    obtain ⟨hab, _, he1_eq⟩ := edgeTouch_other he1t
    obtain ⟨hdc, _, he2_eq⟩ := edgeTouch_other he2t
    have hac : edgeOther e1 b ≠ c := by
      intro h; apply he1_ne
      rw [he1_eq, h, ← he_eq]
    have hbd : b ≠ edgeOther e2 c := by
      intro h; apply he2_ne
      rw [he2_eq, ← h, edgeOfPair_symm, ← he_eq]
    have h1 : edgeOfPair (edgeOther e1 b) b ∈ E := by rwa [edgeOfPair_symm, ← he1_eq]
    have h2 : edgeOfPair b c ∈ E := by rwa [← he_eq]
    have h3 : edgeOfPair c (edgeOther e2 c) ∈ E := by rwa [← he2_eq]
    by_cases had : edgeOther e1 b = edgeOther e2 c
    · exact hnok3 (edgeOther e1 b) b c hab hac hbc
        ⟨h1, h2, by rw [had, edgeOfPair_symm]; exact h3⟩
    · exact hnop4 (edgeOther e1 b) b c (edgeOther e2 c) hab hac had hbc hbd hdc.symm
        ⟨h1, h2, h3⟩

end Edge21Primitives

/-! ### Section 2: General Forest `F1`, `Z0`, `F2` Soundness on Any `InvolutionFrame G t` -/

section ForestSoundness

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {t : G ≃g G}

/-- **Wave-30 General Forest `F1` / `Z0` / `F2` Soundness Theorem:**
For **ANY** Conway-99 involution frame `F : InvolutionFrame G t` and **ANY** edge subset
`E : Finset (Fin 21)` of `l23PairGraph F` (`∀ e ∈ E, IsQ2Pair F (edgeI e) (edgeJ e)`):
1. **Pins (`|E|`):** `∀ e ∈ E, orbitQ F (orbPair e false) (orbPair e true) = 2`;
2. **Family 1 (`F1`) & Zero-pairs (`Z0`):** for every `e ∈ E` and `w ∉ forestOrbs E`,
   `orbitQ F (orbPair e false) w + orbitQ F (orbPair e true) w = if edgeDisj e (orbEdge w) then 1 else 0`;
3. **Family 2 (`F2`):** for every `a : Fin 7` incident to `E` and every `v ∉ forestOrbs E` with
   `orbitTouch a v = false`,
   `∑ u ∈ forestRemOrbs E a, orbitQ F u v = 4 - ((E.filter fun e => edgeTouch a e && !orbitTouch (edgeOther e a) v).card : ℤ)`. -/
theorem p2_forest_ker_equations_sound (F : InvolutionFrame G t) (E : Finset (Fin 21))
    (hE : ∀ e ∈ E, IsQ2Pair F (edgeI e) (edgeJ e)) :
    (∀ e ∈ E, orbitQ F (orbPair e false) (orbPair e true) = 2) ∧
    (∀ e ∈ E, ∀ w : Fin 42, w ∉ forestOrbs E →
      orbitQ F (orbPair e false) w + orbitQ F (orbPair e true) w =
        if edgeDisj e (orbEdge w) then 1 else 0) ∧
    (∀ a : Fin 7, ∀ v : Fin 42, v ∉ forestOrbs E → orbitTouch a v = false →
      (∑ u ∈ forestRemOrbs E a, orbitQ F u v) =
        4 - ((E.filter fun e => edgeTouch a e && !orbitTouch (edgeOther e a) v).card : ℤ)) := by
  have hpin : ∀ e ∈ E, orbitQ F (orbPair e false) (orbPair e true) = 2 := by
    intro e he
    have hq2 : IsOrbitQ2 F (orbPair e false) (orbPair e true) := by
      dsimp only [IsOrbitQ2, orbitRep]
      rw [orbitSet_eq_orbitSetPair F (orbPair e true)]
      have h3 : orbitSide (orbPair e false) = false :=
        (by decide : ∀ x : Fin 21, orbitSide (orbPair x false) = false) e
      have h4 : orbitI (orbPair e true) = edgeI e :=
        (by decide : ∀ x : Fin 21, orbitI (orbPair x true) = edgeI x) e
      have h5 : orbitJ (orbPair e true) = edgeJ e :=
        (by decide : ∀ x : Fin 21, orbitJ (orbPair x true) = edgeJ x) e
      have h6 : orbitSide (orbPair e true) = true :=
        (by decide : ∀ x : Fin 21, orbitSide (orbPair x true) = true) e
      change q2 G t (zVert F (edgeI e) false (edgeJ e) (orbitSide (orbPair e false))) =
        orbitSetPair F (orbitI (orbPair e true)) (orbitJ (orbPair e true))
          (orbitSide (orbPair e true))
      rw [h3, h4, h5, h6]
      exact hE e he
    have hnat : orbitQNat F (orbPair e false) (orbPair e true) = 2 :=
      (isOrbitQ2_iff_orbitQNat_eq_two F _ _).mp hq2
    dsimp only [orbitQ]; rw [hnat]; norm_num
  have hf1z0 : ∀ e ∈ E, ∀ w : Fin 42, w ∉ forestOrbs E →
      orbitQ F (orbPair e false) w + orbitQ F (orbPair e true) w =
        if edgeDisj e (orbEdge w) then 1 else 0 := by
    intro e he w hw
    have hwe : orbEdge w ≠ e := fun h =>
      hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ he⟩)
    have hw0 : w ≠ orbitIdxUnord (edgeI e) (edgeJ e) false := by
      rw [← orbPair_eq_orbitIdxUnord]
      intro h; exact hwe (by rw [h, orbEdge_orbPair])
    have hw1 : w ≠ orbitIdxUnord (edgeI e) (edgeJ e) true := by
      rw [← orbPair_eq_orbitIdxUnord]
      intro h; exact hwe (by rw [h, orbEdge_orbPair])
    have hsp := k13_spoke_orbitQ_eq F (edgeI_ne_edgeJ e) (hE e he) w hw0 hw1
    rw [← orbPair_eq_orbitIdxUnord, ← orbPair_eq_orbitIdxUnord] at hsp
    have hcond : (!orbitTouch (edgeI e) w && !orbitTouch (edgeJ e) w) = edgeDisj e (orbEdge w) := by
      rw [orbitTouch_eq_edgeTouch, orbitTouch_eq_edgeTouch]; rfl
    rw [hcond] at hsp
    dsimp only [orbitQ]
    rw [← Nat.cast_add, hsp]
    split_ifs <;> norm_num
  refine ⟨hpin, hf1z0, fun a v hv hva => ?_⟩
  have hcn := orbitQ_sum_cn F a v
  rw [hva] at hcn
  simp only [Bool.false_eq_true, ↓reduceIte] at hcn
  -- Partition `{u : orbitTouch a u}` into `forestRemOrbs E a` and `E`-orbits touching `a`
  let Ta : Finset (Fin 42) := Finset.univ.filter fun u : Fin 42 => orbitTouch a u = true
  let Fa : Finset (Fin 42) := Finset.univ.filter fun u : Fin 42 =>
    orbitTouch a u = true ∧ orbEdge u ∈ E
  have hsum_Ta : ∑ u ∈ Ta, orbitQ F u v = 4 := by
    dsimp only [Ta]
    rw [Finset.sum_filter]
    have hsym : (∑ u : Fin 42, if orbitTouch a u = true then orbitQ F u v else 0) =
        ∑ u : Fin 42, if orbitTouch a u = true then orbitQ F v u else 0 :=
      Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [orbitQ_symm]
    rw [hsym, hcn]
  have hTa_eq : Ta = forestRemOrbs E a ∪ Fa := by
    ext u
    simp only [Ta, forestRemOrbs, Fa, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj_RF : Disjoint (forestRemOrbs E a) Fa := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  rw [hTa_eq, Finset.sum_union hdisj_RF] at hsum_Ta
  -- Evaluate `∑ u ∈ Fa, orbitQ F u v` edge-by-edge via `hf1z0`
  have hFa_eq : Fa = (E.filter fun e => edgeTouch a e = true).biUnion
      (fun e => ({orbPair e false, orbPair e true} : Finset (Fin 42))) := by
    ext u
    simp only [Fa, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨htu, hue⟩
      refine ⟨orbEdge u, ⟨hue, by rwa [← orbitTouch_eq_edgeTouch]⟩, ?_⟩
      cases hs : orbSideBool u
      · left; exact (orbPair_orbEdge_orbSideBool u).symm.trans (by rw [hs])
      · right; exact (orbPair_orbEdge_orbSideBool u).symm.trans (by rw [hs])
    · rintro ⟨e, ⟨heE, hea⟩, rfl | rfl⟩
      · exact ⟨by rwa [orbitTouch_orbPair], by rwa [orbEdge_orbPair]⟩
      · exact ⟨by rwa [orbitTouch_orbPair], by rwa [orbEdge_orbPair]⟩
  have hFa_disj : Set.PairwiseDisjoint
      ((E.filter fun e => edgeTouch a e = true) : Set (Fin 21))
      (fun e => ({orbPair e false, orbPair e true} : Finset (Fin 42))) := by
    intro e₁ _ e₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have he1 : orbEdge u = e₁ := by rcases h1 with rfl | rfl <;> exact orbEdge_orbPair _ _
    have he2 : orbEdge u = e₂ := by rcases h2 with rfl | rfl <;> exact orbEdge_orbPair _ _
    exact hne (he1.symm.trans he2)
  have hsum_Fa : ∑ u ∈ Fa, orbitQ F u v =
      ((E.filter fun e => edgeTouch a e && !orbitTouch (edgeOther e a) v).card : ℤ) := by
    rw [hFa_eq, Finset.sum_biUnion hFa_disj]
    have hterm : ∀ e ∈ E.filter (fun e => edgeTouch a e = true),
        (∑ u ∈ ({orbPair e false, orbPair e true} : Finset (Fin 42)), orbitQ F u v) =
          if !orbitTouch (edgeOther e a) v then 1 else 0 := by
      intro e he
      obtain ⟨heE, hea⟩ := Finset.mem_filter.mp he
      have hne01 : orbPair e false ≠ orbPair e true := fun h => by
        have := (orbPair_inj h).2; simp at this
      rw [Finset.sum_pair hne01, hf1z0 e heE v hv]
      have hdisj_eq : edgeDisj e (orbEdge v) = !orbitTouch (edgeOther e a) v := by
        have hva' : edgeTouch a (orbEdge v) = false := by rwa [← orbitTouch_eq_edgeTouch]
        rw [orbitTouch_eq_edgeTouch]
        dsimp only [edgeDisj, edgeOther]
        rcases (edgeTouch_iff a e).mp hea with hi | hj
        · rw [hi, ite_eq_left rfl, hva']; simp
        · have hne : edgeI e ≠ a := hj ▸ edgeI_ne_edgeJ e
          rw [ite_eq_right hne, hj, hva']; simp
      rw [hdisj_eq]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; congr 1
    ext e
    simp only [Finset.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
    tauto
  linarith

end ForestSoundness

/-! ### Section 3: Exact `861`-Dim `ℚ`-Linear System & `(Sym21, Hollow21, Sym0_21)` Decomposition -/

section LinearAlgebraBase

/-- `861`-dimensional `ℚ`-vector space of symmetric hollow `42 × 42` matrices (`Q_{u, v}`). -/
def QSpace : Submodule ℚ (Fin 42 → Fin 42 → ℚ) where
  carrier := {Q | (∀ u v, Q u v = Q v u) ∧ ∀ u, Q u u = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨fun u v => by simp [ha.1 u v, hb.1 u v], fun u => by simp [ha.2 u, hb.2 u]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  smul_mem' := fun c {a} ha =>
    ⟨fun u v => by simp [ha.1 u v], fun u => by simp [ha.2 u]⟩

/-- Symmetric `n × n` matrices over `ℚ` whose columns lie in a subspace `W ≤ (Fin n → ℚ)`. -/
def symSub {n : ℕ} (W : Submodule ℚ (Fin n → ℚ)) : Submodule ℚ (Fin n → Fin n → ℚ) where
  carrier := {X | (∀ i j, X i j = X j i) ∧ ∀ j, (fun i => X i j) ∈ W}
  add_mem' := fun {a b} ha hb =>
    ⟨fun i j => by simp [ha.1 i j, hb.1 i j], fun j => W.add_mem (ha.2 j) (hb.2 j)⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => W.zero_mem⟩
  smul_mem' := fun c {a} ha =>
    ⟨fun i j => by simp [ha.1 i j], fun j => W.smul_mem c (ha.2 j)⟩

/-- `231`-dim space of symmetric `21 × 21` matrices over `ℚ`. -/
abbrev Sym21 : Submodule ℚ (Fin 21 → Fin 21 → ℚ) := symSub ⊤

/-- `420`-dim space of hollow `21 × 21` matrices (`Y e e = 0`), indexed row-by-row (`21 × 20`). -/
def Hollow21 : Submodule ℚ (Fin 21 → Fin 21 → ℚ) where
  carrier := {Y | ∀ e, Y e e = 0}
  add_mem' := fun {a b} ha hb e => by simp [ha e, hb e]
  zero_mem' := fun _ => rfl
  smul_mem' := fun c {a} ha e => by simp [ha e]

/-- `210`-dim space of symmetric hollow `21 × 21` matrices over `ℚ`. -/
def Sym0_21 : Submodule ℚ (Fin 21 → Fin 21 → ℚ) where
  carrier := {Z | (∀ e₁ e₂, Z e₁ e₂ = Z e₂ e₁) ∧ ∀ e, Z e e = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨fun e₁ e₂ => by simp [ha.1 e₁ e₂, hb.1 e₁ e₂], fun e => by simp [ha.2 e, hb.2 e]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  smul_mem' := fun c {a} ha =>
    ⟨fun e₁ e₂ => by simp [ha.1 e₁ e₂], fun e => by simp [ha.2 e]⟩

/-- Vertex-edge incidence linear map `B : (Fin 21 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ)` of `K₇`. -/
def incB : (Fin 21 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ) where
  toFun x i := ∑ e : Fin 21, if edgeTouch i e then x e else 0
  map_add' x y := by
    ext i; dsimp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  map_smul' c x := by
    ext i; dsimp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp

/-- Subspace of vectors in `Fin 21 → ℚ` supported on an edge subset `H : Finset (Fin 21)`. -/
def suppSub (H : Finset (Fin 21)) : Submodule ℚ (Fin 21 → ℚ) where
  carrier := {x | ∀ e, e ∉ H → x e = 0}
  add_mem' := fun {a b} ha hb e he => by simp [ha e he, hb e he]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c {a} ha e he => by simp [ha e he]

/-- Base `A_q` solution subspace (`42` degree + `294` `N(v₀)`-codegree homogeneous equations). -/
def subAq : Submodule ℚ QSpace where
  carrier := {Q |
    (∀ u : Fin 42, ∑ v : Fin 42, Q.1 u v = 0) ∧
    (∀ i : Fin 7, ∀ u : Fin 42, ∑ w : Fin 42, (if orbitTouch i w then Q.1 u w else 0) = 0)}
  add_mem' := fun {a b} ha hb =>
    ⟨fun u => by
        change ∑ v : Fin 42, (a.1 u v + b.1 u v) = 0
        rw [Finset.sum_add_distrib, ha.1 u, hb.1 u, add_zero],
     fun i u => by
        change ∑ w : Fin 42, (if orbitTouch i w then a.1 u w + b.1 u w else 0) = 0
        have hpt : ∀ w : Fin 42, (if orbitTouch i w then a.1 u w + b.1 u w else 0) =
            (if orbitTouch i w then a.1 u w else 0) + (if orbitTouch i w then b.1 u w else 0) :=
          fun w => by split_ifs <;> simp
        simp_rw [hpt, Finset.sum_add_distrib, ha.2 i u, hb.2 i u, add_zero]⟩
  zero_mem' := ⟨fun _ => by simp, fun _ _ => by simp⟩
  smul_mem' := fun c {a} ha =>
    ⟨fun u => by
        change ∑ v : Fin 42, c * a.1 u v = 0
        rw [← Finset.mul_sum, ha.1 u, mul_zero],
     fun i u => by
        change ∑ w : Fin 42, (if orbitTouch i w then c * a.1 u w else 0) = 0
        have hpt : ∀ w : Fin 42, (if orbitTouch i w then c * a.1 u w else 0) =
            c * (if orbitTouch i w then a.1 u w else 0) := fun w => by split_ifs <;> simp
        simp_rw [hpt, ← Finset.mul_sum, ha.2 i u, mul_zero]⟩

/-- Base + `|E|` pin subspace `Ab(E)`. -/
def subAb (E : Finset (Fin 21)) : Submodule ℚ QSpace where
  carrier := {Q | Q ∈ subAq ∧ ∀ e ∈ E, Q.1 (orbPair e false) (orbPair e true) = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨subAq.add_mem ha.1 hb.1, fun e he => by
      change a.1 _ _ + b.1 _ _ = 0; rw [ha.2 e he, hb.2 e he, add_zero]⟩
  zero_mem' := ⟨subAq.zero_mem, fun _ _ => rfl⟩
  smul_mem' := fun c {a} ha =>
    ⟨subAq.smul_mem c ha.1, fun e he => by
      change c * a.1 _ _ = 0; rw [ha.2 e he, mul_zero]⟩

/-- Homogeneous `F1` equations for edge set `E`. -/
def subF1 (E : Finset (Fin 21)) : Submodule ℚ QSpace where
  carrier := {Q | ∀ e ∈ E, ∀ w : Fin 42, w ∉ forestOrbs E → edgeDisj e (orbEdge w) = true →
    Q.1 (orbPair e false) w + Q.1 (orbPair e true) w = 0}
  add_mem' := fun {a b} ha hb e he w hw hd => by
    change (a.1 _ _ + b.1 _ _) + (a.1 _ _ + b.1 _ _) = 0
    linarith [ha e he w hw hd, hb e he w hw hd]
  zero_mem' := fun _ _ _ _ _ => by simp
  smul_mem' := fun c {a} ha e he w hw hd => by
    change c * a.1 _ _ + c * a.1 _ _ = 0
    have := ha e he w hw hd; linear_combination c * this

/-- Homogeneous `Z0` equations for edge set `E`. -/
def subZ0 (E : Finset (Fin 21)) : Submodule ℚ QSpace where
  carrier := {Q | ∀ e ∈ E, ∀ w : Fin 42, w ∉ forestOrbs E → edgeDisj e (orbEdge w) = false →
    Q.1 (orbPair e false) w + Q.1 (orbPair e true) w = 0}
  add_mem' := fun {a b} ha hb e he w hw hd => by
    change (a.1 _ _ + b.1 _ _) + (a.1 _ _ + b.1 _ _) = 0
    linarith [ha e he w hw hd, hb e he w hw hd]
  zero_mem' := fun _ _ _ _ _ => by simp
  smul_mem' := fun c {a} ha e he w hw hd => by
    change c * a.1 _ _ + c * a.1 _ _ = 0
    have := ha e he w hw hd; linear_combination c * this

/-- Homogeneous `F2` equations for edge set `E`. -/
def subF2 (E : Finset (Fin 21)) : Submodule ℚ QSpace where
  carrier := {Q | ∀ a : Fin 7, 1 ≤ edgeDeg E a → ∀ v : Fin 42, v ∉ forestOrbs E →
    orbitTouch a v = false → ∑ u ∈ forestRemOrbs E a, Q.1 u v = 0}
  add_mem' := fun {a b} ha hb v hv w hw htv => by
    change ∑ u ∈ forestRemOrbs E v, (a.1 u w + b.1 u w) = 0
    rw [Finset.sum_add_distrib, ha v hv w hw htv, hb v hv w hw htv, add_zero]
  zero_mem' := fun _ _ _ _ _ => by simp
  smul_mem' := fun c {a} ha v hv w hw htv => by
    change ∑ u ∈ forestRemOrbs E v, c * a.1 u w = 0
    rw [← Finset.mul_sum, ha v hv w hw htv, mul_zero]

/-- Exact linear rank (codimension in `QSpace`, matching the exact row-span dimension of the
homogeneous linear system) of a solution subspace `W ≤ QSpace`. -/
noncomputable def sysRank (W : Submodule ℚ QSpace) : ℕ :=
  Module.finrank ℚ (QSpace ⧸ W)

/-- Helper: exact cardinality `|{p : Fin d × Fin d // p.1 ≤ p.2}| = d * (d + 1) / 2`. -/
private lemma card_upperTri_fin (d : ℕ) :
    (Finset.univ.filter fun p : Fin d × Fin d => p.1 ≤ p.2).card = d * (d + 1) / 2 := by
  induction d with
  | zero => decide
  | succ n ih =>
    let S := Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 ≤ p.2
    let Slast := S.filter fun p => p.2 = Fin.last n
    let Slt := S.filter fun p => p.2 ≠ Fin.last n
    have hsplit : S = Slast ∪ Slt := by
      ext p; simp only [Slast, Slt, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint Slast Slt := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hlast_card : Slast.card = n + 1 := by
      have heq : Slast = Finset.univ.image (fun i : Fin (n + 1) => (i, Fin.last n)) := by
        ext ⟨i, j⟩
        simp only [Slast, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨_, rfl⟩; exact ⟨i, rfl⟩
        · rintro ⟨i', h⟩
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨Fin.le_last i', rfl⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_fin]
    have hlt_card : Slt.card = n * (n + 1) / 2 := by
      rw [← ih]
      refine Finset.card_bij (fun p hp => (⟨p.1.val, ?_⟩, ⟨p.2.val, ?_⟩)) ?_ ?_ ?_
      · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have h2 := (Finset.mem_filter.mp hp).2
        have hlt2 : p.2.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2.isLt)
          (fun h => h2 (Fin.ext h))
        exact lt_of_le_of_lt h1 hlt2
      · have h2 := (Finset.mem_filter.mp hp).2
        exact lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2.isLt) (fun h => h2 (Fin.ext h))
      · intro p hp
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · intro p₁ _ p₂ _ h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Fin.ext (Fin.mk.inj h1)) (Fin.ext (Fin.mk.inj h2))
      · intro ⟨i, j⟩ hij
        have hle : i ≤ j := (Finset.mem_filter.mp hij).2
        refine ⟨(i.castSucc, j.castSucc), ?_, by ext <;> rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, ?_⟩
        intro h
        have := congrArg Fin.val h
        dsimp [Fin.castSucc, Fin.last] at this
        omega
    change S.card = (n + 1) * (n + 2) / 2
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hlast_card, hlt_card]
    have hev : 2 ∣ n * (n + 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    rcases hev with ⟨m, hm⟩
    have hm2 : (n + 1) * (n + 2) = 2 * (m + n + 1) := by linarith
    rw [hm, hm2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    omega

/-- Helper: exact cardinality `|{p : Fin d × Fin d // p.1 < p.2}| = d * (d - 1) / 2`. -/
private lemma card_strictUpperTri_fin (d : ℕ) :
    (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2).card = d * (d - 1) / 2 := by
  have hdisj : Disjoint
      (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2)
      (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : (Finset.univ.filter fun p : Fin d × Fin d => p.1 ≤ p.2) =
      (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2) ∪
      (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    exact le_iff_lt_or_eq
  have hdiag : (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2).card = d := by
    have heq : (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2) =
        Finset.univ.image (fun i : Fin d => (i, i)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨i, by rw [h]⟩, fun ⟨k, hk⟩ => by rcases Prod.mk.inj hk with ⟨rfl, rfl⟩; rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_fin]
  have hle := card_upperTri_fin d
  rw [hunion, Finset.card_union_of_disjoint hdisj, hdiag] at hle
  rcases d with _ | n
  · decide
  · simp only [Nat.succ_sub_one]
    have hev : 2 ∣ n * (n + 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    have hmul : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by decide)] at hle
    have hcomm : (n + 1) * n = n * (n + 1) := mul_comm _ _
    omega

/-- Dimension of full symmetric `d × d` matrices `symSub (⊤ : Submodule ℚ (Fin d → ℚ))` is
`d * (d + 1) / 2`. -/
private lemma finrank_symSub_top (d : ℕ) :
    Module.finrank ℚ (symSub (⊤ : Submodule ℚ (Fin d → ℚ))) = d * (d + 1) / 2 := by
  let U := {p : Fin d × Fin d // p.1 ≤ p.2}
  let e : symSub (⊤ : Submodule ℚ (Fin d → ℚ)) ≃ₗ[ℚ] (U → ℚ) :=
    { toFun := fun M p => M.1 p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨fun i j => if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩,
         ⟨fun i j => by
            dsimp only
            by_cases h1 : i ≤ j
            · by_cases h2 : j ≤ i
              · have heq : i = j := le_antisymm h1 h2; subst heq; simp
              · rw [dite_eq_left h1, dite_eq_right h2]
            · have h2 : j ≤ i := le_of_not_ge h1
              rw [dite_eq_right h1, dite_eq_left h2],
          fun _ => trivial⟩⟩
      left_inv := fun M => by
        apply Subtype.ext; funext i j
        dsimp only
        by_cases h : i ≤ j
        · rw [dite_eq_left h]
        · rw [dite_eq_right h]; exact M.2.1 j i
      right_inv := fun f => by
        funext ⟨⟨i, j⟩, h⟩; dsimp; rw [dite_eq_left h] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_subtype, card_upperTri_fin]

/-- **Symmetric Subspace Dimension Formula:**
For ANY subspace `W ≤ (Fin n → ℚ)` of dimension `d`, the symmetric matrices whose columns lie in
`W` have exact dimension `d * (d + 1) / 2`. -/
private lemma finrank_symSub {n : ℕ} (W : Submodule ℚ (Fin n → ℚ)) :
    Module.finrank ℚ (symSub W) = Module.finrank ℚ W * (Module.finrank ℚ W + 1) / 2 := by
  set d := Module.finrank ℚ W
  let b : Module.Basis (Fin d) ℚ W := Module.finBasisOfFinrankEq ℚ W rfl
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let equiv : (W × W') ≃ₗ[ℚ] (Fin n → ℚ) := Submodule.prodEquivOfIsCompl W W' hW'
  let π : (Fin n → ℚ) →ₗ[ℚ] W := (LinearMap.fst ℚ W W').comp equiv.symm.toLinearMap
  have hpi_left : ∀ x : W, π x.1 = x := by
    intro x
    dsimp only [π, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.fst_apply]
    have h1 : equiv (x, 0) = x.1 := by change x.1 + 0 = x.1; simp
    have h2 : equiv.symm x.1 = (x, 0) := equiv.injective (by rw [equiv.apply_symm_apply, h1])
    rw [h2]; rfl
  let coord : Fin d → (Fin n → ℚ) →ₗ[ℚ] ℚ := fun p => (b.coord p).comp π
  have hcoord_b : ∀ p q : Fin d, coord p (b q).1 = if p = q then 1 else 0 := by
    intro p q
    dsimp only [coord, LinearMap.comp_apply]
    rw [hpi_left (b q), Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      eq_comm]
  have hexpand_W : ∀ v : Fin n → ℚ, v ∈ W → ∀ i : Fin n,
      v i = ∑ p : Fin d, coord p v * (b p).1 i := by
    intro v hv i
    have hsum : ∑ p : Fin d, (b.repr ⟨v, hv⟩ p) • b p = ⟨v, hv⟩ := b.sum_repr ⟨v, hv⟩
    have hval := congrArg (fun x : W => x.1 i) hsum
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    dsimp only [coord, LinearMap.comp_apply]
    rw [hpi_left ⟨v, hv⟩, Module.Basis.coord_apply]
  have hfunc_expand : ∀ (φ : (Fin n → ℚ) →ₗ[ℚ] ℚ) (v : Fin n → ℚ),
      φ v = ∑ k : Fin n, φ (Pi.single k 1) * v k := by
    intro φ v
    have hv : v = ∑ k : Fin n, v k • Pi.single k (1 : ℚ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
  let e : symSub (⊤ : Submodule ℚ (Fin d → ℚ)) ≃ₗ[ℚ] symSub W :=
    { toFun := fun M =>
        ⟨fun i j => ∑ p : Fin d, ∑ q : Fin d, M.1 p q * (b p).1 i * (b q).1 j,
         ⟨fun i j => by
            dsimp only
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
              rw [M.2.1 p q]; ring,
          fun j => by
            have hcol : (fun i => ∑ p : Fin d, ∑ q : Fin d, M.1 p q * (b p).1 i * (b q).1 j) =
                ∑ p : Fin d, (∑ q : Fin d, M.1 p q * (b q).1 j) • (b p).1 := by
              funext i
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
            rw [hcol]
            exact W.sum_mem fun p _ => W.smul_mem _ (b p).2⟩⟩
      map_add' := fun M₁ M₂ => by
        apply Subtype.ext; funext i j
        change ∑ p : Fin d, ∑ q : Fin d, (M₁.1 p q + M₂.1 p q) * (b p).1 i * (b q).1 j = _
        simp_rw [add_mul, Finset.sum_add_distrib]; rfl
      map_smul' := fun c M => by
        apply Subtype.ext; funext i j
        change ∑ p : Fin d, ∑ q : Fin d, (c * M.1 p q) * (b p).1 i * (b q).1 j =
          c * ∑ p : Fin d, ∑ q : Fin d, M.1 p q * (b p).1 i * (b q).1 j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
      invFun := fun X =>
        ⟨fun p q => ∑ i : Fin n, ∑ j : Fin n,
            coord p (Pi.single i 1) * coord q (Pi.single j 1) * X.1 i j,
         ⟨fun p q => by
            dsimp only
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              rw [X.2.1 i j]; ring,
          fun _ => trivial⟩⟩
      left_inv := fun M => by
        apply Subtype.ext; funext p q
        change ∑ i : Fin n, ∑ j : Fin n, coord p (Pi.single i 1) * coord q (Pi.single j 1) *
          (∑ r : Fin d, ∑ s : Fin d, M.1 r s * (b r).1 i * (b s).1 j) = M.1 p q
        have hrearr :
            (∑ i : Fin n, ∑ j : Fin n, coord p (Pi.single i 1) * coord q (Pi.single j 1) *
              (∑ r : Fin d, ∑ s : Fin d, M.1 r s * (b r).1 i * (b s).1 j)) =
            ∑ r : Fin d, ∑ s : Fin d, M.1 r s *
              (∑ i : Fin n, coord p (Pi.single i 1) * (b r).1 i) *
              (∑ j : Fin n, coord q (Pi.single j 1) * (b s).1 j) := by
          simp_rw [Finset.mul_sum]
          calc
            (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin d, ∑ s : Fin d,
                coord p (Pi.single i 1) * coord q (Pi.single j 1) * (M.1 r s * (b r).1 i * (b s).1 j))
              = ∑ i : Fin n, ∑ r : Fin d, ∑ j : Fin n, ∑ s : Fin d,
                  coord p (Pi.single i 1) * coord q (Pi.single j 1) * (M.1 r s * (b r).1 i * (b s).1 j) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ r : Fin d, ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin d,
                  coord p (Pi.single i 1) * coord q (Pi.single j 1) * (M.1 r s * (b r).1 i * (b s).1 j) :=
                Finset.sum_comm
            _ = ∑ r : Fin d, ∑ i : Fin n, ∑ s : Fin d, ∑ j : Fin n,
                  coord p (Pi.single i 1) * coord q (Pi.single j 1) * (M.1 r s * (b r).1 i * (b s).1 j) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ r : Fin d, ∑ s : Fin d, ∑ i : Fin n, ∑ j : Fin n,
                  coord p (Pi.single i 1) * coord q (Pi.single j 1) * (M.1 r s * (b r).1 i * (b s).1 j) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by ring
        rw [hrearr]
        have heval : ∀ r s : Fin d,
            M.1 r s * (∑ i : Fin n, coord p (Pi.single i 1) * (b r).1 i) *
              (∑ j : Fin n, coord q (Pi.single j 1) * (b s).1 j) =
            if r = p ∧ s = q then M.1 p q else 0 := by
          intro r s
          rw [← hfunc_expand (coord p) (b r).1, ← hfunc_expand (coord q) (b s).1,
            hcoord_b p r, hcoord_b q s]
          by_cases hr : r = p
          · subst hr
            by_cases hs : s = q
            · subst hs; simp
            · have hne : q ≠ s := Ne.symm hs
              simp [hs, hne]
          · have hne : p ≠ r := Ne.symm hr
            simp [hr, hne]
        simp_rw [heval]
        have hinner : ∀ r : Fin d,
            (∑ s : Fin d, if r = p ∧ s = q then M.1 p q else 0) =
              if r = p then M.1 p q else 0 := fun r => by
          by_cases hr : r = p <;> simp [hr]
        simp_rw [hinner]
        simp
      right_inv := fun X => by
        apply Subtype.ext; funext i j
        change ∑ p : Fin d, ∑ q : Fin d,
          (∑ i' : Fin n, ∑ j' : Fin n,
            coord p (Pi.single i' 1) * coord q (Pi.single j' 1) * X.1 i' j') *
          (b p).1 i * (b q).1 j = X.1 i j
        have hrow_W : (fun j' => X.1 i j') ∈ W := by
          have h := X.2.2 i
          have heq : (fun j' => X.1 i j') = (fun j' => X.1 j' i) := funext fun j' => X.2.1 i j'
          rwa [heq]
        have hcol_q_W : ∀ q : Fin d, (fun i' => coord q (fun j' => X.1 i' j')) ∈ W := by
          intro q
          have heq : (fun i' => coord q (fun j' => X.1 i' j')) =
              ∑ j' : Fin n, coord q (Pi.single j' 1) • (fun i' => X.1 i' j') := by
            funext i'
            rw [hfunc_expand (coord q) (fun j' => X.1 i' j')]
            simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [heq]
          exact W.sum_mem fun j' _ => W.smul_mem _ (X.2.2 j')
        have hstep1 := hexpand_W (fun j' => X.1 i j') hrow_W j
        rw [hstep1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        have hstep2 := hexpand_W (fun i' => coord q (fun j' => X.1 i' j')) (hcol_q_W q) i
        rw [hstep2]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1
        rw [hfunc_expand (coord p) (fun i' => coord q (fun j' => X.1 i' j'))]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [hfunc_expand (coord q) (fun j' => X.1 i' j'), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => by ring }
  rw [← e.finrank_eq, finrank_symSub_top]

/-- `finrank ℚ Sym0_21 = 210`. -/
private lemma finrank_sym0_21 : Module.finrank ℚ Sym0_21 = 210 := by
  let U := {p : Fin 21 × Fin 21 // p.1 < p.2}
  let e : Sym0_21 ≃ₗ[ℚ] (U → ℚ) :=
    { toFun := fun Z p => Z.1 p.1.1 p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨fun i j => if h1 : i < j then f ⟨(i, j), h1⟩
            else if h2 : j < i then f ⟨(j, i), h2⟩ else 0,
         ⟨fun i j => by
            dsimp only
            rcases lt_trichotomy i j with h | rfl | h
            · have hnot : ¬ j < i := not_lt_of_gt h
              rw [dite_eq_left h, dite_eq_right hnot, dite_eq_left h]
            · simp
            · have hnot : ¬ i < j := not_lt_of_gt h
              rw [dite_eq_right hnot, dite_eq_left h, dite_eq_left h],
          fun i => by simp⟩⟩
      left_inv := fun Z => by
        apply Subtype.ext; funext i j
        dsimp only
        rcases lt_trichotomy i j with h | rfl | h
        · rw [dite_eq_left h]
        · simp [Z.2.2 i]
        · rw [dite_eq_right (not_lt_of_gt h), dite_eq_left h]; exact Z.2.1 j i
      right_inv := fun f => by
        funext ⟨⟨i, j⟩, h⟩; dsimp; rw [dite_eq_left h] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_subtype, card_strictUpperTri_fin]

/-- `finrank ℚ Hollow21 = 420`. -/
private lemma finrank_hollow21 : Module.finrank ℚ Hollow21 = 420 := by
  let e : Hollow21 ≃ₗ[ℚ] (∀ e' : Fin 21, suppSub (Finset.univ.erase e')) :=
    { toFun := fun Y e' => ⟨fun e => Y.1 e' e, fun e he => by
        have heq : e = e' := by simpa [Finset.mem_erase] using he
        rw [heq]; exact Y.2 e'⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun e' e => (f e').1 e, fun e' => (f e').2 e' (Finset.notMem_erase _ _)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsupp_dim : ∀ H : Finset (Fin 21), Module.finrank ℚ (suppSub H) = H.card := by
    intro H
    let eH : suppSub H ≃ₗ[ℚ] (H → ℚ) :=
      { toFun := fun x i => x.1 i.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨fun i => if h : i ∈ H then f ⟨i, h⟩ else 0,
          fun i hi => by dsimp only; rw [dite_eq_right hi]⟩
        left_inv := fun x => by
          apply Subtype.ext; funext i
          dsimp only
          by_cases h : i ∈ H
          · rw [dite_eq_left h]
          · rw [dite_eq_right h]; exact (x.2 i h).symm
        right_inv := fun f => by
          funext ⟨i, h⟩; dsimp; rw [dite_eq_left h] }
    rw [eH.finrank_eq, Module.finrank_pi, Fintype.card_coe]
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp_rw [hsupp_dim, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  norm_num

/-- **Orthogonal `(X, Y, Z)` Equivalence `QSpace ≃ₗ[ℚ] Sym21 × Hollow21 × Sym0_21`:**
- `X e₁ e₂ = Q(0,0) + Q(0,1) + Q(1,0) + Q(1,1)` (`= 2 Q(0,1)` on `e₁ = e₂`),
- `Y e₁ e₂ = (Q(0,0) + Q(0,1)) - (Q(1,0) + Q(1,1))` (`= 0` on `e₁ = e₂`),
- `Z e₁ e₂ = if e₁ = e₂ then 0 else Q(0,0) - Q(0,1) - Q(1,0) + Q(1,1)`. -/
def qSpaceEquiv : QSpace ≃ₗ[ℚ] Sym21 × Hollow21 × Sym0_21 where
  toFun Q :=
    (⟨fun e₁ e₂ =>
        Q.1 (orbPair e₁ false) (orbPair e₂ false) + Q.1 (orbPair e₁ false) (orbPair e₂ true) +
        Q.1 (orbPair e₁ true) (orbPair e₂ false) + Q.1 (orbPair e₁ true) (orbPair e₂ true),
      ⟨fun e₁ e₂ => by dsimp only; rw [Q.2.1 (orbPair e₁ false), Q.2.1 (orbPair e₁ false),
        Q.2.1 (orbPair e₁ true), Q.2.1 (orbPair e₁ true)]; ring, fun _ => trivial⟩⟩,
     ⟨fun e₁ e₂ =>
        (Q.1 (orbPair e₁ false) (orbPair e₂ false) + Q.1 (orbPair e₁ false) (orbPair e₂ true)) -
        (Q.1 (orbPair e₁ true) (orbPair e₂ false) + Q.1 (orbPair e₁ true) (orbPair e₂ true)),
      fun e => by dsimp only; rw [Q.2.2, Q.2.2, Q.2.1 (orbPair e false) (orbPair e true)]; ring⟩,
     ⟨fun e₁ e₂ =>
        if e₁ = e₂ then 0
        else Q.1 (orbPair e₁ false) (orbPair e₂ false) - Q.1 (orbPair e₁ false) (orbPair e₂ true) -
          Q.1 (orbPair e₁ true) (orbPair e₂ false) + Q.1 (orbPair e₁ true) (orbPair e₂ true),
      ⟨fun e₁ e₂ => by
        dsimp only
        by_cases h : e₁ = e₂
        · subst h; simp
        · have h' : e₂ ≠ e₁ := Ne.symm h
          rw [ite_eq_right h, ite_eq_right h', Q.2.1 (orbPair e₁ false), Q.2.1 (orbPair e₁ false),
            Q.2.1 (orbPair e₁ true), Q.2.1 (orbPair e₁ true)]; ring,
       fun e => by simp⟩⟩)
  map_add' Q₁ Q₂ := by
    apply Prod.ext
    · apply Subtype.ext; funext e₁ e₂
      change (Q₁.1 _ _ + Q₂.1 _ _) + (Q₁.1 _ _ + Q₂.1 _ _) + (Q₁.1 _ _ + Q₂.1 _ _) +
        (Q₁.1 _ _ + Q₂.1 _ _) = _
      dsimp; ring
    · apply Prod.ext
      · apply Subtype.ext; funext e₁ e₂
        change ((Q₁.1 _ _ + Q₂.1 _ _) + (Q₁.1 _ _ + Q₂.1 _ _)) -
          ((Q₁.1 _ _ + Q₂.1 _ _) + (Q₁.1 _ _ + Q₂.1 _ _)) = _
        dsimp; ring
      · apply Subtype.ext; funext e₁ e₂
        change (if e₁ = e₂ then 0 else
          (Q₁.1 _ _ + Q₂.1 _ _) - (Q₁.1 _ _ + Q₂.1 _ _) -
          (Q₁.1 _ _ + Q₂.1 _ _) + (Q₁.1 _ _ + Q₂.1 _ _)) =
          (if e₁ = e₂ then 0 else _) + (if e₁ = e₂ then 0 else _)
        split_ifs <;> ring
  map_smul' c Q := by
    apply Prod.ext
    · apply Subtype.ext; funext e₁ e₂
      change c * Q.1 _ _ + c * Q.1 _ _ + c * Q.1 _ _ + c * Q.1 _ _ = _
      dsimp; ring
    · apply Prod.ext
      · apply Subtype.ext; funext e₁ e₂
        change (c * Q.1 _ _ + c * Q.1 _ _) - (c * Q.1 _ _ + c * Q.1 _ _) = _
        dsimp; ring
      · apply Subtype.ext; funext e₁ e₂
        change (if e₁ = e₂ then 0 else
          c * Q.1 _ _ - c * Q.1 _ _ - c * Q.1 _ _ + c * Q.1 _ _) =
          c * (if e₁ = e₂ then 0 else _)
        split_ifs <;> ring
  invFun P :=
    ⟨fun u v =>
      let e₁ := orbEdge u; let s₁ := orbSideBool u
      let e₂ := orbEdge v; let s₂ := orbSideBool v
      if e₁ = e₂ then
        if s₁ = s₂ then 0 else P.1.1 e₁ e₁ / 2
      else
        (P.1.1 e₁ e₂ + (if s₁ then -1 else 1) * P.2.1.1 e₁ e₂ +
         (if s₂ then -1 else 1) * P.2.1.1 e₂ e₁ +
         (if s₁ = s₂ then 1 else -1) * P.2.2.1 e₁ e₂) / 4,
     ⟨fun u v => by
        dsimp only
        by_cases he : orbEdge u = orbEdge v
        · have he' : orbEdge v = orbEdge u := he.symm
          rw [ite_eq_left he, ite_eq_left he', he]
          by_cases hs : orbSideBool u = orbSideBool v
          · rw [ite_eq_left hs, ite_eq_left hs.symm]
          · rw [ite_eq_right hs, ite_eq_right (Ne.symm hs)]
        · have he' : orbEdge v ≠ orbEdge u := Ne.symm he
          rw [ite_eq_right he, ite_eq_right he', P.1.2.1 (orbEdge u) (orbEdge v),
            P.2.2.2.1 (orbEdge u) (orbEdge v)]
          by_cases hs : orbSideBool u = orbSideBool v
          · rw [ite_eq_left hs, ite_eq_left hs.symm]; ring
          · rw [ite_eq_right hs, ite_eq_right (Ne.symm hs)]; ring,
      fun u => by simp⟩⟩
  left_inv Q := by
    apply Subtype.ext; funext u v
    dsimp only
    set e₁ := orbEdge u; set s₁ := orbSideBool u
    set e₂ := orbEdge v; set s₂ := orbSideBool v
    have hu : u = orbPair e₁ s₁ := (orbPair_orbEdge_orbSideBool u).symm
    have hv : v = orbPair e₂ s₂ := (orbPair_orbEdge_orbSideBool v).symm
    by_cases he : e₁ = e₂
    · rw [ite_eq_left he]
      cases hs1 : s₁ <;> cases hs2 : s₂
      · simp only [↓reduceIte]
        rw [hu, hv, he, hs1, hs2, Q.2.2]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hu, hv, he, hs1, hs2, Q.2.2, Q.2.2, Q.2.1 (orbPair e₂ true) (orbPair e₂ false)]
        ring
      · simp only [Bool.true_eq_false, ↓reduceIte]
        rw [hu, hv, he, hs1, hs2, Q.2.2, Q.2.2, Q.2.1 (orbPair e₂ false) (orbPair e₂ true)]
        ring
      · simp only [↓reduceIte]
        rw [hu, hv, he, hs1, hs2, Q.2.2]
    · rw [ite_eq_right he, ite_eq_right he]
      have hsym_ff := Q.2.1 (orbPair e₂ false) (orbPair e₁ false)
      have hsym_ft := Q.2.1 (orbPair e₂ false) (orbPair e₁ true)
      have hsym_tf := Q.2.1 (orbPair e₂ true) (orbPair e₁ false)
      have hsym_tt := Q.2.1 (orbPair e₂ true) (orbPair e₁ true)
      cases hs1 : s₁ <;> cases hs2 : s₂ <;>
        · rw [hu, hv, hs1, hs2]; simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
          rw [hsym_ff, hsym_ft, hsym_tf, hsym_tt]; ring
  right_inv P := by
    rcases P with ⟨X, Y, Z⟩
    apply Prod.ext
    · apply Subtype.ext; funext e₁ e₂
      dsimp only
      simp only [orbEdge_orbPair, orbSideBool_orbPair]
      by_cases he : e₁ = e₂
      · subst he; simp
      · simp only [he, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]; ring
    · apply Prod.ext
      · apply Subtype.ext; funext e₁ e₂
        dsimp only
        simp only [orbEdge_orbPair, orbSideBool_orbPair]
        by_cases he : e₁ = e₂
        · subst he; simp [Y.2 e₁]
        · simp only [he, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]; ring
      · apply Subtype.ext; funext e₁ e₂
        dsimp only
        simp only [orbEdge_orbPair, orbSideBool_orbPair]
        by_cases he : e₁ = e₂
        · subst he; simp [Z.2.2 e₁]
        · simp only [he, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]; ring

private lemma qSpaceEquiv_X (Q : QSpace) (e₁ e₂ : Fin 21) :
    (qSpaceEquiv Q).1.1 e₁ e₂ =
      Q.1 (orbPair e₁ false) (orbPair e₂ false) + Q.1 (orbPair e₁ false) (orbPair e₂ true) +
      Q.1 (orbPair e₁ true) (orbPair e₂ false) + Q.1 (orbPair e₁ true) (orbPair e₂ true) := rfl

private lemma qSpaceEquiv_Y (Q : QSpace) (e₁ e₂ : Fin 21) :
    (qSpaceEquiv Q).2.1.1 e₁ e₂ =
      (Q.1 (orbPair e₁ false) (orbPair e₂ false) + Q.1 (orbPair e₁ false) (orbPair e₂ true)) -
      (Q.1 (orbPair e₁ true) (orbPair e₂ false) + Q.1 (orbPair e₁ true) (orbPair e₂ true)) := rfl

/-- Helper: `finrank ℚ (suppSub H) = H.card`. -/
private lemma finrank_suppSub (H : Finset (Fin 21)) :
    Module.finrank ℚ (suppSub H) = H.card := by
  let eH : suppSub H ≃ₗ[ℚ] (H → ℚ) :=
    { toFun := fun x i => x.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun i => if h : i ∈ H then f ⟨i, h⟩ else 0,
        fun i hi => by dsimp only; rw [dite_eq_right hi]⟩
      left_inv := fun x => by
        apply Subtype.ext; funext i
        dsimp only
        by_cases h : i ∈ H
        · rw [dite_eq_left h]
        · rw [dite_eq_right h]; exact (x.2 i h).symm
      right_inv := fun f => by
        funext ⟨i, h⟩; dsimp; rw [dite_eq_left h] }
  rw [eH.finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- **Surjectivity of `incB` on Dense Minimum-Degree-`1` Subgraphs of `K₇`:**
Any `H : Finset (Fin 21)` with `15 ≤ H.card` and `∀ i : Fin 7, 1 ≤ edgeDeg H i` is both
connected and contains a triangle, so `incB` restricted to `suppSub H` is surjective onto
`Fin 7 → ℚ`, and `finrank ℚ (LinearMap.ker incB ⊓ suppSub H) = H.card - 7`. -/
private lemma incB_surjective_on_supp {H : Finset (Fin 21)}
    (hcard : 15 ≤ H.card) (hmin : ∀ i : Fin 7, 1 ≤ edgeDeg H i) :
    Function.Surjective (incB.comp (suppSub H).subtype) ∧
    Module.finrank ℚ (LinearMap.ker incB ⊓ suppSub H : Submodule ℚ (Fin 21 → ℚ)) = H.card - 7 := by
  let GH : SimpleGraph (Fin 7) :=
    { Adj := fun i j => i ≠ j ∧ edgeOfPair i j ∈ H
      symm := ⟨fun _ _ ⟨hne, hmem⟩ => ⟨hne.symm, by rwa [edgeOfPair_symm]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  -- Step 1: Double-counting degree sum and `edgeDeg H i = |N_{GH}(i)|`
  have hnb_card : ∀ i : Fin 7, (Finset.univ.filter fun j : Fin 7 => GH.Adj i j).card = edgeDeg H i := by
    intro i
    refine Finset.card_bij (fun j _ => edgeOfPair i j) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hne, hmem⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨hmem, (edgeTouch_edgeOfPair hne).1⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      obtain ⟨hne1, _⟩ := (Finset.mem_filter.mp hj₁).2
      obtain ⟨hne2, _⟩ := (Finset.mem_filter.mp hj₂).2
      have ht := (edgeTouch_edgeOfPair hne2).2
      rw [← heq] at ht
      rcases (edgeTouch_eq_iff_mem hne1 (edgeTouch_edgeOfPair hne1).1
          (edgeTouch_edgeOfPair hne1).2 j₂).mp ht with h | h
      · exact (hne2 h.symm).elim
      · exact h.symm
    · intro e he
      obtain ⟨heH, hti⟩ := Finset.mem_filter.mp he
      obtain ⟨hne, _, heq⟩ := edgeTouch_other hti
      exact ⟨edgeOther e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, heq ▸ heH⟩, heq.symm⟩
  have hsum_deg : ∑ i : Fin 7, edgeDeg H i = 2 * H.card := by
    dsimp only [edgeDeg]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hpt : ∀ e ∈ H, (∑ i : Fin 7, if edgeTouch i e = true then 1 else 0) = 2 := by
      intro e _; rw [← Finset.card_filter]; exact edgeTouch_count e
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Step 2: `H` contains a triangle `(a, b, c)` (Mantel on `7` vertices: `4 |H| ≤ 49`, `|H| ≤ 12 < 15`)
  have htri : ∃ a b c : Fin 7, GH.Adj a b ∧ GH.Adj a c ∧ GH.Adj b c := by
    by_contra hnotri
    push Not at hnotri
    have hdisj_nb : ∀ e ∈ H, edgeDeg H (edgeI e) + edgeDeg H (edgeJ e) ≤ 7 := by
      intro e he
      rw [← hnb_card (edgeI e), ← hnb_card (edgeJ e)]
      have hdisj : Disjoint (Finset.univ.filter fun w : Fin 7 => GH.Adj (edgeI e) w)
          (Finset.univ.filter fun w : Fin 7 => GH.Adj (edgeJ e) w) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        have ha1 := (Finset.mem_filter.mp h1).2
        have ha2 := (Finset.mem_filter.mp h2).2
        have he_eq : e = edgeOfPair (edgeI e) (edgeJ e) :=
          edge_eq_edgeOfPair (edgeI_ne_edgeJ e)
            ((edgeTouch_iff _ _).mpr (Or.inl rfl)) ((edgeTouch_iff _ _).mpr (Or.inr rfl))
        exact hnotri (edgeI e) (edgeJ e) w ⟨edgeI_ne_edgeJ e, he_eq ▸ he⟩ ha1 ha2
      calc _ = ((Finset.univ.filter fun w : Fin 7 => GH.Adj (edgeI e) w) ∪
                (Finset.univ.filter fun w : Fin 7 => GH.Adj (edgeJ e) w)).card :=
                (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 7 := by decide
    have hsum_sq_eq : ∑ i : Fin 7, (edgeDeg H i) * (edgeDeg H i) =
        ∑ e ∈ H, (edgeDeg H (edgeI e) + edgeDeg H (edgeJ e)) := by
      have hlhs : ∑ i : Fin 7, edgeDeg H i * edgeDeg H i =
          ∑ i : Fin 7, ∑ e ∈ H, if edgeTouch i e = true then edgeDeg H i else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
      rw [hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hflt : Finset.univ.filter (fun i : Fin 7 => edgeTouch i e = true) =
          ({edgeI e, edgeJ e} : Finset (Fin 7)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, edgeTouch_iff]; tauto
      rw [← Finset.sum_filter, hflt, Finset.sum_pair (edgeI_ne_edgeJ e)]
    have hsum_sq_le : ∑ i : Fin 7, edgeDeg H i * edgeDeg H i ≤ 7 * H.card := by
      rw [hsum_sq_eq]
      calc ∑ e ∈ H, (edgeDeg H (edgeI e) + edgeDeg H (edgeJ e))
          ≤ ∑ _e ∈ H, 7 := Finset.sum_le_sum hdisj_nb
        _ = 7 * H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    -- Pure-`ℤ` Cauchy–Schwarz on `Fin 7`: `(∑ d_i)² ≤ 7 ∑ d_i²`
    have hcs : ((∑ i : Fin 7, edgeDeg H i : ℕ) : ℤ) ^ 2 ≤
        7 * ((∑ i : Fin 7, edgeDeg H i * edgeDeg H i : ℕ) : ℤ) := by
      have hnn : (0 : ℤ) ≤ ∑ i : Fin 7, ∑ j : Fin 7,
          ((edgeDeg H i : ℤ) - (edgeDeg H j : ℤ)) * ((edgeDeg H i : ℤ) - (edgeDeg H j : ℤ)) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have hexp : (∑ i : Fin 7, ∑ j : Fin 7,
          ((edgeDeg H i : ℤ) - (edgeDeg H j : ℤ)) * ((edgeDeg H i : ℤ) - (edgeDeg H j : ℤ))) =
          14 * ((∑ i : Fin 7, edgeDeg H i * edgeDeg H i : ℕ) : ℤ) -
          2 * (((∑ i : Fin 7, edgeDeg H i : ℕ) : ℤ) ^ 2) := by
        have hpt : ∀ i j : Fin 7,
            ((edgeDeg H i : ℤ) - (edgeDeg H j : ℤ)) * ((edgeDeg H i : ℤ) - (edgeDeg H j : ℤ)) =
            (edgeDeg H i : ℤ) * (edgeDeg H i : ℤ) - 2 * ((edgeDeg H i : ℤ) * (edgeDeg H j : ℤ)) +
            (edgeDeg H j : ℤ) * (edgeDeg H j : ℤ) := fun _ _ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_mul]
        have hA : (∑ i : Fin 7, ∑ _j : Fin 7, (edgeDeg H i : ℤ) * (edgeDeg H i : ℤ)) =
            7 * ∑ i : Fin 7, (edgeDeg H i : ℤ) * (edgeDeg H i : ℤ) := by
          simp [Finset.sum_const, Finset.mul_sum]
        have hB : (∑ _i : Fin 7, ∑ j : Fin 7, (edgeDeg H j : ℤ) * (edgeDeg H j : ℤ)) =
            7 * ∑ j : Fin 7, (edgeDeg H j : ℤ) * (edgeDeg H j : ℤ) := by
          simp [Finset.sum_const]
        have hC : (∑ i : Fin 7, ∑ j : Fin 7, 2 * ((edgeDeg H i : ℤ) * (edgeDeg H j : ℤ))) =
            2 * ((∑ i : Fin 7, (edgeDeg H i : ℤ)) * (∑ j : Fin 7, (edgeDeg H j : ℤ))) := by
          simp_rw [← Finset.mul_sum]; rw [Finset.sum_mul]
        rw [hA, hB, hC]; ring
      linarith
    rw [hsum_deg] at hcs
    have hleZ : ((∑ i : Fin 7, edgeDeg H i * edgeDeg H i : ℕ) : ℤ) ≤ 7 * (H.card : ℤ) := by
      exact_mod_cast hsum_sq_le
    have hcZ : (15 : ℤ) ≤ (H.card : ℤ) := by exact_mod_cast hcard
    push_cast at hcs
    nlinarith
  obtain ⟨a, b, c, hab, hac, hbc⟩ := htri
  -- Step 3: `GH` is connected (`∀ v : Fin 7, GH.Reachable a v`)
  have hconn : ∀ v : Fin 7, GH.Reachable a v := by
    classical
    let C : Finset (Fin 7) := Finset.univ.filter fun v : Fin 7 => GH.Reachable a v
    have hsub_C : ∀ u ∈ C, ∀ w : Fin 7, GH.Adj u w → w ∈ C := by
      intro u hu w huw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hu).2.trans (SimpleGraph.Adj.reachable huw)⟩
    have hsub_Cc : ∀ u ∈ Cᶜ, ∀ w : Fin 7, GH.Adj u w → w ∈ Cᶜ := by
      intro u hu w huw
      exact Finset.mem_compl.mpr fun hwC => (Finset.mem_compl.mp hu) (hsub_C w hwC u huw.symm)
    have hdeg_in : ∀ (S : Finset (Fin 7)), (∀ u ∈ S, ∀ w : Fin 7, GH.Adj u w → w ∈ S) →
        ∀ u ∈ S, edgeDeg H u ≤ S.card - 1 := by
      intro S hclosed u hu
      rw [← hnb_card u]
      have hsub : (Finset.univ.filter fun w : Fin 7 => GH.Adj u w) ⊆ S.erase u := by
        intro w hw
        have hadj := (Finset.mem_filter.mp hw).2
        exact Finset.mem_erase.mpr ⟨hadj.1.symm, hclosed u hu w hadj⟩
      calc _ ≤ (S.erase u).card := Finset.card_le_card hsub
        _ = S.card - 1 := Finset.card_erase_of_mem hu
    have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl a⟩⟩
    have hC_card_sum : C.card + Cᶜ.card = 7 := by
      rw [← Finset.card_union_of_disjoint disjoint_compl_right, Finset.union_compl]; decide
    have hC_eq7 : C.card = 7 := by
      by_contra hne7
      have hCc_pos : 1 ≤ Cᶜ.card := by omega
      have hC_ne1 : C.card ≠ 1 := by
        intro h1
        have hle0 := hdeg_in C hsub_C a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl a⟩)
        have hge1 := hmin a
        omega
      have hCc_ne1 : Cᶜ.card ≠ 1 := by
        intro h1
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hCc_pos
        have hle0 := hdeg_in Cᶜ hsub_Cc u₀ hu₀
        have hge1 := hmin u₀
        omega
      have hsum_le : 2 * H.card ≤ C.card * (C.card - 1) + Cᶜ.card * (Cᶜ.card - 1) := by
        rw [← hsum_deg]
        have huniv : (Finset.univ : Finset (Fin 7)) = C ∪ Cᶜ := (Finset.union_compl C).symm
        rw [huniv, Finset.sum_union disjoint_compl_right]
        exact Nat.add_le_add
          (le_trans (Finset.sum_le_sum (hdeg_in C hsub_C)) (by rw [Finset.sum_const, smul_eq_mul]))
          (le_trans (Finset.sum_le_sum (hdeg_in Cᶜ hsub_Cc)) (by rw [Finset.sum_const, smul_eq_mul]))
      have hcases : C.card = 2 ∨ C.card = 3 ∨ C.card = 4 ∨ C.card = 5 := by omega
      have hCc_eq : Cᶜ.card = 7 - C.card := by omega
      rcases hcases with hc | hc | hc | hc <;> rw [hc] at hCc_eq hsum_le <;> rw [hCc_eq] at hsum_le <;> omega
    have hC_univ : C = Finset.univ := Finset.eq_univ_of_card C (by simpa using hC_eq7)
    intro v
    have hv : v ∈ C := hC_univ ▸ Finset.mem_univ v
    exact (Finset.mem_filter.mp hv).2
  -- Step 4: Every `Pi.single v 1` lies in `LinearMap.range (incB.comp (suppSub H).subtype)`
  let φ : suppSub H →ₗ[ℚ] (Fin 7 → ℚ) := incB.comp (suppSub H).subtype
  have hdelta : ∀ {u w : Fin 7}, GH.Adj u w →
      ∃ x : suppSub H, φ x = Pi.single (M := fun _ : Fin 7 => ℚ) u (1 : ℚ) +
        Pi.single (M := fun _ : Fin 7 => ℚ) w (1 : ℚ) := by
    intro u w ⟨hne, hmem⟩
    let e := edgeOfPair u w
    refine ⟨⟨Pi.single (M := fun _ : Fin 21 => ℚ) e (1 : ℚ), fun e' he' => by
      have hne' : e' ≠ e := fun h => he' (h ▸ hmem)
      simp [hne']⟩, ?_⟩
    funext i
    change (∑ e' : Fin 21, if edgeTouch i e' then Pi.single (M := fun _ : Fin 21 => ℚ) e (1 : ℚ) e' else 0) =
      Pi.single (M := fun _ : Fin 7 => ℚ) u (1 : ℚ) i +
      Pi.single (M := fun _ : Fin 7 => ℚ) w (1 : ℚ) i
    have hpt : ∀ e' : Fin 21,
        (if edgeTouch i e' then Pi.single (M := fun _ : Fin 21 => ℚ) e (1 : ℚ) e' else 0) =
        if e' = e then (if edgeTouch i e then 1 else 0) else 0 := by
      intro e'
      by_cases h : e' = e
      · subst h; simp
      · simp [h]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hiff := edgeTouch_eq_iff_mem hne (edgeTouch_edgeOfPair hne).1 (edgeTouch_edgeOfPair hne).2 i
    by_cases hi1 : i = u
    · subst hi1
      have ht : edgeTouch i e = true := hiff.mpr (Or.inl rfl)
      simp [ht, hne]
    · by_cases hi2 : i = w
      · subst hi2
        have ht : edgeTouch i e = true := hiff.mpr (Or.inr rfl)
        simp [ht, hne.symm]
      · have hf : edgeTouch i e = false := Bool.eq_false_iff.mpr fun ht => by
          rcases hiff.mp ht with rfl | rfl <;> contradiction
        simp [hf, hi1, hi2]
  have ha_in : Pi.single a (1 : ℚ) ∈ LinearMap.range φ := by
    obtain ⟨xab, hxab⟩ := hdelta hab
    obtain ⟨xac, hxac⟩ := hdelta hac
    obtain ⟨xbc, hxbc⟩ := hdelta hbc
    refine ⟨(1 / 2 : ℚ) • (xab + xac - xbc), ?_⟩
    rw [map_smul, map_sub, map_add, hxab, hxac, hxbc]
    funext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
  have hwalk : ∀ {u w : Fin 7}, GH.Walk u w →
      Pi.single u (1 : ℚ) ∈ LinearMap.range φ → Pi.single w (1 : ℚ) ∈ LinearMap.range φ := by
    intro u w p
    induction p with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      apply ih
      obtain ⟨ex, hex⟩ := hx
      obtain ⟨exy, hexy⟩ := hdelta hxy
      refine ⟨exy - ex, ?_⟩
      rw [map_sub, hexy, hex]
      funext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hall_single : ∀ v : Fin 7, Pi.single v (1 : ℚ) ∈ LinearMap.range φ := fun v =>
    (hconn v).elim fun p => hwalk p ha_in
  have hsurj : Function.Surjective φ := by
    intro y
    have hy : y = ∑ v : Fin 7, y v • Pi.single v (1 : ℚ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    have hmem : y ∈ LinearMap.range φ := by
      rw [hy]
      exact (LinearMap.range φ).sum_mem fun v _ => (LinearMap.range φ).smul_mem (y v) (hall_single v)
    exact hmem
  -- Step 5: `finrank (ker incB ⊓ suppSub H) = H.card - 7` via rank-nullity on `φ`
  have hker_equiv : (LinearMap.ker φ) ≃ₗ[ℚ]
      (LinearMap.ker incB ⊓ suppSub H : Submodule ℚ (Fin 21 → ℚ)) :=
    { toFun := fun x => ⟨x.1.1, ⟨x.2, x.1.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrange_top : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange_top, finrank_top, Module.finrank_pi, Fintype.card_fin, finrank_suppSub H,
    hker_equiv.finrank_eq] at hrn
  exact ⟨hsurj, by omega⟩

/-- Full `K₇` (`H = univ`, `|H| = 21`) surjectivity & `dim ker incB = 14`. -/
private lemma finrank_ker_incB : Module.finrank ℚ (LinearMap.ker incB) = 14 := by
  have hcard : 15 ≤ (Finset.univ : Finset (Fin 21)).card := by decide
  have hmin : ∀ i : Fin 7, 1 ≤ edgeDeg Finset.univ i := by decide
  have hdim := (incB_surjective_on_supp hcard hmin).2
  have htop : suppSub (Finset.univ : Finset (Fin 21)) = ⊤ := by
    ext x; simp [suppSub]
  rw [htop, inf_top_eq] at hdim
  simpa using hdim

/-- Exact translation of `subAq` across `qSpaceEquiv`:
`Q ∈ subAq ↔ (∀ e, column e of X ∈ ker incB) ∧ (∀ e, row e of Y ∈ ker incB)`. -/
private lemma mem_subAq_iff_xyz (Q : QSpace) :
    Q ∈ subAq ↔
      (∀ e : Fin 21, (fun e' => (qSpaceEquiv Q).1.1 e' e) ∈ LinearMap.ker incB) ∧
      (∀ e : Fin 21, (fun e' => (qSpaceEquiv Q).2.1.1 e e') ∈ LinearMap.ker incB) := by
  have hcn_sum_split : ∀ (i : Fin 7) (u : Fin 42),
      (∑ w : Fin 42, if orbitTouch i w then Q.1 u w else 0) =
        ∑ e' : Fin 21, if edgeTouch i e' then
          (Q.1 u (orbPair e' false) + Q.1 u (orbPair e' true)) else 0 := by
    intro i u
    rw [← Fintype.sum_equiv orbEquiv.symm
      (fun p => if orbitTouch i (orbPair p.1 p.2) then Q.1 u (orbPair p.1 p.2) else 0)
      (fun w => if orbitTouch i w then Q.1 u w else 0)
      (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e' _ => ?_
    simp only [Fintype.sum_bool, orbitTouch_orbPair]
    split_ifs <;> ring
  have hdeg_of_cn : (∀ i : Fin 7, ∀ u : Fin 42,
      ∑ w : Fin 42, (if orbitTouch i w then Q.1 u w else 0) = 0) →
      ∀ u : Fin 42, ∑ v : Fin 42, Q.1 u v = 0 := by
    intro hcn u
    have hdouble : (∑ i : Fin 7, ∑ w : Fin 42, if orbitTouch i w then Q.1 u w else 0) =
        2 * ∑ w : Fin 42, Q.1 u w := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcnt : (Finset.univ.filter fun i : Fin 7 => orbitTouch i w = true).card = 2 := by
        simp_rw [orbitTouch_eq_edgeTouch]; exact edgeTouch_count (orbEdge w)
      rw [hcnt]; norm_num
    have h0 : ∑ i : Fin 7, ∑ w : Fin 42, (if orbitTouch i w then Q.1 u w else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => hcn i u
    linarith
  constructor
  · intro hQ
    refine ⟨fun e => ?_, fun e => ?_⟩
    · ext i
      change (∑ e' : Fin 21, if edgeTouch i e' then (qSpaceEquiv Q).1.1 e' e else 0) = 0
      have h0 := hQ.2 i (orbPair e false)
      have h1 := hQ.2 i (orbPair e true)
      rw [hcn_sum_split] at h0 h1
      have hadd : (∑ e' : Fin 21, if edgeTouch i e' then (qSpaceEquiv Q).1.1 e' e else 0) =
          (∑ e' : Fin 21, if edgeTouch i e' then
            (Q.1 (orbPair e false) (orbPair e' false) + Q.1 (orbPair e false) (orbPair e' true)) else 0) +
          (∑ e' : Fin 21, if edgeTouch i e' then
            (Q.1 (orbPair e true) (orbPair e' false) + Q.1 (orbPair e true) (orbPair e' true)) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e' _ => ?_
        rw [qSpaceEquiv_X]
        split_ifs
        · rw [Q.2.1 (orbPair e' false), Q.2.1 (orbPair e' false),
            Q.2.1 (orbPair e' true), Q.2.1 (orbPair e' true)]; ring
        · ring
      rw [hadd, h0, h1, add_zero]
    · ext i
      change (∑ e' : Fin 21, if edgeTouch i e' then (qSpaceEquiv Q).2.1.1 e e' else 0) = 0
      have h0 := hQ.2 i (orbPair e false)
      have h1 := hQ.2 i (orbPair e true)
      rw [hcn_sum_split] at h0 h1
      have hsub : (∑ e' : Fin 21, if edgeTouch i e' then (qSpaceEquiv Q).2.1.1 e e' else 0) =
          (∑ e' : Fin 21, if edgeTouch i e' then
            (Q.1 (orbPair e false) (orbPair e' false) + Q.1 (orbPair e false) (orbPair e' true)) else 0) -
          (∑ e' : Fin 21, if edgeTouch i e' then
            (Q.1 (orbPair e true) (orbPair e' false) + Q.1 (orbPair e true) (orbPair e' true)) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e' _ => by rw [qSpaceEquiv_Y]; split_ifs <;> ring
      rw [hsub, h0, h1, sub_zero]
  · rintro ⟨hX, hY⟩
    have hcn : ∀ i : Fin 7, ∀ u : Fin 42,
        ∑ w : Fin 42, (if orbitTouch i w then Q.1 u w else 0) = 0 := by
      intro i u
      set e := orbEdge u
      set s := orbSideBool u
      have hu : u = orbPair e s := (orbPair_orbEdge_orbSideBool u).symm
      rw [hu, hcn_sum_split]
      have hXi : (∑ e' : Fin 21, if edgeTouch i e' then (qSpaceEquiv Q).1.1 e' e else 0) = 0 :=
        congrArg (fun f => f i) (hX e)
      have hYi : (∑ e' : Fin 21, if edgeTouch i e' then (qSpaceEquiv Q).2.1.1 e e' else 0) = 0 :=
        congrArg (fun f => f i) (hY e)
      have hcomb :
          (∑ e' : Fin 21, if edgeTouch i e' then
            (Q.1 (orbPair e s) (orbPair e' false) + Q.1 (orbPair e s) (orbPair e' true)) else 0) =
          ((∑ e' : Fin 21, if edgeTouch i e' then (qSpaceEquiv Q).1.1 e' e else 0) +
           (if s then -1 else 1) *
             (∑ e' : Fin 21, if edgeTouch i e' then (qSpaceEquiv Q).2.1.1 e e' else 0)) / 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e' _ => ?_
        rw [qSpaceEquiv_X, qSpaceEquiv_Y]
        by_cases hte : edgeTouch i e' = true
        · cases s <;> simp only [hte, ↓reduceIte, Bool.false_eq_true] <;>
          · rw [Q.2.1 (orbPair e' false), Q.2.1 (orbPair e' false),
              Q.2.1 (orbPair e' true), Q.2.1 (orbPair e' true)]; ring
        · cases s <;> simp only [hte, ↓reduceIte, Bool.false_eq_true] <;> ring
      rw [hcomb, hXi, hYi]; ring
    exact ⟨hdeg_of_cn hcn, hcn⟩

/-- **Exact `861`-Variable `QSpace` Dimension & Base `A_q` Rank `273`:**
Proves conceptually over `ℚ` (via `qSpaceEquiv : QSpace ≃ₗ[ℚ] Sym21 × Hollow21 × Sym0_21`) that:
1. `Module.finrank ℚ QSpace = 861` (`231 + 420 + 210`);
2. `Module.finrank ℚ subAq = 588` (`105 + 21 * 13 + 210`);
3. `sysRank subAq = Module.finrank ℚ (QSpace ⧸ subAq) = 273` (`126 + 147`). -/
theorem p2_qspace_base_rank_273 :
    Module.finrank ℚ QSpace = 861 ∧
    Module.finrank ℚ subAq = 588 ∧
    sysRank subAq = 273 := by
  have hQ861 : Module.finrank ℚ QSpace = 861 := by
    rw [qSpaceEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod,
      finrank_symSub_top 21, finrank_hollow21, finrank_sym0_21]
  -- `subAq ≃ₗ[ℚ] symSub (ker incB) × (∀ e' : Fin 21, ker incB ⊓ suppSub (univ.erase e')) × Sym0_21`
  let eAq : subAq ≃ₗ[ℚ]
      symSub (LinearMap.ker incB) ×
      (∀ e' : Fin 21, (LinearMap.ker incB ⊓ suppSub (Finset.univ.erase e') : Submodule ℚ (Fin 21 → ℚ))) ×
      Sym0_21 :=
    { toFun := fun Q =>
        (⟨(qSpaceEquiv Q.1).1.1, ⟨(qSpaceEquiv Q.1).1.2.1, ((mem_subAq_iff_xyz Q.1).mp Q.2).1⟩⟩,
         fun e' => ⟨fun e => (qSpaceEquiv Q.1).2.1.1 e' e,
           ⟨((mem_subAq_iff_xyz Q.1).mp Q.2).2 e', fun e he => by
              have heq : e = e' := by simpa [Finset.mem_erase] using he
              rw [heq]; exact (qSpaceEquiv Q.1).2.1.2 e'⟩⟩,
         (qSpaceEquiv Q.1).2.2)
      map_add' := fun Q₁ Q₂ => by
        have h := map_add qSpaceEquiv Q₁.1 Q₂.1
        apply Prod.ext
        · apply Subtype.ext; exact congrArg (fun p => p.1.1) h
        · apply Prod.ext
          · funext e'; apply Subtype.ext; funext e; exact congrArg (fun p => p.2.1.1 e' e) h
          · exact congrArg (fun p => p.2.2) h
      map_smul' := fun c Q => by
        have h := map_smul qSpaceEquiv c Q.1
        apply Prod.ext
        · apply Subtype.ext; exact congrArg (fun p => p.1.1) h
        · apply Prod.ext
          · funext e'; apply Subtype.ext; funext e; exact congrArg (fun p => p.2.1.1 e' e) h
          · exact congrArg (fun p => p.2.2) h
      invFun := fun P =>
        let raw : Sym21 × Hollow21 × Sym0_21 :=
          (⟨P.1.1, ⟨P.1.2.1, fun _ => trivial⟩⟩,
           ⟨fun e' e => (P.2.1 e').1 e, fun e' => (P.2.1 e').2.2 e' (Finset.notMem_erase _ _)⟩,
           P.2.2)
        ⟨qSpaceEquiv.symm raw, (mem_subAq_iff_xyz _).mpr (by
          rw [qSpaceEquiv.apply_symm_apply]
          exact ⟨P.1.2.2, fun e' => (P.2.1 e').2.1⟩)⟩
      left_inv := fun Q => by
        apply Subtype.ext
        exact qSpaceEquiv.symm_apply_apply Q.1
      right_inv := fun P => by
        rcases P with ⟨X, Y, Z⟩
        apply Prod.ext
        · apply Subtype.ext
          change (qSpaceEquiv (qSpaceEquiv.symm _)).1.1 = X.1
          rw [qSpaceEquiv.apply_symm_apply]
        · apply Prod.ext
          · funext e'; apply Subtype.ext; funext e
            change (qSpaceEquiv (qSpaceEquiv.symm _)).2.1.1 e' e = (Y e').1 e
            rw [qSpaceEquiv.apply_symm_apply]
          · change (qSpaceEquiv (qSpaceEquiv.symm _)).2.2 = Z
            rw [qSpaceEquiv.apply_symm_apply] }
  have hY_dim : ∀ e' : Fin 21,
      Module.finrank ℚ
        (LinearMap.ker incB ⊓ suppSub (Finset.univ.erase e') : Submodule ℚ (Fin 21 → ℚ)) = 13 := by
    intro e'
    have hcard : 15 ≤ (Finset.univ.erase e' : Finset (Fin 21)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; norm_num
    have hmin : ∀ i : Fin 7, 1 ≤ edgeDeg (Finset.univ.erase e') i := by
      revert e'; decide
    have h := (incB_surjective_on_supp hcard hmin).2
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at h
    exact h
  have hAq588 : Module.finrank ℚ subAq = 588 := by
    rw [eAq.finrank_eq, Module.finrank_prod, Module.finrank_prod, finrank_symSub, finrank_ker_incB,
      Module.finrank_pi_fintype, finrank_sym0_21]
    simp_rw [hY_dim]
    norm_num
  have hquot := Submodule.finrank_quotient_add_finrank subAq
  rw [hQ861, hAq588] at hquot
  exact ⟨hQ861, hAq588, by change Module.finrank ℚ (QSpace ⧸ subAq) = 273; linarith⟩

end LinearAlgebraBase

/-! ### Section 4: Master Conceptual Wave-30 Star-Forest Rank Law & Exact `Z0` Gap -/

section ForestRankLaw

/-- Combined solution subspace `Ab + F1 + F2 + Z0`. -/
def subAll (E : Finset (Fin 21)) : Submodule ℚ QSpace :=
  subAb E ⊓ subF1 E ⊓ subF2 E ⊓ subZ0 E

/-- Combined solution subspace `Ab + F1 + Z0` (without `F2`). -/
def subF1Z0 (E : Finset (Fin 21)) : Submodule ℚ QSpace :=
  subAb E ⊓ subF1 E ⊓ subZ0 E

/-- Combined solution subspace `Ab + F1 + F2` (without `Z0`). -/
def subF1F2 (E : Finset (Fin 21)) : Submodule ℚ QSpace :=
  subAb E ⊓ subF1 E ⊓ subF2 E

/-- Structure of a cherry `{x, y}` under a common `E`-neighbor `a` in any `K₃/P₄`-free forest `E`. -/
private lemma cherry_star_structure {E : Finset (Fin 21)} (hF : IsK3P4FreeForest E)
    {a x y : Fin 7} (hxy : x ≠ y) (hax_ne : a ≠ x) (hay_ne : a ≠ y)
    (hax : edgeOfPair a x ∈ E) (hay : edgeOfPair a y ∈ E) :
    2 ≤ edgeDeg E a ∧
    edgeDeg E x = 1 ∧
    edgeDeg E y = 1 ∧
    edgeOfPair x y ∉ E ∧
    (∀ f ∈ E, edgeTouch x f = true → f = edgeOfPair a x) ∧
    (∀ f ∈ E, edgeTouch y f = true → f = edgeOfPair a y) ∧
    (∀ f ∈ E, f ≠ edgeOfPair a x → f ≠ edgeOfPair a y → edgeDisj f (edgeOfPair x y) = true) ∧
    (∀ b : Fin 7, b ≠ x → edgeOfPair b x ∈ E → b = a) := by
  have hne_f : edgeOfPair a x ≠ edgeOfPair a y := by
    intro heq
    have hty := (edgeTouch_edgeOfPair hay_ne).2
    rw [← heq] at hty
    rcases (edgeTouch_eq_iff_mem hax_ne (edgeTouch_edgeOfPair hax_ne).1
        (edgeTouch_edgeOfPair hax_ne).2 y).mp hty with h | h
    · exact hay_ne h.symm
    · exact hxy h.symm
  have hda2 : 2 ≤ edgeDeg E a := by
    have hsub : ({edgeOfPair a x, edgeOfPair a y} : Finset (Fin 21)) ⊆
        E.filter (fun e => edgeTouch a e = true) := by
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hax, (edgeTouch_edgeOfPair hax_ne).1⟩
      · exact Finset.mem_filter.mpr ⟨hay, (edgeTouch_edgeOfPair hay_ne).1⟩
    calc 2 = ({edgeOfPair a x, edgeOfPair a y} : Finset (Fin 21)).card := (Finset.card_pair hne_f).symm
      _ ≤ edgeDeg E a := Finset.card_le_card hsub
  have hdeg1 : ∀ {z : Fin 7}, a ≠ z → edgeOfPair a z ∈ E → edgeDeg E z = 1 := by
    intro z haz hmem
    have htz := hF (edgeOfPair a z) hmem
    have hta := (edgeTouch_edgeOfPair haz).1
    have htz' := (edgeTouch_edgeOfPair haz).2
    rcases htz with hi | hj
    · rcases (edgeTouch_eq_iff_mem haz hta htz' (edgeI (edgeOfPair a z))).mp
          ((edgeTouch_iff _ _).mpr (Or.inl rfl)) with h | h
      · rw [h] at hi; omega
      · rwa [h] at hi
    · rcases (edgeTouch_eq_iff_mem haz hta htz' (edgeJ (edgeOfPair a z))).mp
          ((edgeTouch_iff _ _).mpr (Or.inr rfl)) with h | h
      · rw [h] at hj; omega
      · rwa [h] at hj
  have hdx1 : edgeDeg E x = 1 := hdeg1 hax_ne hax
  have hdy1 : edgeDeg E y = 1 := hdeg1 hay_ne hay
  have huniq : ∀ {z : Fin 7}, a ≠ z → edgeOfPair a z ∈ E → edgeDeg E z = 1 →
      ∀ f ∈ E, edgeTouch z f = true → f = edgeOfPair a z := by
    intro z haz hmem hdz f hfE htz
    have h1 : edgeOfPair a z ∈ E.filter (fun e => edgeTouch z e = true) :=
      Finset.mem_filter.mpr ⟨hmem, (edgeTouch_edgeOfPair haz).2⟩
    have h2 : f ∈ E.filter (fun e => edgeTouch z e = true) :=
      Finset.mem_filter.mpr ⟨hfE, htz⟩
    have hle1 : (E.filter fun e => edgeTouch z e = true).card ≤ 1 := by
      dsimp only [edgeDeg] at hdz; omega
    exact Finset.card_le_one.mp hle1 f h2 (edgeOfPair a z) h1
  have hux := huniq hax_ne hax hdx1
  have huy := huniq hay_ne hay hdy1
  have hxy_not : edgeOfPair x y ∉ E := by
    intro hmem
    have heq := hux (edgeOfPair x y) hmem (edgeTouch_edgeOfPair hxy).1
    have hty := (edgeTouch_edgeOfPair hxy).2
    rw [heq] at hty
    rcases (edgeTouch_eq_iff_mem hax_ne (edgeTouch_edgeOfPair hax_ne).1
        (edgeTouch_edgeOfPair hax_ne).2 y).mp hty with h | h
    · exact hay_ne h.symm
    · exact hxy h.symm
  have hdisj : ∀ f ∈ E, f ≠ edgeOfPair a x → f ≠ edgeOfPair a y →
      edgeDisj f (edgeOfPair x y) = true := by
    intro f hfE hfx hfy
    rw [edgeDisj_symm, edgeDisj_iff]
    have hnot : ∀ z : Fin 7, z = x ∨ z = y → edgeTouch z f = false := by
      intro z hz
      refine Bool.eq_false_iff.mpr fun ht => ?_
      rcases hz with rfl | rfl
      · exact hfx (hux f hfE ht)
      · exact hfy (huy f hfE ht)
    have hI := (edgeTouch_eq_iff_mem hxy (edgeTouch_edgeOfPair hxy).1
      (edgeTouch_edgeOfPair hxy).2 (edgeI (edgeOfPair x y))).mp
      ((edgeTouch_iff _ _).mpr (Or.inl rfl))
    have hJ := (edgeTouch_eq_iff_mem hxy (edgeTouch_edgeOfPair hxy).1
      (edgeTouch_edgeOfPair hxy).2 (edgeJ (edgeOfPair x y))).mp
      ((edgeTouch_iff _ _).mpr (Or.inr rfl))
    exact ⟨hnot _ hI, hnot _ hJ⟩
  have huniq_a : ∀ b : Fin 7, b ≠ x → edgeOfPair b x ∈ E → b = a := by
    intro b hbx hmem
    have heq := hux (edgeOfPair b x) hmem (edgeTouch_edgeOfPair hbx).2
    have htb := (edgeTouch_edgeOfPair hbx).1
    rw [heq] at htb
    rcases (edgeTouch_eq_iff_mem hax_ne (edgeTouch_edgeOfPair hax_ne).1
        (edgeTouch_edgeOfPair hax_ne).2 b).mp htb with h | h
    · exact h
    · exact (hbx h).elim
  exact ⟨hda2, hdx1, hdy1, hxy_not, hux, huy, hdisj, huniq_a⟩

/-- **Exact Cherry Count Formula for Any Star Forest (`K₃/P₄`-Free Forest):**
For any `IsK3P4FreeForest E`, `(forestCherries E).card = ∑ a : Fin 7, (edgeDeg E a).choose 2`. -/
private lemma card_forestCherries {E : Finset (Fin 21)} (hF : IsK3P4FreeForest E) :
    (forestCherries E).card = ∑ a : Fin 7, (edgeDeg E a).choose 2 := by
  let cherriesAt : Fin 7 → Finset (Fin 21) := fun a =>
    Finset.univ.filter fun e' : Fin 21 =>
      e' ∉ E ∧ a ≠ edgeI e' ∧ a ≠ edgeJ e' ∧
      edgeOfPair a (edgeI e') ∈ E ∧ edgeOfPair a (edgeJ e') ∈ E
  have hbiU : forestCherries E = Finset.univ.biUnion cherriesAt := by
    ext e'
    simp only [forestCherries, cherriesAt, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    exact ⟨fun ⟨h1, a, h2⟩ => ⟨a, h1, h2⟩, fun ⟨a, h1, h2⟩ => ⟨h1, a, h2⟩⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 7)) : Set (Fin 7)) cherriesAt := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e' ha hb
    obtain ⟨_, hax, hay, h1, h2⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨_, hbx, _, h3, _⟩ := (Finset.mem_filter.mp hb).2
    have hstr := cherry_star_structure hF (edgeI_ne_edgeJ e') hax hay h1 h2
    exact hab (hstr.2.2.2.2.2.2.2 b hbx h3).symm
  rw [hbiU, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun a _ => ?_
  let Ca : Finset (Finset (Fin 21)) := (E.filter fun f => edgeTouch a f = true).powersetCard 2
  have hCa_card : Ca.card = (edgeDeg E a).choose 2 := Finset.card_powersetCard 2 _
  rw [← hCa_card]
  refine Finset.card_bij
    (fun e' _ => ({edgeOfPair a (edgeI e'), edgeOfPair a (edgeJ e')} : Finset (Fin 21)))
    ?_ ?_ ?_
  · intro e' he'
    obtain ⟨_, hax, hay, h1, h2⟩ := (Finset.mem_filter.mp he').2
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h1, (edgeTouch_edgeOfPair hax).1⟩
      · exact Finset.mem_filter.mpr ⟨h2, (edgeTouch_edgeOfPair hay).1⟩
    · apply Finset.card_pair
      intro heq
      have htj := (edgeTouch_edgeOfPair hay).2
      rw [← heq] at htj
      rcases (edgeTouch_eq_iff_mem hax (edgeTouch_edgeOfPair hax).1
          (edgeTouch_edgeOfPair hax).2 (edgeJ e')).mp htj with h | h
      · exact hay h.symm
      · exact edgeI_ne_edgeJ e' h.symm
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨_, h1x, h1y, _, _⟩ := (Finset.mem_filter.mp he₁).2
    obtain ⟨_, h2x, h2y, _, _⟩ := (Finset.mem_filter.mp he₂).2
    have hmem1 : edgeOfPair a (edgeI e₁) ∈ ({edgeOfPair a (edgeI e₂), edgeOfPair a (edgeJ e₂)} : Finset (Fin 21)) :=
      heq ▸ Finset.mem_insert_self _ _
    have hmem2 : edgeOfPair a (edgeJ e₁) ∈ ({edgeOfPair a (edgeI e₂), edgeOfPair a (edgeJ e₂)} : Finset (Fin 21)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hother : ∀ {z w : Fin 7}, a ≠ z → a ≠ w → edgeOfPair a z = edgeOfPair a w → z = w := by
      intro z w haz haw h
      have htw := (edgeTouch_edgeOfPair haw).2
      rw [← h] at htw
      rcases (edgeTouch_eq_iff_mem haz (edgeTouch_edgeOfPair haz).1
          (edgeTouch_edgeOfPair haz).2 w).mp htw with h1 | h1
      · exact (haw h1.symm).elim
      · exact h1.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have he1_eq : e₁ = edgeOfPair (edgeI e₁) (edgeJ e₁) :=
      edge_eq_edgeOfPair (edgeI_ne_edgeJ e₁) ((edgeTouch_iff _ _).mpr (Or.inl rfl))
        ((edgeTouch_iff _ _).mpr (Or.inr rfl))
    have he2_eq : e₂ = edgeOfPair (edgeI e₂) (edgeJ e₂) :=
      edge_eq_edgeOfPair (edgeI_ne_edgeJ e₂) ((edgeTouch_iff _ _).mpr (Or.inl rfl))
        ((edgeTouch_iff _ _).mpr (Or.inr rfl))
    rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
    · have hi := hother h1x h2x h1
      have hj := hother h1y h2x h2
      exact (edgeI_ne_edgeJ e₁ (hi.trans hj.symm)).elim
    · rw [he1_eq, hother h1x h2x h1, hother h1y h2y h2, ← he2_eq]
    · rw [he1_eq, hother h1x h2y h1, hother h1y h2x h2, edgeOfPair_symm, ← he2_eq]
    · have hi := hother h1x h2y h1
      have hj := hother h1y h2y h2
      exact (edgeI_ne_edgeJ e₁ (hi.trans hj.symm)).elim
  · intro S hS
    obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨f₁, f₂, hf12, rfl⟩ := Finset.card_eq_two.mp hScard
    have hf1 := Finset.mem_filter.mp (hSsub (Finset.mem_insert_self _ _))
    have hf2 := Finset.mem_filter.mp (hSsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    obtain ⟨hxa, _, hf1_eq⟩ := edgeTouch_other hf1.2
    obtain ⟨hya, _, hf2_eq⟩ := edgeTouch_other hf2.2
    set x := edgeOther f₁ a
    set y := edgeOther f₂ a
    have hxy : x ≠ y := fun h => hf12 (by rw [hf1_eq, hf2_eq, h])
    have hax : edgeOfPair a x ∈ E := hf1_eq ▸ hf1.1
    have hay : edgeOfPair a y ∈ E := hf2_eq ▸ hf2.1
    have hstr := cherry_star_structure hF hxy hxa.symm hya.symm hax hay
    set e' := edgeOfPair x y
    have hI := (edgeTouch_eq_iff_mem hxy (edgeTouch_edgeOfPair hxy).1
      (edgeTouch_edgeOfPair hxy).2 (edgeI e')).mp ((edgeTouch_iff _ _).mpr (Or.inl rfl))
    have hJ := (edgeTouch_eq_iff_mem hxy (edgeTouch_edgeOfPair hxy).1
      (edgeTouch_edgeOfPair hxy).2 (edgeJ e')).mp ((edgeTouch_iff _ _).mpr (Or.inr rfl))
    have he'_mem : e' ∈ cherriesAt a := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstr.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · rcases hI with h | h <;> rw [h] <;> [exact hxa.symm; exact hya.symm]
      · rcases hJ with h | h <;> rw [h] <;> [exact hxa.symm; exact hya.symm]
      · rcases hI with h | h <;> rw [h] <;> [exact hax; exact hay]
      · rcases hJ with h | h <;> rw [h] <;> [exact hax; exact hay]
    refine ⟨e', he'_mem, ?_⟩
    rcases hI with h1 | h1 <;> rcases hJ with h2 | h2
    · exact (edgeI_ne_edgeJ e' (h1.trans h2.symm)).elim
    · rw [h1, h2, ← hf1_eq, ← hf2_eq]
    · rw [h1, h2, ← hf1_eq, ← hf2_eq, Finset.pair_comm]
    · exact (edgeI_ne_edgeJ e' (h1.trans h2.symm)).elim

/-- On `subAq`, `subF2 E` is equivalent to summing `(Q(u₀(e), v) + Q(u₁(e), v))` over `e ∈ E`
touching `a`, and hence `subAb E ⊓ subF1 E ⊓ subZ0 E ≤ subF2 E`. -/
private lemma mem_subF2_iff_of_mem_subAq {E : Finset (Fin 21)} {Q : QSpace} (hAq : Q ∈ subAq) :
    Q ∈ subF2 E ↔
      ∀ a : Fin 7, 1 ≤ edgeDeg E a → ∀ v : Fin 42, v ∉ forestOrbs E → orbitTouch a v = false →
        ∑ e ∈ E.filter (fun e => edgeTouch a e = true),
          (Q.1 (orbPair e false) v + Q.1 (orbPair e true) v) = 0 := by
  have hsum_split : ∀ (a : Fin 7) (v : Fin 42),
      (∑ u ∈ forestRemOrbs E a, Q.1 u v) +
      (∑ e ∈ E.filter (fun e => edgeTouch a e = true),
        (Q.1 (orbPair e false) v + Q.1 (orbPair e true) v)) = 0 := by
    intro a v
    have hcn := hAq.2 a v
    have hTa : (∑ u ∈ Finset.univ.filter (fun u : Fin 42 => orbitTouch a u = true), Q.1 u v) = 0 := by
      rw [Finset.sum_filter]
      have hsym : (∑ u : Fin 42, if orbitTouch a u = true then Q.1 u v else 0) =
          ∑ u : Fin 42, if orbitTouch a u = true then Q.1 v u else 0 :=
        Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [Q.2.1]
      rw [hsym, hcn]
    let Fa : Finset (Fin 42) := Finset.univ.filter fun u : Fin 42 =>
      orbitTouch a u = true ∧ orbEdge u ∈ E
    have hTa_eq : (Finset.univ.filter fun u : Fin 42 => orbitTouch a u = true) =
        forestRemOrbs E a ∪ Fa := by
      ext u
      simp only [forestRemOrbs, Fa, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hdisj : Disjoint (forestRemOrbs E a) Fa := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
    rw [hTa_eq, Finset.sum_union hdisj] at hTa
    have hFa_eq : Fa = (E.filter fun e => edgeTouch a e = true).biUnion
        (fun e => ({orbPair e false, orbPair e true} : Finset (Fin 42))) := by
      ext u
      simp only [Fa, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨htu, hue⟩
        refine ⟨orbEdge u, ⟨hue, by rwa [← orbitTouch_eq_edgeTouch]⟩, ?_⟩
        cases hs : orbSideBool u
        · left; exact (orbPair_orbEdge_orbSideBool u).symm.trans (by rw [hs])
        · right; exact (orbPair_orbEdge_orbSideBool u).symm.trans (by rw [hs])
      · rintro ⟨e, ⟨heE, hea⟩, rfl | rfl⟩
        · exact ⟨by rwa [orbitTouch_orbPair], by rwa [orbEdge_orbPair]⟩
        · exact ⟨by rwa [orbitTouch_orbPair], by rwa [orbEdge_orbPair]⟩
    have hFa_disj : Set.PairwiseDisjoint
        ((E.filter fun e => edgeTouch a e = true) : Set (Fin 21))
        (fun e => ({orbPair e false, orbPair e true} : Finset (Fin 42))) := by
      intro e₁ _ e₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have he1 : orbEdge u = e₁ := by rcases h1 with rfl | rfl <;> exact orbEdge_orbPair _ _
      have he2 : orbEdge u = e₂ := by rcases h2 with rfl | rfl <;> exact orbEdge_orbPair _ _
      exact hne (he1.symm.trans he2)
    have hsum_Fa : ∑ u ∈ Fa, Q.1 u v =
        ∑ e ∈ E.filter (fun e => edgeTouch a e = true),
          (Q.1 (orbPair e false) v + Q.1 (orbPair e true) v) := by
      rw [hFa_eq, Finset.sum_biUnion hFa_disj]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hne01 : orbPair e false ≠ orbPair e true := fun h => by
        have := (orbPair_inj h).2; simp at this
      rw [Finset.sum_pair hne01]
    rw [hsum_Fa] at hTa
    exact hTa
  constructor
  · intro hF2 a ha v hv htv
    have h1 := hF2 a ha v hv htv
    have h2 := hsum_split a v
    linarith
  · intro hE a ha v hv htv
    have h1 := hE a ha v hv htv
    have h2 := hsum_split a v
    linarith

/-- **`F2` Redundancy Theorem:**
For **ANY** edge subset `E : Finset (Fin 21)`, `F2` lies in the span of `Ab + F1 + Z0`, i.e.,
`subAll E = subF1Z0 E`. -/
theorem p2_forest_subAll_eq_subF1Z0 (E : Finset (Fin 21)) :
    subAll E = subF1Z0 E := by
  ext Q
  simp only [subAll, subF1Z0, Submodule.mem_inf]
  constructor
  · rintro ⟨⟨⟨hAb, hF1⟩, _⟩, hZ0⟩; exact ⟨⟨hAb, hF1⟩, hZ0⟩
  · rintro ⟨⟨hAb, hF1⟩, hZ0⟩
    refine ⟨⟨⟨hAb, hF1⟩, ?_⟩, hZ0⟩
    rw [mem_subF2_iff_of_mem_subAq hAb.1]
    intro a _ v hv _
    refine Finset.sum_eq_zero fun e he => ?_
    have heE := (Finset.mem_filter.mp he).1
    cases hd : edgeDisj e (orbEdge v)
    · exact hZ0 e heE v hv hd
    · exact hF1 e heE v hv hd

/-- Translation of `subAb`, `subF1`, `subZ0`, `subF2` into `(X, Y, Z) = qSpaceEquiv Q`. -/
private lemma mem_subAb_iff_xyz (E : Finset (Fin 21)) (Q : QSpace) :
    Q ∈ subAb E ↔ Q ∈ subAq ∧ ∀ e ∈ E, (qSpaceEquiv Q).1.1 e e = 0 := by
  constructor
  · rintro ⟨hAq, hpin⟩
    refine ⟨hAq, fun e he => ?_⟩
    change Q.1 (orbPair e false) (orbPair e false) + Q.1 (orbPair e false) (orbPair e true) +
      Q.1 (orbPair e true) (orbPair e false) + Q.1 (orbPair e true) (orbPair e true) = 0
    rw [Q.2.2, Q.2.2, Q.2.1 (orbPair e true) (orbPair e false), hpin e he]; ring
  · rintro ⟨hAq, hdiag⟩
    refine ⟨hAq, fun e he => ?_⟩
    have hd := hdiag e he
    change Q.1 (orbPair e false) (orbPair e false) + Q.1 (orbPair e false) (orbPair e true) +
      Q.1 (orbPair e true) (orbPair e false) + Q.1 (orbPair e true) (orbPair e true) = 0 at hd
    rw [Q.2.2, Q.2.2, Q.2.1 (orbPair e true) (orbPair e false)] at hd
    linarith

private lemma pair_sum_iff_xy (Q : QSpace) (e e' : Fin 21) :
    (Q.1 (orbPair e false) (orbPair e' false) + Q.1 (orbPair e true) (orbPair e' false) = 0 ∧
     Q.1 (orbPair e false) (orbPair e' true) + Q.1 (orbPair e true) (orbPair e' true) = 0) ↔
    ((qSpaceEquiv Q).1.1 e e' = 0 ∧ (qSpaceEquiv Q).2.1.1 e' e = 0) := by
  change _ ↔
    (Q.1 (orbPair e false) (orbPair e' false) + Q.1 (orbPair e false) (orbPair e' true) +
      Q.1 (orbPair e true) (orbPair e' false) + Q.1 (orbPair e true) (orbPair e' true) = 0 ∧
     (Q.1 (orbPair e' false) (orbPair e false) + Q.1 (orbPair e' false) (orbPair e true)) -
      (Q.1 (orbPair e' true) (orbPair e false) + Q.1 (orbPair e' true) (orbPair e true)) = 0)
  rw [Q.2.1 (orbPair e' false) (orbPair e false), Q.2.1 (orbPair e' false) (orbPair e true),
    Q.2.1 (orbPair e' true) (orbPair e false), Q.2.1 (orbPair e' true) (orbPair e true)]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma mem_subF1_iff_xyz (E : Finset (Fin 21)) (Q : QSpace) :
    Q ∈ subF1 E ↔ ∀ e ∈ E, ∀ e' : Fin 21, e' ∉ E → edgeDisj e e' = true →
      (qSpaceEquiv Q).1.1 e e' = 0 ∧ (qSpaceEquiv Q).2.1.1 e' e = 0 := by
  constructor
  · intro hF1 e he e' he' hd
    have hnot : ∀ s : Bool, orbPair e' s ∉ forestOrbs E := fun s h =>
      he' (by simpa [forestOrbs, orbEdge_orbPair] using h)
    exact (pair_sum_iff_xy Q e e').mp
      ⟨hF1 e he (orbPair e' false) (hnot false) (by rwa [orbEdge_orbPair]),
       hF1 e he (orbPair e' true) (hnot true) (by rwa [orbEdge_orbPair])⟩
  · intro hXY e he w hw hd
    have he' : orbEdge w ∉ E := fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hpair := (pair_sum_iff_xy Q e (orbEdge w)).mpr (hXY e he (orbEdge w) he' hd)
    have hw_eq : w = orbPair (orbEdge w) (orbSideBool w) := (orbPair_orbEdge_orbSideBool w).symm
    rw [hw_eq]
    cases orbSideBool w
    · exact hpair.1
    · exact hpair.2

private lemma mem_subZ0_iff_xyz (E : Finset (Fin 21)) (Q : QSpace) :
    Q ∈ subZ0 E ↔ ∀ e ∈ E, ∀ e' : Fin 21, e' ∉ E → edgeDisj e e' = false →
      (qSpaceEquiv Q).1.1 e e' = 0 ∧ (qSpaceEquiv Q).2.1.1 e' e = 0 := by
  constructor
  · intro hZ0 e he e' he' hd
    have hnot : ∀ s : Bool, orbPair e' s ∉ forestOrbs E := fun s h =>
      he' (by simpa [forestOrbs, orbEdge_orbPair] using h)
    exact (pair_sum_iff_xy Q e e').mp
      ⟨hZ0 e he (orbPair e' false) (hnot false) (by rwa [orbEdge_orbPair]),
       hZ0 e he (orbPair e' true) (hnot true) (by rwa [orbEdge_orbPair])⟩
  · intro hXY e he w hw hd
    have he' : orbEdge w ∉ E := fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hpair := (pair_sum_iff_xy Q e (orbEdge w)).mpr (hXY e he (orbEdge w) he' hd)
    have hw_eq : w = orbPair (orbEdge w) (orbSideBool w) := (orbPair_orbEdge_orbSideBool w).symm
    rw [hw_eq]
    cases orbSideBool w
    · exact hpair.1
    · exact hpair.2

private lemma mem_subF2_iff_xyz (E : Finset (Fin 21)) {Q : QSpace} (hAq : Q ∈ subAq) :
    Q ∈ subF2 E ↔ ∀ a : Fin 7, 1 ≤ edgeDeg E a → ∀ e' : Fin 21, e' ∉ E → edgeTouch a e' = false →
      (∑ e ∈ E.filter (fun e => edgeTouch a e = true), (qSpaceEquiv Q).1.1 e e') = 0 ∧
      (∑ e ∈ E.filter (fun e => edgeTouch a e = true), (qSpaceEquiv Q).2.1.1 e' e) = 0 := by
  rw [mem_subF2_iff_of_mem_subAq hAq]
  have hsum_xy : ∀ (a : Fin 7) (e' : Fin 21),
      ((∑ e ∈ E.filter (fun e => edgeTouch a e = true),
          (Q.1 (orbPair e false) (orbPair e' false) + Q.1 (orbPair e true) (orbPair e' false))) = 0 ∧
       (∑ e ∈ E.filter (fun e => edgeTouch a e = true),
          (Q.1 (orbPair e false) (orbPair e' true) + Q.1 (orbPair e true) (orbPair e' true))) = 0) ↔
      ((∑ e ∈ E.filter (fun e => edgeTouch a e = true), (qSpaceEquiv Q).1.1 e e') = 0 ∧
       (∑ e ∈ E.filter (fun e => edgeTouch a e = true), (qSpaceEquiv Q).2.1.1 e' e) = 0) := by
    intro a e'
    set S := E.filter fun e => edgeTouch a e = true
    have hX_eq : (∑ e ∈ S, (qSpaceEquiv Q).1.1 e e') =
        (∑ e ∈ S, (Q.1 (orbPair e false) (orbPair e' false) + Q.1 (orbPair e true) (orbPair e' false))) +
        (∑ e ∈ S, (Q.1 (orbPair e false) (orbPair e' true) + Q.1 (orbPair e true) (orbPair e' true))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by rw [qSpaceEquiv_X]; ring
    have hY_eq : (∑ e ∈ S, (qSpaceEquiv Q).2.1.1 e' e) =
        (∑ e ∈ S, (Q.1 (orbPair e false) (orbPair e' false) + Q.1 (orbPair e true) (orbPair e' false))) -
        (∑ e ∈ S, (Q.1 (orbPair e false) (orbPair e' true) + Q.1 (orbPair e true) (orbPair e' true))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => by
        rw [qSpaceEquiv_Y, Q.2.1 (orbPair e' false) (orbPair e false),
          Q.2.1 (orbPair e' false) (orbPair e true),
          Q.2.1 (orbPair e' true) (orbPair e false), Q.2.1 (orbPair e' true) (orbPair e true)]
    rw [hX_eq, hY_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  constructor
  · intro hF2 a ha e' he' hte'
    have hnot : ∀ s : Bool, orbPair e' s ∉ forestOrbs E := fun s h =>
      he' (by simpa [forestOrbs, orbEdge_orbPair] using h)
    exact (hsum_xy a e').mp
      ⟨hF2 a ha (orbPair e' false) (hnot false) (by rwa [orbitTouch_orbPair]),
       hF2 a ha (orbPair e' true) (hnot true) (by rwa [orbitTouch_orbPair])⟩
  · intro hXY a ha v hv htv
    have he' : orbEdge v ∉ E := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hte' : edgeTouch a (orbEdge v) = false := by rwa [← orbitTouch_eq_edgeTouch]
    have hp := (hsum_xy a (orbEdge v)).mpr (hXY a ha (orbEdge v) he' hte')
    have hv_eq : v = orbPair (orbEdge v) (orbSideBool v) := (orbPair_orbEdge_orbSideBool v).symm
    rw [hv_eq]
    cases orbSideBool v
    · exact hp.1
    · exact hp.2

/-- Complement degree identity `edgeDeg Eᶜ a = 6 - edgeDeg E a`. -/
private lemma edgeDeg_compl (E : Finset (Fin 21)) (a : Fin 7) :
    edgeDeg Eᶜ a + edgeDeg E a = 6 := by
  have htot : edgeDeg Finset.univ a = 6 := by revert a; decide
  rw [← htot]
  dsimp only [edgeDeg]
  have hdisj : Disjoint (Eᶜ.filter fun e => edgeTouch a e = true)
      (E.filter fun e => edgeTouch a e = true) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) disjoint_compl_left
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, Finset.union_comm,
    Finset.union_compl]

/-- **Block-1 (`Sym`) Zero-Gap Lemma (`B1_gap = 0`):**
In ANY `K₃/P₄`-free forest `E`, if `X ∈ symSub (ker incB)` satisfies `F1` and `F2` (and `X e e = 0`
for `e ∈ E`), then `X e e' = 0` for ALL `e ∈ E, e' ∉ E` (via the `-t = +t ⇒ t = 0` symmetry
argument on every cherry), and hence `X ∈ symSub (ker incB ⊓ suppSub Eᶜ)`. -/
private lemma block1_f1f2_implies_supp_compl {E : Finset (Fin 21)} (hF : IsK3P4FreeForest E)
    {X : symSub (LinearMap.ker incB)}
    (hF1 : ∀ e ∈ E, ∀ e' : Fin 21, e' ∉ E → edgeDisj e e' = true → X.1 e e' = 0)
    (hF2 : ∀ a : Fin 7, 1 ≤ edgeDeg E a → ∀ e' : Fin 21, e' ∉ E → edgeTouch a e' = false →
      ∑ e ∈ E.filter (fun e => edgeTouch a e = true), X.1 e e' = 0) :
    (∀ e ∈ E, ∀ e' : Fin 21, e' ∉ E → X.1 e e' = 0) ∧
    (∀ e₂ : Fin 21, (fun e₁ => X.1 e₁ e₂) ∈ LinearMap.ker incB ⊓ suppSub Eᶜ) := by
  -- Step 1: Show `X.1 e e' = 0` for every `e ∈ E` and `e' ∉ E`
  have hcross : ∀ e ∈ E, ∀ e' : Fin 21, e' ∉ E → X.1 e e' = 0 := by
    intro e he e' he'
    cases hd : edgeDisj e e'
    · -- `e` and `e'` share a vertex `x` (and since `e ≠ e'`, their other endpoints `a, y` differ)
      have hne_ee' : e ≠ e' := fun h => he' (h ▸ he)
      have hex_shared : ∃ x : Fin 7, edgeTouch x e = true ∧ edgeTouch x e' = true := by
        by_contra hnone
        push Not at hnone
        have hI : edgeTouch (edgeI e) e' = false :=
          Bool.eq_false_iff.mpr fun ht => hnone (edgeI e) ((edgeTouch_iff _ _).mpr (Or.inl rfl)) ht
        have hJ : edgeTouch (edgeJ e) e' = false :=
          Bool.eq_false_iff.mpr fun ht => hnone (edgeJ e) ((edgeTouch_iff _ _).mpr (Or.inr rfl)) ht
        have : edgeDisj e e' = true := (edgeDisj_iff e e').mpr ⟨hI, hJ⟩
        rw [hd] at this; simp at this
      obtain ⟨x, hxe, hxe'⟩ := hex_shared
      obtain ⟨hax, hta_e, he_eq⟩ := edgeTouch_other hxe
      obtain ⟨hyx, hty_e', he'_eq⟩ := edgeTouch_other hxe'
      set a := edgeOther e x
      set y := edgeOther e' x
      have hay : a ≠ y := by
        intro h; apply hne_ee'
        rw [he_eq, he'_eq, h]
      have ha_not_e' : edgeTouch a e' = false := by
        refine Bool.eq_false_iff.mpr fun ht => ?_
        rcases (edgeTouch_eq_iff_mem hyx.symm hxe' hty_e' a).mp ht with h | h
        · exact hax h
        · exact hay h
      have hda_pos : 1 ≤ edgeDeg E a :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hta_e⟩⟩
      have hF2a := hF2 a hda_pos e' he' ha_not_e'
      -- Every `f ∈ E` touching `a` other than `e` and `edgeOfPair a y` is disjoint from `e'`
      have hother_disj : ∀ f ∈ E.filter (fun f => edgeTouch a f = true),
          f ≠ e → f ≠ edgeOfPair a y → X.1 f e' = 0 := by
        intro f hf hfe hfay
        obtain ⟨hfE, hfa⟩ := Finset.mem_filter.mp hf
        obtain ⟨hza, htz_f, hf_eq⟩ := edgeTouch_other hfa
        set z := edgeOther f a
        have hzx : z ≠ x := fun h => hfe (by rw [hf_eq, he_eq, h, edgeOfPair_symm])
        have hzy : z ≠ y := fun h => hfay (by rw [hf_eq, h])
        have hdisj_fe' : edgeDisj f e' = true := by
          rw [edgeDisj_symm, edgeDisj_iff]
          have hnot : ∀ w : Fin 7, w = x ∨ w = y → edgeTouch w f = false := fun w hw =>
            Bool.eq_false_iff.mpr fun ht => by
              rcases (edgeTouch_eq_iff_mem hza.symm hfa htz_f w).mp ht with rfl | rfl
              · rcases hw with h | h; exact hax h; exact hay h
              · rcases hw with h | h; exact hzx h; exact hzy h
          have hI' := (edgeTouch_eq_iff_mem hyx.symm hxe' hty_e' (edgeI e')).mp
            ((edgeTouch_iff _ _).mpr (Or.inl rfl))
          have hJ' := (edgeTouch_eq_iff_mem hyx.symm hxe' hty_e' (edgeJ e')).mp
            ((edgeTouch_iff _ _).mpr (Or.inr rfl))
          exact ⟨hnot _ hI', hnot _ hJ'⟩
        exact hF1 f hfE e' he' hdisj_fe'
      by_cases hayE : edgeOfPair a y ∈ E
      · -- Cherry case: `f₁ = e = edgeOfPair a x`, `f₂ = edgeOfPair a y`
        set f₂ := edgeOfPair a y
        have hfe_mem : e ∈ E.filter (fun f => edgeTouch a f = true) :=
          Finset.mem_filter.mpr ⟨he, hta_e⟩
        have hf2_mem : f₂ ∈ E.filter (fun f => edgeTouch a f = true) :=
          Finset.mem_filter.mpr ⟨hayE, (edgeTouch_edgeOfPair hay).1⟩
        have hne_ef2 : e ≠ f₂ := by
          intro h
          have hty : edgeTouch y f₂ = true := (edgeTouch_edgeOfPair hay).2
          rw [← h] at hty
          rcases (edgeTouch_eq_iff_mem hax.symm hxe hta_e y).mp hty with h1 | h1
          · exact hyx h1
          · exact hay h1.symm
        -- `F2(a, e')` reduces to `X.1 e e' + X.1 f₂ e' = 0`
        have hsum_cherry : X.1 e e' + X.1 f₂ e' = 0 := by
          rw [← hF2a]
          have hsub : ({e, f₂} : Finset (Fin 21)) ⊆ E.filter (fun f => edgeTouch a f = true) := by
            intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl <;> assumption
          rw [← Finset.sum_subset hsub (fun f hf hnot => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact hother_disj f hf hnot.1 hnot.2), Finset.sum_pair hne_ef2]
        -- Star-forest structure gives `deg_E x = deg_E y = 1`
        have hstr := cherry_star_structure hF hyx.symm hax hay
          (by rwa [edgeOfPair_symm, ← he_eq]) hayE
        -- `(incB (X · e)) y = 0` collapses to `X.1 f₂ e + X.1 e' e = 0`
        have hinc_y : X.1 f₂ e + X.1 e' e = 0 := by
          have h0 : (incB (fun u => X.1 u e)) y = 0 := congrArg (fun g => g y) (X.2.2 e)
          change (∑ u : Fin 21, if edgeTouch y u then X.1 u e else 0) = 0 at h0
          rw [← h0]
          have hne_f2e' : f₂ ≠ e' := fun h => he' (h ▸ hayE)
          have hsub : ({f₂, e'} : Finset (Fin 21)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub (fun u _ hnot => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            by_cases htyu : edgeTouch y u = true
            · simp only [htyu, ↓reduceIte]
              by_cases huE : u ∈ E
              · exact (hnot.1 (hstr.2.2.2.2.2.1 u huE htyu)).elim
              · obtain ⟨hwy, htw_u, hu_eq⟩ := edgeTouch_other htyu
                set w := edgeOther u y
                have hwx : w ≠ x := fun h => hnot.2 (by rw [hu_eq, he'_eq, h, edgeOfPair_symm])
                have hwa : w ≠ a := fun h => hnot.1 (by rw [hu_eq, h, edgeOfPair_symm])
                have hdisj_eu : edgeDisj e u = true := by
                  rw [edgeDisj_iff]
                  have hnot_e : ∀ z : Fin 7, z = a ∨ z = x → edgeTouch z u = false := fun z hz =>
                    Bool.eq_false_iff.mpr fun ht => by
                      rcases (edgeTouch_eq_iff_mem hwy.symm htyu htw_u z).mp ht with rfl | rfl
                      · rcases hz with h | h; exact hay h.symm; exact hyx h
                      · rcases hz with h | h; exact hwa h; exact hwx h
                  have hIe := (edgeTouch_eq_iff_mem hax.symm hxe hta_e (edgeI e)).mp
                    ((edgeTouch_iff _ _).mpr (Or.inl rfl))
                  have hJe := (edgeTouch_eq_iff_mem hax.symm hxe hta_e (edgeJ e)).mp
                    ((edgeTouch_iff _ _).mpr (Or.inr rfl))
                  exact ⟨hnot_e _ (Or.symm hIe), hnot_e _ (Or.symm hJe)⟩
                rw [X.2.1 u e]
                exact hF1 e he u huE hdisj_eu
            · simp [htyu])]
          rw [Finset.sum_pair hne_f2e']
          simp [f₂, (edgeTouch_edgeOfPair hay).2, hty_e']
        -- Symmetrically, `(incB (X · f₂)) x = 0` collapses to `X.1 e f₂ + X.1 e' f₂ = 0`
        have hinc_x : X.1 e f₂ + X.1 e' f₂ = 0 := by
          have h0 : (incB (fun u => X.1 u f₂)) x = 0 := congrArg (fun g => g x) (X.2.2 f₂)
          change (∑ u : Fin 21, if edgeTouch x u then X.1 u f₂ else 0) = 0 at h0
          rw [← h0]
          have hsub : ({e, e'} : Finset (Fin 21)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub (fun u _ hnot => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            by_cases htxu : edgeTouch x u = true
            · simp only [htxu, ↓reduceIte]
              by_cases huE : u ∈ E
              · have hu_eq := hstr.2.2.2.2.1 u huE htxu
                rw [edgeOfPair_symm, ← he_eq] at hu_eq
                exact (hnot.1 hu_eq).elim
              · obtain ⟨hwx, htw_u, hu_eq⟩ := edgeTouch_other htxu
                set w := edgeOther u x
                have hwy : w ≠ y := fun h => hnot.2 (by rw [hu_eq, he'_eq, h])
                have hwa : w ≠ a := fun h => hnot.1 (by rw [hu_eq, he_eq, h])
                have hdisj_f2u : edgeDisj f₂ u = true := by
                  rw [edgeDisj_iff]
                  have hnot_f2 : ∀ z : Fin 7, z = a ∨ z = y → edgeTouch z u = false := fun z hz =>
                    Bool.eq_false_iff.mpr fun ht => by
                      rcases (edgeTouch_eq_iff_mem hwx.symm htxu htw_u z).mp ht with rfl | rfl
                      · rcases hz with h | h; exact hax h.symm; exact hyx.symm h
                      · rcases hz with h | h; exact hwa h; exact hwy h
                  have hIf2 := (edgeTouch_eq_iff_mem hay (edgeTouch_edgeOfPair hay).1
                    (edgeTouch_edgeOfPair hay).2 (edgeI f₂)).mp
                    ((edgeTouch_iff _ _).mpr (Or.inl rfl))
                  have hJf2 := (edgeTouch_eq_iff_mem hay (edgeTouch_edgeOfPair hay).1
                    (edgeTouch_edgeOfPair hay).2 (edgeJ f₂)).mp
                    ((edgeTouch_iff _ _).mpr (Or.inr rfl))
                  exact ⟨hnot_f2 _ hIf2, hnot_f2 _ hJf2⟩
                rw [X.2.1 u f₂]
                exact hF1 f₂ hayE u huE hdisj_f2u
            · simp [htxu])]
          rw [Finset.sum_pair hne_ee']
          simp [hxe, hxe']
        -- `-t = +t ⇒ t = 0` via symmetry of `X`!
        have hsym1 : X.1 f₂ e = X.1 e f₂ := X.2.1 f₂ e
        have hsym2 : X.1 e' e = X.1 e e' := X.2.1 e' e
        have hsym3 : X.1 e' f₂ = X.1 f₂ e' := X.2.1 e' f₂
        linarith
      · -- Non-cherry case: `F2(a, e')` collapses directly to `X.1 e e' = 0`
        have hfe_mem : e ∈ E.filter (fun f => edgeTouch a f = true) :=
          Finset.mem_filter.mpr ⟨he, hta_e⟩
        rw [← Finset.add_sum_erase _ _ hfe_mem] at hF2a
        have her : ∑ f ∈ (E.filter fun f => edgeTouch a f = true).erase e, X.1 f e' = 0 :=
          Finset.sum_eq_zero fun f hf => by
            obtain ⟨hfe, hfin⟩ := Finset.mem_erase.mp hf
            have hfay : f ≠ edgeOfPair a y := fun h => hayE (h ▸ (Finset.mem_filter.mp hfin).1)
            exact hother_disj f hfin hfe hfay
        linarith
    · exact hF1 e he e' he' hd
  -- Step 2: `X` is block-diagonal, and `incB` is injective on `suppSub E` (star forest!)
  have hcol_E_zero : ∀ e₂ ∈ E, ∀ e₁ : Fin 21, X.1 e₁ e₂ = 0 := by
    intro e₂ he₂ e₁
    by_cases he1E : e₁ ∈ E
    · -- Pick a degree-`1` endpoint `u` of `e₁` in `E`
      have hdeg_e1 := hF e₁ he1E
      have hzero_of_deg1 : ∀ u : Fin 7, edgeTouch u e₁ = true → edgeDeg E u = 1 → X.1 e₁ e₂ = 0 := by
        intro u htu hdu
        have h0 : (incB (fun v => X.1 v e₂)) u = 0 := congrArg (fun g => g u) (X.2.2 e₂)
        change (∑ v : Fin 21, if edgeTouch u v then X.1 v e₂ else 0) = 0 at h0
        have he1_only : ∀ v : Fin 21, v ≠ e₁ → (if edgeTouch u v then X.1 v e₂ else 0) = 0 := by
          intro v hve1
          by_cases htv : edgeTouch u v = true
          · simp only [htv, ↓reduceIte]
            by_cases hvE : v ∈ E
            · have hv_in : v ∈ E.filter (fun w => edgeTouch u w = true) :=
                Finset.mem_filter.mpr ⟨hvE, htv⟩
              have he1_in : e₁ ∈ E.filter (fun w => edgeTouch u w = true) :=
                Finset.mem_filter.mpr ⟨he1E, htu⟩
              have hle1 : (E.filter fun w => edgeTouch u w = true).card ≤ 1 := by
                dsimp only [edgeDeg] at hdu; omega
              exact (hve1 (Finset.card_le_one.mp hle1 v hv_in e₁ he1_in)).elim
            · rw [X.2.1 v e₂]
              exact hcross e₂ he₂ v hvE
          · simp [htv]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₁)] at h0
        have her : ∑ v ∈ Finset.univ.erase e₁, (if edgeTouch u v then X.1 v e₂ else 0) = 0 :=
          Finset.sum_eq_zero fun v hv => he1_only v (Finset.mem_erase.mp hv).1
        simp only [htu, ↓reduceIte, her, add_zero] at h0
        exact h0
      rcases hdeg_e1 with hI | hJ
      · exact hzero_of_deg1 (edgeI e₁) ((edgeTouch_iff _ _).mpr (Or.inl rfl)) hI
      · exact hzero_of_deg1 (edgeJ e₁) ((edgeTouch_iff _ _).mpr (Or.inr rfl)) hJ
    · rw [X.2.1 e₁ e₂]; exact hcross e₂ he₂ e₁ he1E
  refine ⟨hcross, fun e₂ => ⟨X.2.2 e₂, fun e₁ he1 => ?_⟩⟩
  have he1E : e₁ ∈ E := by simpa using he1
  dsimp only
  rw [X.2.1 e₁ e₂]
  exact hcol_E_zero e₁ he1E e₂

/-- **Master Conceptual Wave-30 Star-Forest Pure-`ℚ` Rank Law & Exact `Z0` Gap:**
For **ANY** `K₃/P₄`-free forest `E : Finset (Fin 21)` on `Fin 7` with `E.card ≤ 5` and
`∀ a : Fin 7, edgeDeg E a ≤ 4` (covering `empty`, all `9` nonempty Wave-30 forests, and `K_{1,4}`):
1. **`sysRank (subAb E) = 273 + E.card`**;
2. **`subAll E = subF1Z0 E`** (`F2` is algebraically redundant with `Ab + F1 + Z0`);
3. **`sysRank (subAll E) - sysRank (subAb E) = 3 * E.card * (23 - E.card) / 2`**;
4. **`sysRank (subAll E) - sysRank (subF1F2 E) = ∑ a : Fin 7, (edgeDeg E a).choose 2`**. -/
theorem p2_star_forest_rank_law {E : Finset (Fin 21)}
    (hF : IsK3P4FreeForest E) (hcard : E.card ≤ 5) (hdeg : ∀ a : Fin 7, edgeDeg E a ≤ 4) :
    sysRank (subAb E) = 273 + E.card ∧
    subAll E = subF1Z0 E ∧
    sysRank (subAll E) - sysRank (subAb E) = 3 * E.card * (23 - E.card) / 2 ∧
    sysRank (subAll E) - sysRank (subF1F2 E) = ∑ a : Fin 7, (edgeDeg E a).choose 2 := by
  have hQ861 : Module.finrank ℚ QSpace = 861 := p2_qspace_base_rank_273.1
  -- Surjectivity of `incB` on `Eᶜ` and on `(Eᶜ).erase e'` for every `e' ∉ E`
  have hEc_card : Eᶜ.card = 21 - E.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hEc_surj_dim : Function.Surjective (incB.comp (suppSub Eᶜ).subtype) ∧
      Module.finrank ℚ (LinearMap.ker incB ⊓ suppSub Eᶜ : Submodule ℚ (Fin 21 → ℚ)) =
        14 - E.card := by
    have h15 : 15 ≤ Eᶜ.card := by omega
    have hmin : ∀ a : Fin 7, 1 ≤ edgeDeg Eᶜ a := fun a => by
      have := edgeDeg_compl E a; have := hdeg a; omega
    have h := incB_surjective_on_supp h15 hmin
    rw [hEc_card] at h
    exact ⟨h.1, by omega⟩
  have hEc_er_surj_dim : ∀ e' : Fin 21, e' ∉ E →
      Function.Surjective (incB.comp (suppSub (Eᶜ.erase e')).subtype) ∧
      Module.finrank ℚ (LinearMap.ker incB ⊓ suppSub (Eᶜ.erase e') : Submodule ℚ (Fin 21 → ℚ)) =
        13 - E.card := by
    intro e' he'
    have he'_mem : e' ∈ Eᶜ := Finset.mem_compl.mpr he'
    have hce : (Eᶜ.erase e').card = 20 - E.card := by
      rw [Finset.card_erase_of_mem he'_mem, hEc_card]; omega
    have h15 : 15 ≤ (Eᶜ.erase e').card := by omega
    have hmin : ∀ a : Fin 7, 1 ≤ edgeDeg (Eᶜ.erase e') a := by
      intro a
      have hde := edgeDeg_compl E a
      have hda := hdeg a
      have hge : edgeDeg Eᶜ a ≤ edgeDeg (Eᶜ.erase e') a + 1 := by
        dsimp only [edgeDeg]
        have hsub : (Eᶜ.filter fun f => edgeTouch a f = true) ⊆
            insert e' ((Eᶜ.erase e').filter fun f => edgeTouch a f = true) := by
          intro f hf
          obtain ⟨hfEc, hfa⟩ := Finset.mem_filter.mp hf
          by_cases hfe : f = e'
          · exact Finset.mem_insert.mpr (Or.inl hfe)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hfe, hfEc⟩, hfa⟩))
        calc _ ≤ (insert e' ((Eᶜ.erase e').filter fun f => edgeTouch a f = true)).card :=
              Finset.card_le_card hsub
          _ ≤ ((Eᶜ.erase e').filter fun f => edgeTouch a f = true).card + 1 :=
              Finset.card_insert_le _ _
      omega
    have h := incB_surjective_on_supp h15 hmin
    rw [hce] at h
    exact ⟨h.1, by omega⟩
  have hY_full_dim : ∀ e' : Fin 21,
      Module.finrank ℚ
        (LinearMap.ker incB ⊓ suppSub (Finset.univ.erase e') : Submodule ℚ (Fin 21 → ℚ)) = 13 := by
    intro e'
    have hcard' : 15 ≤ (Finset.univ.erase e' : Finset (Fin 21)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; norm_num
    have hmin' : ∀ i : Fin 7, 1 ≤ edgeDeg (Finset.univ.erase e') i := by revert e'; decide
    have h := (incB_surjective_on_supp hcard' hmin').2
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at h
    exact h
  -- ===== Part 1: `finrank ℚ (subAb E) = 588 - E.card` =====
  let diagE : symSub (LinearMap.ker incB) →ₗ[ℚ] (E → ℚ) :=
    { toFun := fun X e => X.1 e.1 e.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdiagE_surj : Function.Surjective diagE := by
    have hsingle : ∀ e₀ : E, Pi.single e₀ (1 : ℚ) ∈ LinearMap.range diagE := by
      intro ⟨e₀, he₀⟩
      obtain ⟨w, hw⟩ := hEc_surj_dim.1 (-incB (Pi.single (M := fun _ : Fin 21 => ℚ) e₀ (1 : ℚ)))
      let v : Fin 21 → ℚ := Pi.single (M := fun _ : Fin 21 => ℚ) e₀ (1 : ℚ) + w.1
      have hv_ker : v ∈ LinearMap.ker incB := by
        change incB (Pi.single (M := fun _ : Fin 21 => ℚ) e₀ (1 : ℚ) + w.1) = 0
        rw [map_add]
        have hw' : incB w.1 = -incB (Pi.single (M := fun _ : Fin 21 => ℚ) e₀ (1 : ℚ)) := hw
        rw [hw', add_neg_cancel]
      let X : symSub (LinearMap.ker incB) :=
        ⟨fun i j => v i * v j,
         ⟨fun i j => mul_comm _ _, fun j => by
            have hcol : (fun i => v i * v j) = v j • v := by
              funext i; simp [Pi.smul_apply, smul_eq_mul, mul_comm]
            rw [hcol]; exact (LinearMap.ker incB).smul_mem _ hv_ker⟩⟩
      refine ⟨X, ?_⟩
      funext ⟨e, he⟩
      have hw0 : w.1 e = 0 := w.2 e (by simp [he])
      change (Pi.single (M := fun _ : Fin 21 => ℚ) e₀ (1 : ℚ) e + w.1 e) *
          (Pi.single (M := fun _ : Fin 21 => ℚ) e₀ (1 : ℚ) e + w.1 e) =
        Pi.single (M := fun _ : E => ℚ) ⟨e₀, he₀⟩ (1 : ℚ) ⟨e, he⟩
      rw [hw0, add_zero]
      by_cases h : e = e₀
      · subst h; simp
      · have hne : (⟨e, he⟩ : E) ≠ ⟨e₀, he₀⟩ := fun h' => h (congrArg Subtype.val h')
        simp [h, hne]
    intro y
    have hy : y = ∑ e₀ : E, y e₀ • Pi.single (M := fun _ : E => ℚ) e₀ (1 : ℚ) := by
      funext e; simp [Finset.sum_apply, Pi.single_apply]
    rw [hy]
    exact (LinearMap.range diagE).sum_mem fun e₀ _ =>
      (LinearMap.range diagE).smul_mem (y e₀) (hsingle e₀)
  have hker_diagE_dim : Module.finrank ℚ (LinearMap.ker diagE) = 105 - E.card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker diagE
    rw [LinearMap.range_eq_top.mpr hdiagE_surj, finrank_top, Module.finrank_pi, Fintype.card_coe,
      finrank_symSub, finrank_ker_incB] at hrn
    omega
  let symAb : Submodule ℚ (Fin 21 → Fin 21 → ℚ) :=
    { carrier := {X | X ∈ symSub (LinearMap.ker incB) ∧ ∀ e ∈ E, X e e = 0}
      add_mem' := fun {a b} ha hb =>
        ⟨(symSub (LinearMap.ker incB)).add_mem ha.1 hb.1,
         fun e he => by simp [ha.2 e he, hb.2 e he]⟩
      zero_mem' := ⟨(symSub (LinearMap.ker incB)).zero_mem, fun _ _ => rfl⟩
      smul_mem' := fun c {a} ha =>
        ⟨(symSub (LinearMap.ker incB)).smul_mem c ha.1,
         fun e he => by simp [ha.2 e he]⟩ }
  have hsymAb_dim : Module.finrank ℚ symAb = 105 - E.card := by
    let eKer : symAb ≃ₗ[ℚ] LinearMap.ker diagE :=
      { toFun := fun X => ⟨⟨X.1, X.2.1⟩, by funext ⟨e, he⟩; exact X.2.2 e he⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun X => ⟨X.1.1, ⟨X.1.2, fun e he => congrArg (fun f => f ⟨e, he⟩) X.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [eKer.finrank_eq, hker_diagE_dim]
  let eAb : subAb E ≃ₗ[ℚ]
      symAb ×
      (∀ e' : Fin 21, (LinearMap.ker incB ⊓ suppSub (Finset.univ.erase e') : Submodule ℚ (Fin 21 → ℚ))) ×
      Sym0_21 :=
    { toFun := fun Q =>
        (⟨(qSpaceEquiv Q.1).1.1,
          ⟨⟨(qSpaceEquiv Q.1).1.2.1, ((mem_subAq_iff_xyz Q.1).mp Q.2.1).1⟩,
           fun e he => ((mem_subAb_iff_xyz E Q.1).mp Q.2).2 e he⟩⟩,
         fun e' => ⟨fun e => (qSpaceEquiv Q.1).2.1.1 e' e,
           ⟨((mem_subAq_iff_xyz Q.1).mp Q.2.1).2 e', fun e he => by
              have heq : e = e' := by simpa [Finset.mem_erase] using he
              rw [heq]; exact (qSpaceEquiv Q.1).2.1.2 e'⟩⟩,
         (qSpaceEquiv Q.1).2.2)
      map_add' := fun Q₁ Q₂ => by
        have h := map_add qSpaceEquiv Q₁.1 Q₂.1
        apply Prod.ext
        · apply Subtype.ext; exact congrArg (fun p => p.1.1) h
        · apply Prod.ext
          · funext e'; apply Subtype.ext; funext e; exact congrArg (fun p => p.2.1.1 e' e) h
          · exact congrArg (fun p => p.2.2) h
      map_smul' := fun c Q => by
        have h := map_smul qSpaceEquiv c Q.1
        apply Prod.ext
        · apply Subtype.ext; exact congrArg (fun p => p.1.1) h
        · apply Prod.ext
          · funext e'; apply Subtype.ext; funext e; exact congrArg (fun p => p.2.1.1 e' e) h
          · exact congrArg (fun p => p.2.2) h
      invFun := fun P =>
        let raw : Sym21 × Hollow21 × Sym0_21 :=
          (⟨P.1.1, ⟨P.1.2.1.1, fun _ => trivial⟩⟩,
           ⟨fun e' e => (P.2.1 e').1 e, fun e' => (P.2.1 e').2.2 e' (Finset.notMem_erase _ _)⟩,
           P.2.2)
        ⟨qSpaceEquiv.symm raw, (mem_subAb_iff_xyz E _).mpr ⟨(mem_subAq_iff_xyz _).mpr (by
          rw [qSpaceEquiv.apply_symm_apply]
          exact ⟨P.1.2.1.2, fun e' => (P.2.1 e').2.1⟩), fun e he => by
            rw [qSpaceEquiv.apply_symm_apply]
            exact P.1.2.2 e he⟩⟩
      left_inv := fun Q => by apply Subtype.ext; exact qSpaceEquiv.symm_apply_apply Q.1
      right_inv := fun P => by
        rcases P with ⟨X, Y, Z⟩
        apply Prod.ext
        · apply Subtype.ext
          change (qSpaceEquiv (qSpaceEquiv.symm _)).1.1 = X.1
          rw [qSpaceEquiv.apply_symm_apply]
        · apply Prod.ext
          · funext e'; apply Subtype.ext; funext e
            change (qSpaceEquiv (qSpaceEquiv.symm _)).2.1.1 e' e = (Y e').1 e
            rw [qSpaceEquiv.apply_symm_apply]
          · change (qSpaceEquiv (qSpaceEquiv.symm _)).2.2 = Z
            rw [qSpaceEquiv.apply_symm_apply] }
  have hAb_dim : Module.finrank ℚ (subAb E) = 588 - E.card := by
    rw [eAb.finrank_eq, Module.finrank_prod, Module.finrank_prod, hsymAb_dim,
      Module.finrank_pi_fintype, finrank_sym0_21]
    simp_rw [hY_full_dim]
    have hsum21 : ∑ _e' : Fin 21, (13 : ℕ) = 273 := by decide
    rw [hsum21]; omega
  have hAb_rank : sysRank (subAb E) = 273 + E.card := by
    have hq := Submodule.finrank_quotient_add_finrank (subAb E)
    rw [hQ861, hAb_dim] at hq
    set rAb := Module.finrank ℚ (QSpace ⧸ subAb E)
    change rAb = 273 + E.card; omega
  -- ===== Part 2: `finrank ℚ (subAll E)` =====
  let YAll : Fin 21 → Submodule ℚ (Fin 21 → ℚ) := fun e' =>
    { carrier := {y | y ∈ LinearMap.ker incB ∧ y e' = 0 ∧ (e' ∉ E → ∀ f ∈ E, y f = 0)}
      add_mem' := fun {u v} hu hv =>
        ⟨(LinearMap.ker incB).add_mem hu.1 hv.1, by simp [hu.2.1, hv.2.1],
         fun he' f hf => by simp [hu.2.2 he' f hf, hv.2.2 he' f hf]⟩
      zero_mem' := ⟨(LinearMap.ker incB).zero_mem, rfl, fun _ _ _ => rfl⟩
      smul_mem' := fun c {u} hu =>
        ⟨(LinearMap.ker incB).smul_mem c hu.1, by simp [hu.2.1],
         fun he' f hf => by simp [hu.2.2 he' f hf]⟩ }
  let eAll : subAll E ≃ₗ[ℚ]
      symSub (LinearMap.ker incB ⊓ suppSub Eᶜ) × (∀ e' : Fin 21, YAll e') × Sym0_21 :=
    { toFun := fun Q =>
        have hAb : Q.1 ∈ subAb E := Q.2.1.1.1
        have hF1 : Q.1 ∈ subF1 E := Q.2.1.1.2
        have hF2 : Q.1 ∈ subF2 E := Q.2.1.2
        have hZ0 : Q.1 ∈ subZ0 E := Q.2.2
        let X0 : symSub (LinearMap.ker incB) :=
          ⟨(qSpaceEquiv Q.1).1.1, ⟨(qSpaceEquiv Q.1).1.2.1, ((mem_subAq_iff_xyz Q.1).mp hAb.1).1⟩⟩
        have hX_sub := (block1_f1f2_implies_supp_compl hF (X := X0)
          (fun e he e' he' hd => ((mem_subF1_iff_xyz E Q.1).mp hF1 e he e' he' hd).1)
          (fun a ha e' he' hta => ((mem_subF2_iff_xyz E hAb.1).mp hF2 a ha e' he' hta).1)).2
        (⟨(qSpaceEquiv Q.1).1.1, ⟨(qSpaceEquiv Q.1).1.2.1, hX_sub⟩⟩,
         fun e' =>
          ⟨fun e => (qSpaceEquiv Q.1).2.1.1 e' e,
           ⟨((mem_subAq_iff_xyz Q.1).mp hAb.1).2 e', (qSpaceEquiv Q.1).2.1.2 e',
            fun he' e heE => by
              cases hd : edgeDisj e e'
              · exact ((mem_subZ0_iff_xyz E Q.1).mp hZ0 e heE e' he' hd).2
              · exact ((mem_subF1_iff_xyz E Q.1).mp hF1 e heE e' he' hd).2⟩⟩,
         (qSpaceEquiv Q.1).2.2)
      map_add' := fun Q₁ Q₂ => by
        have h := map_add qSpaceEquiv Q₁.1 Q₂.1
        apply Prod.ext
        · apply Subtype.ext; exact congrArg (fun p => p.1.1) h
        · apply Prod.ext
          · funext e'; apply Subtype.ext; funext e; exact congrArg (fun p => p.2.1.1 e' e) h
          · exact congrArg (fun p => p.2.2) h
      map_smul' := fun c Q => by
        have h := map_smul qSpaceEquiv c Q.1
        apply Prod.ext
        · apply Subtype.ext; exact congrArg (fun p => p.1.1) h
        · apply Prod.ext
          · funext e'; apply Subtype.ext; funext e; exact congrArg (fun p => p.2.1.1 e' e) h
          · exact congrArg (fun p => p.2.2) h
      invFun := fun P =>
        let raw : Sym21 × Hollow21 × Sym0_21 :=
          (⟨P.1.1, ⟨P.1.2.1, fun _ => trivial⟩⟩,
           ⟨fun e' e => (P.2.1 e').1 e, fun e' => (P.2.1 e').2.2.1⟩,
           P.2.2)
        have hAq : qSpaceEquiv.symm raw ∈ subAq := (mem_subAq_iff_xyz _).mpr (by
          rw [qSpaceEquiv.apply_symm_apply]
          exact ⟨fun e => (P.1.2.2 e).1, fun e' => (P.2.1 e').2.1⟩)
        have hAb : qSpaceEquiv.symm raw ∈ subAb E := (mem_subAb_iff_xyz E _).mpr ⟨hAq, fun e he => by
          rw [qSpaceEquiv.apply_symm_apply]
          exact (P.1.2.2 e).2 e (by simp [he])⟩
        have hF1 : qSpaceEquiv.symm raw ∈ subF1 E := (mem_subF1_iff_xyz E _).mpr fun e he e' he' _ => by
          rw [qSpaceEquiv.apply_symm_apply]
          exact ⟨(P.1.2.2 e').2 e (by simp [he]), (P.2.1 e').2.2.2 he' e he⟩
        have hZ0 : qSpaceEquiv.symm raw ∈ subZ0 E := (mem_subZ0_iff_xyz E _).mpr fun e he e' he' _ => by
          rw [qSpaceEquiv.apply_symm_apply]
          exact ⟨(P.1.2.2 e').2 e (by simp [he]), (P.2.1 e').2.2.2 he' e he⟩
        have hmem_all : qSpaceEquiv.symm raw ∈ subAll E := by
          rw [p2_forest_subAll_eq_subF1Z0 E]; exact ⟨⟨hAb, hF1⟩, hZ0⟩
        ⟨qSpaceEquiv.symm raw, hmem_all⟩
      left_inv := fun Q => by apply Subtype.ext; exact qSpaceEquiv.symm_apply_apply Q.1
      right_inv := fun P => by
        rcases P with ⟨X, Y, Z⟩
        apply Prod.ext
        · apply Subtype.ext
          change (qSpaceEquiv (qSpaceEquiv.symm _)).1.1 = X.1
          rw [qSpaceEquiv.apply_symm_apply]
        · apply Prod.ext
          · funext e'; apply Subtype.ext; funext e
            change (qSpaceEquiv (qSpaceEquiv.symm _)).2.1.1 e' e = (Y e').1 e
            rw [qSpaceEquiv.apply_symm_apply]
          · change (qSpaceEquiv (qSpaceEquiv.symm _)).2.2 = Z
            rw [qSpaceEquiv.apply_symm_apply] }
  have hYAll_dim : ∀ e' : Fin 21,
      Module.finrank ℚ (YAll e') = if e' ∈ E then 13 else 13 - E.card := by
    intro e'
    by_cases he' : e' ∈ E
    · rw [ite_eq_left he']
      have heq : YAll e' = LinearMap.ker incB ⊓ suppSub (Finset.univ.erase e') := by
        ext y
        change (y ∈ LinearMap.ker incB ∧ y e' = 0 ∧ (e' ∉ E → ∀ f ∈ E, y f = 0)) ↔
          (y ∈ LinearMap.ker incB ∧ ∀ f, f ∉ Finset.univ.erase e' → y f = 0)
        constructor
        · rintro ⟨hk, h0, _⟩
          refine ⟨hk, fun f hf => ?_⟩
          have hfe : f = e' := by simpa [Finset.mem_erase] using hf
          rw [hfe]; exact h0
        · rintro ⟨hk, hs⟩
          exact ⟨hk, hs e' (Finset.notMem_erase _ _), fun hnot => (hnot he').elim⟩
      rw [heq]; exact hY_full_dim e'
    · rw [ite_eq_right he']
      have heq : YAll e' = LinearMap.ker incB ⊓ suppSub (Eᶜ.erase e') := by
        ext y
        change (y ∈ LinearMap.ker incB ∧ y e' = 0 ∧ (e' ∉ E → ∀ f ∈ E, y f = 0)) ↔
          (y ∈ LinearMap.ker incB ∧ ∀ f, f ∉ Eᶜ.erase e' → y f = 0)
        constructor
        · rintro ⟨hk, h0, hE'⟩
          refine ⟨hk, fun f hf => ?_⟩
          by_cases hfe : f = e'
          · rw [hfe]; exact h0
          · have hfE : f ∈ E := by
              by_contra hnot
              exact hf (Finset.mem_erase.mpr ⟨hfe, Finset.mem_compl.mpr hnot⟩)
            exact hE' he' f hfE
        · rintro ⟨hk, hs⟩
          exact ⟨hk, hs e' (Finset.notMem_erase _ _), fun _ f hf =>
            hs f (fun h => (Finset.mem_compl.mp (Finset.mem_erase.mp h).2) hf)⟩
      rw [heq]; exact (hEc_er_surj_dim e' he').2
  have hYAll_sum : (∑ e' : Fin 21, Module.finrank ℚ (YAll e')) =
      E.card * 13 + (21 - E.card) * (13 - E.card) := by
    simp_rw [hYAll_dim]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have h1 : (Finset.univ.filter fun e' : Fin 21 => e' ∈ E) = E := by ext x; simp
    have h2 : (Finset.univ.filter fun e' : Fin 21 => e' ∉ E) = Eᶜ := by ext x; simp
    rw [h1, h2, hEc_card]
  have hAll_dim : Module.finrank ℚ (subAll E) =
      (14 - E.card) * (15 - E.card) / 2 + E.card * 13 + (21 - E.card) * (13 - E.card) + 210 := by
    rw [eAll.finrank_eq, Module.finrank_prod, Module.finrank_prod, finrank_symSub,
      hEc_surj_dim.2, Module.finrank_pi_fintype, hYAll_sum, finrank_sym0_21]
    have h15 : 14 - E.card + 1 = 15 - E.card := by omega
    rw [h15]; omega
  have hAll_rank_diff : sysRank (subAll E) - sysRank (subAb E) = 3 * E.card * (23 - E.card) / 2 := by
    have hqAll := Submodule.finrank_quotient_add_finrank (subAll E)
    rw [hQ861, hAll_dim] at hqAll
    have hk : E.card = 0 ∨ E.card = 1 ∨ E.card = 2 ∨ E.card = 3 ∨ E.card = 4 ∨ E.card = 5 := by omega
    set rAll := Module.finrank ℚ (QSpace ⧸ subAll E)
    set rAb := Module.finrank ℚ (QSpace ⧸ subAb E)
    have hAb_r : rAb = 273 + E.card := hAb_rank
    change rAll - rAb = 3 * E.card * (23 - E.card) / 2
    rcases hk with h | h | h | h | h | h <;> rw [h] at hqAll hAb_r ⊢ <;> omega
  -- ===== Part 3: `finrank ℚ (subF1F2 E) = finrank ℚ (subAll E) + (forestCherries E).card` =====
  let YF12 : Fin 21 → Submodule ℚ (Fin 21 → ℚ) := fun e' =>
    { carrier := {y | y ∈ LinearMap.ker incB ∧ y e' = 0 ∧
        (e' ∉ E →
          (∀ f ∈ E, edgeDisj f e' = true → y f = 0) ∧
          (∀ a : Fin 7, 1 ≤ edgeDeg E a → edgeTouch a e' = false →
            ∑ f ∈ E.filter (fun f => edgeTouch a f = true), y f = 0))}
      add_mem' := fun {u v} hu hv =>
        ⟨(LinearMap.ker incB).add_mem hu.1 hv.1, by simp [hu.2.1, hv.2.1],
         fun he' =>
           ⟨fun f hf hd => by simp [(hu.2.2 he').1 f hf hd, (hv.2.2 he').1 f hf hd],
            fun a ha hta => by
              change ∑ f ∈ _, (u f + v f) = 0
              rw [Finset.sum_add_distrib, (hu.2.2 he').2 a ha hta, (hv.2.2 he').2 a ha hta, add_zero]⟩⟩
      zero_mem' := ⟨(LinearMap.ker incB).zero_mem, rfl, fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => by simp⟩⟩
      smul_mem' := fun c {u} hu =>
        ⟨(LinearMap.ker incB).smul_mem c hu.1, by simp [hu.2.1],
         fun he' =>
           ⟨fun f hf hd => by simp [(hu.2.2 he').1 f hf hd],
            fun a ha hta => by
              change ∑ f ∈ _, c * u f = 0
              rw [← Finset.mul_sum, (hu.2.2 he').2 a ha hta, mul_zero]⟩⟩ }
  let eF12 : subF1F2 E ≃ₗ[ℚ]
      symSub (LinearMap.ker incB ⊓ suppSub Eᶜ) × (∀ e' : Fin 21, YF12 e') × Sym0_21 :=
    { toFun := fun Q =>
        have hAb : Q.1 ∈ subAb E := Q.2.1.1
        have hF1 : Q.1 ∈ subF1 E := Q.2.1.2
        have hF2 : Q.1 ∈ subF2 E := Q.2.2
        let X0 : symSub (LinearMap.ker incB) :=
          ⟨(qSpaceEquiv Q.1).1.1, ⟨(qSpaceEquiv Q.1).1.2.1, ((mem_subAq_iff_xyz Q.1).mp hAb.1).1⟩⟩
        have hX_sub := (block1_f1f2_implies_supp_compl hF (X := X0)
          (fun e he e' he' hd => ((mem_subF1_iff_xyz E Q.1).mp hF1 e he e' he' hd).1)
          (fun a ha e' he' hta => ((mem_subF2_iff_xyz E hAb.1).mp hF2 a ha e' he' hta).1)).2
        (⟨(qSpaceEquiv Q.1).1.1, ⟨(qSpaceEquiv Q.1).1.2.1, hX_sub⟩⟩,
         fun e' =>
          ⟨fun e => (qSpaceEquiv Q.1).2.1.1 e' e,
           ⟨((mem_subAq_iff_xyz Q.1).mp hAb.1).2 e', (qSpaceEquiv Q.1).2.1.2 e',
            fun he' =>
              ⟨fun f hf hd => ((mem_subF1_iff_xyz E Q.1).mp hF1 f hf e' he' hd).2,
               fun a ha hta => ((mem_subF2_iff_xyz E hAb.1).mp hF2 a ha e' he' hta).2⟩⟩⟩,
         (qSpaceEquiv Q.1).2.2)
      map_add' := fun Q₁ Q₂ => by
        have h := map_add qSpaceEquiv Q₁.1 Q₂.1
        apply Prod.ext
        · apply Subtype.ext; exact congrArg (fun p => p.1.1) h
        · apply Prod.ext
          · funext e'; apply Subtype.ext; funext e; exact congrArg (fun p => p.2.1.1 e' e) h
          · exact congrArg (fun p => p.2.2) h
      map_smul' := fun c Q => by
        have h := map_smul qSpaceEquiv c Q.1
        apply Prod.ext
        · apply Subtype.ext; exact congrArg (fun p => p.1.1) h
        · apply Prod.ext
          · funext e'; apply Subtype.ext; funext e; exact congrArg (fun p => p.2.1.1 e' e) h
          · exact congrArg (fun p => p.2.2) h
      invFun := fun P =>
        let raw : Sym21 × Hollow21 × Sym0_21 :=
          (⟨P.1.1, ⟨P.1.2.1, fun _ => trivial⟩⟩,
           ⟨fun e' e => (P.2.1 e').1 e, fun e' => (P.2.1 e').2.2.1⟩,
           P.2.2)
        have hAq : qSpaceEquiv.symm raw ∈ subAq := (mem_subAq_iff_xyz _).mpr (by
          rw [qSpaceEquiv.apply_symm_apply]
          exact ⟨fun e => (P.1.2.2 e).1, fun e' => (P.2.1 e').2.1⟩)
        have hAb : qSpaceEquiv.symm raw ∈ subAb E := (mem_subAb_iff_xyz E _).mpr ⟨hAq, fun e he => by
          rw [qSpaceEquiv.apply_symm_apply]
          exact (P.1.2.2 e).2 e (by simp [he])⟩
        have hF1 : qSpaceEquiv.symm raw ∈ subF1 E := (mem_subF1_iff_xyz E _).mpr fun e he e' he' hd => by
          rw [qSpaceEquiv.apply_symm_apply]
          exact ⟨(P.1.2.2 e').2 e (by simp [he]), ((P.2.1 e').2.2.2 he').1 e he hd⟩
        have hF2 : qSpaceEquiv.symm raw ∈ subF2 E := (mem_subF2_iff_xyz E hAq).mpr fun a ha e' he' hta => by
          rw [qSpaceEquiv.apply_symm_apply]
          exact ⟨Finset.sum_eq_zero fun e he =>
              (P.1.2.2 e').2 e (by simp [(Finset.mem_filter.mp he).1]),
            ((P.2.1 e').2.2.2 he').2 a ha hta⟩
        ⟨qSpaceEquiv.symm raw, ⟨⟨hAb, hF1⟩, hF2⟩⟩
      left_inv := fun Q => by apply Subtype.ext; exact qSpaceEquiv.symm_apply_apply Q.1
      right_inv := fun P => by
        rcases P with ⟨X, Y, Z⟩
        apply Prod.ext
        · apply Subtype.ext
          change (qSpaceEquiv (qSpaceEquiv.symm _)).1.1 = X.1
          rw [qSpaceEquiv.apply_symm_apply]
        · apply Prod.ext
          · funext e'; apply Subtype.ext; funext e
            change (qSpaceEquiv (qSpaceEquiv.symm _)).2.1.1 e' e = (Y e').1 e
            rw [qSpaceEquiv.apply_symm_apply]
          · change (qSpaceEquiv (qSpaceEquiv.symm _)).2.2 = Z
            rw [qSpaceEquiv.apply_symm_apply] }
  -- Exact per-`e'` dimension comparison: `finrank (YF12 e') = finrank (YAll e') + [e' ∈ forestCherries E]`
  have hYF12_dim : ∀ e' : Fin 21,
      Module.finrank ℚ (YF12 e') =
        Module.finrank ℚ (YAll e') + if e' ∈ forestCherries E then 1 else 0 := by
    intro e'
    by_cases he' : e' ∈ E
    · have hnotC : e' ∉ forestCherries E := fun h => (Finset.mem_filter.mp h).2.1 he'
      rw [ite_eq_right hnotC, add_zero]
      have heq : YF12 e' = YAll e' := by
        ext y
        change (y ∈ LinearMap.ker incB ∧ y e' = 0 ∧ (e' ∉ E → _)) ↔
          (y ∈ LinearMap.ker incB ∧ y e' = 0 ∧ (e' ∉ E → _))
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2, fun h => (h he').elim⟩
        · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2, fun h => (h he').elim⟩
      rw [heq]
    · by_cases hC : e' ∈ forestCherries E
      · -- Cherry case: `finrank (YF12 e') = finrank (YAll e') + 1`
        rw [ite_eq_left hC]
        obtain ⟨_, a, hax, hay, haxE, hayE⟩ := (Finset.mem_filter.mp hC).2
        set x := edgeI e'
        set y := edgeJ e'
        have hxy : x ≠ y := edgeI_ne_edgeJ e'
        have hx_e' : edgeTouch x e' = true := (edgeTouch_iff _ _).mpr (Or.inl rfl)
        have hy_e' : edgeTouch y e' = true := (edgeTouch_iff _ _).mpr (Or.inr rfl)
        have hstr := cherry_star_structure hF hxy hax hay haxE hayE
        set f₁ := edgeOfPair a x
        set f₂ := edgeOfPair a y
        have he'_eq : e' = edgeOfPair x y :=
          edge_eq_edgeOfPair hxy hx_e' hy_e'
        have hne_f1f2 : f₁ ≠ f₂ := by
          intro h
          have hty : edgeTouch y f₂ = true := (edgeTouch_edgeOfPair hay).2
          rw [← h] at hty
          rcases (edgeTouch_eq_iff_mem hax (edgeTouch_edgeOfPair hax).1
              (edgeTouch_edgeOfPair hax).2 y).mp hty with h1 | h1
          · exact hay h1.symm
          · exact hxy h1.symm
        have ha_not_e' : edgeTouch a e' = false := Bool.eq_false_iff.mpr fun ht => by
          rcases (edgeTouch_iff a e').mp ht with h | h
          · exact hax h.symm
          · exact hay h.symm
        let evalF1 : YF12 e' →ₗ[ℚ] ℚ :=
          { toFun := fun v => v.1 f₁
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        -- Kernel of `evalF1` is linearly equivalent to `YAll e'`
        have hker_eq : LinearMap.ker evalF1 ≃ₗ[ℚ] YAll e' :=
          { toFun := fun v =>
              ⟨v.1.1,
               ⟨v.1.2.1, v.1.2.2.1, fun _ f hfE => by
                  have hF12 := v.1.2.2.2 he'
                  by_cases hf1 : f = f₁
                  · rw [hf1]; exact v.2
                  · by_cases hf2 : f = f₂
                    · have hF2a := hF12.2 a (by omega) ha_not_e'
                      have hsub : ({f₁, f₂} : Finset (Fin 21)) ⊆ E.filter (fun g => edgeTouch a g = true) := by
                        intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
                        rcases hg with rfl | rfl
                        · exact Finset.mem_filter.mpr ⟨haxE, (edgeTouch_edgeOfPair hax).1⟩
                        · exact Finset.mem_filter.mpr ⟨hayE, (edgeTouch_edgeOfPair hay).1⟩
                      rw [← Finset.sum_subset hsub (fun g hg hnot => by
                        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                        have hdg : edgeDisj g e' = true := by
                          rw [he'_eq]; exact hstr.2.2.2.2.2.2.1 g (Finset.mem_filter.mp hg).1 hnot.1 hnot.2
                        exact hF12.1 g (Finset.mem_filter.mp hg).1 hdg),
                        Finset.sum_pair hne_f1f2] at hF2a
                      have hv1 : v.1.1 f₁ = 0 := v.2
                      rw [hf2]; linarith
                    · have hdf : edgeDisj f e' = true := by
                        rw [he'_eq]; exact hstr.2.2.2.2.2.2.1 f hfE hf1 hf2
                      exact hF12.1 f hfE hdf⟩⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun w =>
              have hwE : ∀ f ∈ E, w.1 f = 0 := w.2.2.2 he'
              ⟨⟨w.1, ⟨w.2.1, w.2.2.1, fun _ =>
                ⟨fun f hf _ => hwE f hf,
                 fun b _ _ => Finset.sum_eq_zero fun f hf => hwE f (Finset.mem_filter.mp hf).1⟩⟩⟩,
               hwE f₁ haxE⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        -- `evalF1` is surjective onto `ℚ` via `v₀ = δ_{f₁} - δ_{f₂} + w` (`w ∈ suppSub (Eᶜ.erase e')`)
        have heval_surj : Function.Surjective evalF1 := by
          let d0 : Fin 21 → ℚ :=
            Pi.single (M := fun _ : Fin 21 => ℚ) f₁ (1 : ℚ) -
            Pi.single (M := fun _ : Fin 21 => ℚ) f₂ (1 : ℚ)
          obtain ⟨w, hw⟩ := (hEc_er_surj_dim e' he').1 (-incB d0)
          let y0 : Fin 21 → ℚ := d0 + w.1
          have hy0_ker : y0 ∈ LinearMap.ker incB := by
            change incB (d0 + w.1) = 0
            rw [map_add]
            have hw' : incB w.1 = -incB d0 := hw
            rw [hw', add_neg_cancel]
          have hw_e' : w.1 e' = 0 := w.2 e' (Finset.notMem_erase _ _)
          have hw_E : ∀ f ∈ E, w.1 f = 0 := fun f hf =>
            w.2 f (fun h => (Finset.mem_compl.mp (Finset.mem_erase.mp h).2) hf)
          have hf1_ne_e' : f₁ ≠ e' := fun h => he' (h ▸ haxE)
          have hf2_ne_e' : f₂ ≠ e' := fun h => he' (h ▸ hayE)
          have hy0_mem : y0 ∈ YF12 e' := by
            refine ⟨hy0_ker, ?_, fun _ => ⟨?_, ?_⟩⟩
            · dsimp only [y0, d0]
              simp [hf1_ne_e'.symm, hf2_ne_e'.symm, hw_e']
            · intro f hfE hdf
              have hff1 : f ≠ f₁ := fun h => by
                subst h
                have hx := (edgeTouch_edgeOfPair hax).2
                have hd := (edgeDisj_iff f₁ e').mp hdf
                have hx_eq : edgeI f₁ = x ∨ edgeJ f₁ = x := (edgeTouch_iff x f₁).mp hx
                rcases hx_eq with h1 | h1
                · have h0 := hd.1; rw [h1, hx_e'] at h0; simp at h0
                · have h0 := hd.2; rw [h1, hx_e'] at h0; simp at h0
              have hff2 : f ≠ f₂ := fun h => by
                subst h
                have hy := (edgeTouch_edgeOfPair hay).2
                have hd := (edgeDisj_iff f₂ e').mp hdf
                have hy_eq : edgeI f₂ = y ∨ edgeJ f₂ = y := (edgeTouch_iff y f₂).mp hy
                rcases hy_eq with h1 | h1
                · have h0 := hd.1; rw [h1, hy_e'] at h0; simp at h0
                · have h0 := hd.2; rw [h1, hy_e'] at h0; simp at h0
              dsimp only [y0, d0]
              simp [hff1, hff2, hw_E f hfE]
            · intro b _ htb
              by_cases hba : b = a
              · subst hba
                have hsub : ({f₁, f₂} : Finset (Fin 21)) ⊆ E.filter (fun g => edgeTouch b g = true) := by
                  intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
                  rcases hg with rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨haxE, (edgeTouch_edgeOfPair hax).1⟩
                  · exact Finset.mem_filter.mpr ⟨hayE, (edgeTouch_edgeOfPair hay).1⟩
                rw [← Finset.sum_subset hsub (fun g hg hnot => by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                  dsimp only [y0, d0]
                  simp [hnot.1, hnot.2, hw_E g (Finset.mem_filter.mp hg).1]),
                  Finset.sum_pair hne_f1f2]
                dsimp only [y0, d0]
                simp [hne_f1f2, hne_f1f2.symm, hw_E f₁ haxE, hw_E f₂ hayE]
              · refine Finset.sum_eq_zero fun g hg => ?_
                obtain ⟨hgE, hgb⟩ := Finset.mem_filter.mp hg
                have hgf1 : g ≠ f₁ := fun h => by
                  rw [h] at hgb
                  rcases (edgeTouch_eq_iff_mem hax (edgeTouch_edgeOfPair hax).1
                      (edgeTouch_edgeOfPair hax).2 b).mp hgb with h1 | h1
                  · exact hba h1
                  · rw [h1, hx_e'] at htb; simp at htb
                have hgf2 : g ≠ f₂ := fun h => by
                  rw [h] at hgb
                  rcases (edgeTouch_eq_iff_mem hay (edgeTouch_edgeOfPair hay).1
                      (edgeTouch_edgeOfPair hay).2 b).mp hgb with h1 | h1
                  · exact hba h1
                  · rw [h1, hy_e'] at htb; simp at htb
                dsimp only [y0, d0]
                simp [hgf1, hgf2, hw_E g hgE]
          intro r
          refine ⟨r • ⟨y0, hy0_mem⟩, ?_⟩
          rw [map_smul, smul_eq_mul]
          have h1 : evalF1 ⟨y0, hy0_mem⟩ = 1 := by
            change (Pi.single (M := fun _ : Fin 21 => ℚ) f₁ (1 : ℚ) f₁ -
              Pi.single (M := fun _ : Fin 21 => ℚ) f₂ (1 : ℚ) f₁) + w.1 f₁ = 1
            simp [hne_f1f2, hw_E f₁ haxE]
          rw [h1, mul_one]
        have hrn := LinearMap.finrank_range_add_finrank_ker evalF1
        rw [LinearMap.range_eq_top.mpr heval_surj, finrank_top, Module.finrank_self,
          hker_eq.finrank_eq] at hrn
        omega
      · -- Non-cherry case: `YF12 e' = YAll e'`
        rw [ite_eq_right hC, add_zero]
        have hsub_eq : YF12 e' = YAll e' := by
          ext y
          change (y ∈ LinearMap.ker incB ∧ y e' = 0 ∧ (e' ∉ E → _)) ↔
            (y ∈ LinearMap.ker incB ∧ y e' = 0 ∧ (e' ∉ E → _))
          constructor
          · rintro ⟨hyk, hye', hy12⟩
            obtain ⟨hyF1, hyF2⟩ := hy12 he'
            refine ⟨hyk, hye', fun _ f hfE => ?_⟩
            have hfe' : f ≠ e' := fun h => he' (h ▸ hfE)
            cases hd : edgeDisj f e'
            · -- `f` and `e'` share a vertex `x`; since `e'` is NOT a cherry, `edgeOfPair a z ∉ E`
              have hex_shared : ∃ x : Fin 7, edgeTouch x f = true ∧ edgeTouch x e' = true := by
                by_contra hnone; push Not at hnone
                have hI : edgeTouch (edgeI f) e' = false := Bool.eq_false_iff.mpr fun ht =>
                  hnone (edgeI f) ((edgeTouch_iff _ _).mpr (Or.inl rfl)) ht
                have hJ : edgeTouch (edgeJ f) e' = false := Bool.eq_false_iff.mpr fun ht =>
                  hnone (edgeJ f) ((edgeTouch_iff _ _).mpr (Or.inr rfl)) ht
                have := (edgeDisj_iff f e').mpr ⟨hI, hJ⟩
                rw [hd] at this; simp at this
              obtain ⟨x, hxf, hxe'⟩ := hex_shared
              obtain ⟨hax, hta_f, hf_eq⟩ := edgeTouch_other hxf
              obtain ⟨hzx, htz_e', he'_eq⟩ := edgeTouch_other hxe'
              set a := edgeOther f x
              set z := edgeOther e' x
              have haz : a ≠ z := fun h => hfe' (by rw [hf_eq, he'_eq, h])
              have ha_not_e' : edgeTouch a e' = false := Bool.eq_false_iff.mpr fun ht => by
                rcases (edgeTouch_eq_iff_mem hzx.symm hxe' htz_e' a).mp ht with h | h
                · exact hax h
                · exact haz h
              have haz_notE : edgeOfPair a z ∉ E := by
                intro hmem
                apply hC
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, he', a, ?_, ?_, ?_, ?_⟩
                · intro h
                  exact (Bool.eq_false_iff.mp ha_not_e') ((edgeTouch_iff _ _).mpr (Or.inl h.symm))
                · intro h
                  exact (Bool.eq_false_iff.mp ha_not_e') ((edgeTouch_iff _ _).mpr (Or.inr h.symm))
                · rcases (edgeTouch_eq_iff_mem hzx.symm hxe' htz_e' (edgeI e')).mp
                      ((edgeTouch_iff _ _).mpr (Or.inl rfl)) with h | h
                  · rw [h, edgeOfPair_symm, ← hf_eq]; exact hfE
                  · rw [h]; exact hmem
                · rcases (edgeTouch_eq_iff_mem hzx.symm hxe' htz_e' (edgeJ e')).mp
                      ((edgeTouch_iff _ _).mpr (Or.inr rfl)) with h | h
                  · rw [h, edgeOfPair_symm, ← hf_eq]; exact hfE
                  · rw [h]; exact hmem
              have hda_pos : 1 ≤ edgeDeg E a :=
                Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hfE, hta_f⟩⟩
              have hF2a := hyF2 a hda_pos ha_not_e'
              have hf_mem : f ∈ E.filter (fun g => edgeTouch a g = true) :=
                Finset.mem_filter.mpr ⟨hfE, hta_f⟩
              rw [← Finset.add_sum_erase _ _ hf_mem] at hF2a
              have her : ∑ g ∈ (E.filter fun g => edgeTouch a g = true).erase f, y g = 0 :=
                Finset.sum_eq_zero fun g hg => by
                  obtain ⟨hgf, hgin⟩ := Finset.mem_erase.mp hg
                  obtain ⟨hgE, hga⟩ := Finset.mem_filter.mp hgin
                  obtain ⟨hka, htk_g, hg_eq⟩ := edgeTouch_other hga
                  set k := edgeOther g a
                  have hkx : k ≠ x := fun h => hgf (by rw [hg_eq, hf_eq, h, edgeOfPair_symm])
                  have hkz : k ≠ z := fun h => haz_notE (by rw [← h, ← hg_eq]; exact hgE)
                  have hdg : edgeDisj g e' = true := by
                    rw [edgeDisj_symm, edgeDisj_iff]
                    have hnot_g : ∀ w : Fin 7, w = x ∨ w = z → edgeTouch w g = false := fun w hw =>
                      Bool.eq_false_iff.mpr fun ht => by
                        rcases (edgeTouch_eq_iff_mem hka.symm hga htk_g w).mp ht with rfl | rfl
                        · rcases hw with h | h; exact hax h; exact haz h
                        · rcases hw with h | h; exact hkx h; exact hkz h
                    have hI' := (edgeTouch_eq_iff_mem hzx.symm hxe' htz_e' (edgeI e')).mp
                      ((edgeTouch_iff _ _).mpr (Or.inl rfl))
                    have hJ' := (edgeTouch_eq_iff_mem hzx.symm hxe' htz_e' (edgeJ e')).mp
                      ((edgeTouch_iff _ _).mpr (Or.inr rfl))
                    exact ⟨hnot_g _ hI', hnot_g _ hJ'⟩
                  exact hyF1 g hgE hdg
              linarith
            · exact hyF1 f hfE hd
          · rintro ⟨hyk, hye', hys⟩
            have hyE : ∀ f ∈ E, y f = 0 := hys he'
            exact ⟨hyk, hye', fun _ =>
              ⟨fun f hf _ => hyE f hf,
               fun a _ _ => Finset.sum_eq_zero fun f hf => hyE f (Finset.mem_filter.mp hf).1⟩⟩
        rw [hsub_eq]
  have hF12_dim : Module.finrank ℚ (subF1F2 E) =
      Module.finrank ℚ (subAll E) + (forestCherries E).card := by
    rw [eF12.finrank_eq, eAll.finrank_eq, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp_rw [hYF12_dim, Finset.sum_add_distrib]
    have hch : (∑ e' : Fin 21, if e' ∈ forestCherries E then 1 else 0) = (forestCherries E).card := by
      rw [← Finset.card_filter]; simp
    rw [hch]
    set a := Module.finrank ℚ (symSub (LinearMap.ker incB ⊓ suppSub Eᶜ))
    set b := ∑ x : Fin 21, Module.finrank ℚ (YAll x)
    set c := Module.finrank ℚ Sym0_21
    omega
  have hZ0_gap : sysRank (subAll E) - sysRank (subF1F2 E) = ∑ a : Fin 7, (edgeDeg E a).choose 2 := by
    have hqAll := Submodule.finrank_quotient_add_finrank (subAll E)
    have hqF12 := Submodule.finrank_quotient_add_finrank (subF1F2 E)
    rw [hQ861] at hqAll hqF12
    rw [hF12_dim] at hqF12
    rw [← card_forestCherries hF]
    set rAll := Module.finrank ℚ (QSpace ⧸ subAll E)
    set rF12 := Module.finrank ℚ (QSpace ⧸ subF1F2 E)
    set dAll := Module.finrank ℚ (subAll E)
    change rAll - rF12 = (forestCherries E).card
    omega
  exact ⟨hAb_rank, p2_forest_subAll_eq_subF1Z0 E, hAll_rank_diff, hZ0_gap⟩

end ForestRankLaw

/-! ### Section 5: Exact Wave-30 Verification Across All `9` Nonempty `K₃/P₄`-Free `7`-Vertex Forests -/

section Wave30NineForests

/-- Exact count of Wave-30 `F1` equations for edge set `E`. -/
def wave30CountF1 (E : Finset (Fin 21)) : ℕ :=
  (E.sum fun e => (Finset.univ.filter fun w : Fin 42 =>
    w ∉ forestOrbs E ∧ edgeDisj e (orbEdge w) = true).card)

/-- Exact count of Wave-30 `Z0` equations for edge set `E`. -/
def wave30CountZ0 (E : Finset (Fin 21)) : ℕ :=
  (E.sum fun e => (Finset.univ.filter fun w : Fin 42 =>
    w ∉ forestOrbs E ∧ edgeDisj e (orbEdge w) = false).card)

/-- Exact count of Wave-30 `F2` equations for edge set `E`. -/
def wave30CountF2 (E : Finset (Fin 21)) : ℕ :=
  ((Finset.univ.filter fun a : Fin 7 => 1 ≤ edgeDeg E a).sum fun a =>
    (Finset.univ.filter fun v : Fin 42 => v ∉ forestOrbs E ∧ orbitTouch a v = false).card)

/-- The `9` canonical nonempty `K₃/P₄`-free `7`-vertex forests from Wave 30 (`wave30_forest_ker.py`). -/
def forestK2 : Finset (Fin 21) := {edgeOfPair 0 1}
def forestP3 : Finset (Fin 21) := {edgeOfPair 0 1, edgeOfPair 0 2}
def forest2K2 : Finset (Fin 21) := {edgeOfPair 0 1, edgeOfPair 2 3}
def forestK13 : Finset (Fin 21) := {edgeOfPair 0 1, edgeOfPair 0 2, edgeOfPair 0 3}
def forestP3K2 : Finset (Fin 21) := {edgeOfPair 0 1, edgeOfPair 0 2, edgeOfPair 3 4}
def forest3K2 : Finset (Fin 21) := {edgeOfPair 0 1, edgeOfPair 2 3, edgeOfPair 4 5}
def forestK13K2 : Finset (Fin 21) := {edgeOfPair 0 1, edgeOfPair 0 2, edgeOfPair 0 3, edgeOfPair 4 5}
def forest2P3 : Finset (Fin 21) := {edgeOfPair 0 1, edgeOfPair 0 2, edgeOfPair 3 4, edgeOfPair 3 5}
def forestK13P3 : Finset (Fin 21) :=
  {edgeOfPair 0 1, edgeOfPair 0 2, edgeOfPair 0 3, edgeOfPair 4 5, edgeOfPair 4 6}

/-- Exact helper instantiating the Wave-30 `8`-tuple
`(n_f1, n_z0, n_f2, rk_base, rk_f1_f2, rk_all, Δrank_all, z0_gap)` for any star forest. -/
private lemma wave30_forest_row (E : Finset (Fin 21)) (k nf1 nz0 nf2 rkb rkf12 rka drk gap : ℕ)
    (hF : IsK3P4FreeForest E) (hk : E.card = k) (hk5 : k ≤ 5)
    (hdeg : ∀ a : Fin 7, edgeDeg E a ≤ 4)
    (hf1 : wave30CountF1 E = nf1) (hz0 : wave30CountZ0 E = nz0) (hf2 : wave30CountF2 E = nf2)
    (hgap : (∑ a : Fin 7, (edgeDeg E a).choose 2) = gap)
    (hrkb : 273 + k = rkb) (hdrk : 3 * k * (23 - k) / 2 = drk)
    (hrka : rkb + drk = rka) (hrkf12 : rkf12 + gap = rka) :
    wave30CountF1 E = nf1 ∧ wave30CountZ0 E = nz0 ∧ wave30CountF2 E = nf2 ∧
    sysRank (subAb E) = rkb ∧ sysRank (subF1F2 E) = rkf12 ∧ sysRank (subAll E) = rka ∧
    sysRank (subAll E) - sysRank (subAb E) = drk ∧
    sysRank (subAll E) - sysRank (subF1F2 E) = gap := by
  obtain ⟨h1, _, h3, h4⟩ := p2_star_forest_rank_law hF (by omega) hdeg
  rw [hk, hrkb] at h1
  rw [hk, hdrk] at h3
  rw [hgap] at h4
  -- `subAll E ≤ subAb E` and `subAll E ≤ subF1F2 E`, so `sysRank (subAb E) ≤ sysRank (subAll E)` etc.
  have hQ861 := p2_qspace_base_rank_273.1
  have hle_ab : sysRank (subAb E) ≤ sysRank (subAll E) := by
    have hsub : subAll E ≤ subAb E := fun _ h => h.1.1.1
    have h1' := Submodule.finrank_quotient_add_finrank (subAll E)
    have h2' := Submodule.finrank_quotient_add_finrank (subAb E)
    have hmono := Submodule.finrank_mono hsub
    set rAll := Module.finrank ℚ (QSpace ⧸ subAll E)
    set rAb := Module.finrank ℚ (QSpace ⧸ subAb E)
    set dAll := Module.finrank ℚ (subAll E)
    set dAb := Module.finrank ℚ (subAb E)
    change rAb ≤ rAll; omega
  have hle_f12 : sysRank (subF1F2 E) ≤ sysRank (subAll E) := by
    have hsub : subAll E ≤ subF1F2 E := fun _ h => h.1
    have h1' := Submodule.finrank_quotient_add_finrank (subAll E)
    have h2' := Submodule.finrank_quotient_add_finrank (subF1F2 E)
    have hmono := Submodule.finrank_mono hsub
    set rAll := Module.finrank ℚ (QSpace ⧸ subAll E)
    set rF12 := Module.finrank ℚ (QSpace ⧸ subF1F2 E)
    set dAll := Module.finrank ℚ (subAll E)
    set dF12 := Module.finrank ℚ (subF1F2 E)
    change rF12 ≤ rAll; omega
  exact ⟨hf1, hz0, hf2, h1, by omega, by omega, h3, h4⟩

/-- **Exact Wave-30 `9`-Forest Master Table (Pure `ℚ`, Matching `wave30_forest_ker.py`):**
Verifies exact `(n_f1, n_z0, n_f2, rk_base, rk_f1_f2, rk_all, Δrank_all, z0_gap)` across all `9`
nonempty `K₃/P₄`-free `7`-vertex forests (`K2, P3, 2K2, K13, P3_K2, 3K2, K13_K2, 2P3, K13_P3`):
- `K2     (|F|=1)`: `F1=20, Z0=20, F2= 60 | rk: 274 -> 307 -> 307 (+ 33, gap=0)`
- `P3     (|F|=2)`: `F1=40, Z0=36, F2= 86 | rk: 275 -> 337 -> 338 (+ 63, gap=1)`
- `2K2    (|F|=2)`: `F1=36, Z0=40, F2=112 | rk: 275 -> 338 -> 338 (+ 63, gap=0)`
- `K13    (|F|=3)`: `F1=60, Z0=48, F2=108 | rk: 276 -> 363 -> 366 (+ 90, gap=3)`
- `P3_K2  (|F|=3)`: `F1=52, Z0=56, F2=132 | rk: 276 -> 365 -> 366 (+ 90, gap=1)`
- `3K2    (|F|=3)`: `F1=48, Z0=60, F2=156 | rk: 276 -> 366 -> 366 (+ 90, gap=0)`
- `K13_K2 (|F|=4)`: `F1=68, Z0=68, F2=148 | rk: 277 -> 388 -> 391 (+114, gap=3)`
- `2P3    (|F|=4)`: `F1=64, Z0=72, F2=148 | rk: 277 -> 389 -> 391 (+114, gap=2)`
- `K13_P3 (|F|=5)`: `F1=76, Z0=84, F2=160 | rk: 278 -> 409 -> 413 (+135, gap=4)`. -/
theorem p2_wave30_nine_forests_table :
    (wave30CountF1 forestK2 = 20 ∧ wave30CountZ0 forestK2 = 20 ∧ wave30CountF2 forestK2 = 60 ∧
     sysRank (subAb forestK2) = 274 ∧ sysRank (subF1F2 forestK2) = 307 ∧ sysRank (subAll forestK2) = 307 ∧
     sysRank (subAll forestK2) - sysRank (subAb forestK2) = 33 ∧
     sysRank (subAll forestK2) - sysRank (subF1F2 forestK2) = 0) ∧
    (wave30CountF1 forestP3 = 40 ∧ wave30CountZ0 forestP3 = 36 ∧ wave30CountF2 forestP3 = 86 ∧
     sysRank (subAb forestP3) = 275 ∧ sysRank (subF1F2 forestP3) = 337 ∧ sysRank (subAll forestP3) = 338 ∧
     sysRank (subAll forestP3) - sysRank (subAb forestP3) = 63 ∧
     sysRank (subAll forestP3) - sysRank (subF1F2 forestP3) = 1) ∧
    (wave30CountF1 forest2K2 = 36 ∧ wave30CountZ0 forest2K2 = 40 ∧ wave30CountF2 forest2K2 = 112 ∧
     sysRank (subAb forest2K2) = 275 ∧ sysRank (subF1F2 forest2K2) = 338 ∧ sysRank (subAll forest2K2) = 338 ∧
     sysRank (subAll forest2K2) - sysRank (subAb forest2K2) = 63 ∧
     sysRank (subAll forest2K2) - sysRank (subF1F2 forest2K2) = 0) ∧
    (wave30CountF1 forestK13 = 60 ∧ wave30CountZ0 forestK13 = 48 ∧ wave30CountF2 forestK13 = 108 ∧
     sysRank (subAb forestK13) = 276 ∧ sysRank (subF1F2 forestK13) = 363 ∧ sysRank (subAll forestK13) = 366 ∧
     sysRank (subAll forestK13) - sysRank (subAb forestK13) = 90 ∧
     sysRank (subAll forestK13) - sysRank (subF1F2 forestK13) = 3) ∧
    (wave30CountF1 forestP3K2 = 52 ∧ wave30CountZ0 forestP3K2 = 56 ∧ wave30CountF2 forestP3K2 = 132 ∧
     sysRank (subAb forestP3K2) = 276 ∧ sysRank (subF1F2 forestP3K2) = 365 ∧ sysRank (subAll forestP3K2) = 366 ∧
     sysRank (subAll forestP3K2) - sysRank (subAb forestP3K2) = 90 ∧
     sysRank (subAll forestP3K2) - sysRank (subF1F2 forestP3K2) = 1) ∧
    (wave30CountF1 forest3K2 = 48 ∧ wave30CountZ0 forest3K2 = 60 ∧ wave30CountF2 forest3K2 = 156 ∧
     sysRank (subAb forest3K2) = 276 ∧ sysRank (subF1F2 forest3K2) = 366 ∧ sysRank (subAll forest3K2) = 366 ∧
     sysRank (subAll forest3K2) - sysRank (subAb forest3K2) = 90 ∧
     sysRank (subAll forest3K2) - sysRank (subF1F2 forest3K2) = 0) ∧
    (wave30CountF1 forestK13K2 = 68 ∧ wave30CountZ0 forestK13K2 = 68 ∧ wave30CountF2 forestK13K2 = 148 ∧
     sysRank (subAb forestK13K2) = 277 ∧ sysRank (subF1F2 forestK13K2) = 388 ∧ sysRank (subAll forestK13K2) = 391 ∧
     sysRank (subAll forestK13K2) - sysRank (subAb forestK13K2) = 114 ∧
     sysRank (subAll forestK13K2) - sysRank (subF1F2 forestK13K2) = 3) ∧
    (wave30CountF1 forest2P3 = 64 ∧ wave30CountZ0 forest2P3 = 72 ∧ wave30CountF2 forest2P3 = 148 ∧
     sysRank (subAb forest2P3) = 277 ∧ sysRank (subF1F2 forest2P3) = 389 ∧ sysRank (subAll forest2P3) = 391 ∧
     sysRank (subAll forest2P3) - sysRank (subAb forest2P3) = 114 ∧
     sysRank (subAll forest2P3) - sysRank (subF1F2 forest2P3) = 2) ∧
    (wave30CountF1 forestK13P3 = 76 ∧ wave30CountZ0 forestK13P3 = 84 ∧ wave30CountF2 forestK13P3 = 160 ∧
     sysRank (subAb forestK13P3) = 278 ∧ sysRank (subF1F2 forestK13P3) = 409 ∧ sysRank (subAll forestK13P3) = 413 ∧
     sysRank (subAll forestK13P3) - sysRank (subAb forestK13P3) = 135 ∧
     sysRank (subAll forestK13P3) - sysRank (subF1F2 forestK13P3) = 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wave30_forest_row forestK2 1 20 20 60 274 307 307 33 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact wave30_forest_row forestP3 2 40 36 86 275 337 338 63 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact wave30_forest_row forest2K2 2 36 40 112 275 338 338 63 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact wave30_forest_row forestK13 3 60 48 108 276 363 366 90 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact wave30_forest_row forestP3K2 3 52 56 132 276 365 366 90 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact wave30_forest_row forest3K2 3 48 60 156 276 366 366 90 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact wave30_forest_row forestK13K2 4 68 68 148 277 388 391 114 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact wave30_forest_row forest2P3 4 64 72 148 277 389 391 114 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact wave30_forest_row forestK13P3 5 76 84 160 278 409 413 135 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)

end Wave30NineForests

end Graphs.Conway99
