import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Graphs.Conway99.L23Class3B

/-!
# `C99G 1` Gauged Class-`3B` Holonomy Dichotomy & `Aut(H, H_w, A_TI)` Gauge-Action Soundness

Building on `Graphs.Conway99.L23Class3B` (`q2TriGraph`, `P3Case1Frame`, `class3B_iff_q2_triangle`,
`q2_triangle_x_row_sum_eq_one`), this module formalizes the mathematical soundness of the `C99G 1`
gauged Class-`3B` symmetry-reduction framework (used to certify `H#121 X#0` and `H#122 X#0`):

1. **Exact `27`-State Holonomy Dichotomy on `Fin 9` (`3p + r`, `p ∈ Fin 3, r ∈ ZMod 3`)**
   (`q2TriGraph9`, `q2TriGraph9_iso_q2TriGraph`, `q2TriGraph9_nonholonomy_violates_lambda1`,
   `q2TriGraph9_holonomy_dichotomy`, `q2TriGraph9_holonomy_counts`):
   among all `3³ = 27` missing-shift triples `(m₀₁, m₁₂, m₀₂) ∈ (ZMod 3)³`, the exact `9` triples
   with `m₀₁ + m₁₂ = m₀₂` satisfy `λ = 1` and yield `L₂(3)` (`rook3`), while all `18` triples
   with `m₀₁ + m₁₂ ≠ m₀₂` violate `λ = 1` (exhibiting an edge with `≥ 2` common neighbors).
2. **Coherent Gauge Action `F(x, r) = (σ x, conj * r + φ_I x)` and `mapShift`**
   (`mapShift`, `OrbitGauge`, `mapShift_antisymm`, `mapShift_preserves_holonomy_iff`,
   `mapShift_vertex_equiv`, `mapShift_id`, `mapShift_comp`, `orbitGauge_actEdge_and_triple_action`,
   `q2TriGraph9GaugeIso`, `holonomyZeroShiftMat_cocycle`):
   proves `mapShift conj φ m x y = conj * m + φ y - φ x` respects antisymmetry `m_yx = -m_xy`,
   preserves the holonomy-`0` cocycle `m₀₁ + m₁₂ = m₀₂`, and defines a genuine group action of
   `OrbitGauge α` on vertices, directed shifted edges, and gauged triples.
3. **Full `Aut(H, H_w, A_TI)` Group & Global `99`-Vertex Witness Transport**
   (`Case1AtiData`, `RealizesAtiData`, `AtiAutWitness`, `RealizesGaugedClass3B`,
   `exists_gaugedClass3B_of_q2_triangle`, `isConway99_of_iso`, `transportGraph_isConway99`,
   `transportFrame_realizesAtiData`, `transportFrame_realizesGaugedClass3B`,
   `transportFrame_realizesGaugedClass3B_perm`):
   proves every `(conj, π, φ_T, σ, φ_I)` satisfying the exact `check_ati_aut_witness` equations
   induces a `99`-vertex bijection transporting any valid Conway-99 `srg(99, 14, 1, 2)` realization
   of `(D, ((a, b, c), (m₀₁, m₁₂)))` to a valid Conway-99 realization of `(D, ((ra, rb, rc),
   (gm₀₁, gm₁₂)))` (both in direct order `(σ a, σ b, σ c)` and under arbitrary triple reindexing).
4. **End-to-End `W3G` & `C99G 1` Class-`3B` Elimination Soundness**
   (`w3g_unsat_soundness`, `c99g_coverage_eliminates_class3B`):
   discharges the `W3G` reduction axiom and proves that covering every sorted `X`-row-sum-`1` raw
   triple `× (ZMod 3)²` by `W3G` witnesses into UNSAT representatives eliminates all `g`-stabilized
   Class-`3B` induced `L₂(3)` subgraphs for `D`.
-/

open SimpleGraph

namespace Graphs.Conway99

section L23Class3BGauge

/-! ### Internal `Fin 3` / `ZMod 3` & Order-`3` Automorphism Helpers -/

/-- Canonical conversion `Fin 3 → ZMod 3`. -/
def ofFin3 (r : Fin 3) : ZMod 3 := (r.val : ZMod 3)

/-- Canonical conversion `ZMod 3 → Fin 3`. -/
def toFin3 (x : ZMod 3) : Fin 3 := ⟨x.val, ZMod.val_lt x⟩

private lemma toFin3_ofFin3 (r : Fin 3) : toFin3 (ofFin3 r) = r := by
  fin_cases r <;> decide

private lemma ofFin3_toFin3 (x : ZMod 3) : ofFin3 (toFin3 x) = x :=
  ZMod.natCast_zmod_val x

private lemma ofFin3_add (a b : Fin 3) : ofFin3 (a + b) = ofFin3 a + ofFin3 b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma toFin3_add (a b : ZMod 3) : toFin3 (a + b) = toFin3 a + toFin3 b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma toFin3_inj {a b : ZMod 3} (h : toFin3 a = toFin3 b) : a = b := by
  rw [← ofFin3_toFin3 a, ← ofFin3_toFin3 b, h]

private lemma ofFin3_inj {a b : Fin 3} (h : ofFin3 a = ofFin3 b) : a = b := by
  rw [← toFin3_ofFin3 a, ← toFin3_ofFin3 b, h]

private lemma ofFin3_zero : ofFin3 0 = 0 := rfl
private lemma ofFin3_one : ofFin3 1 = 1 := rfl

private lemma zmod3_unit_eq_one_or_neg_one (conj : (ZMod 3)ˣ) :
    (conj : ZMod 3) = 1 ∨ (conj : ZMod 3) = -1 := by
  have hne : (conj : ZMod 3) ≠ 0 := Units.ne_zero conj
  have hval : (conj : ZMod 3) = 0 ∨ (conj : ZMod 3) = 1 ∨ (conj : ZMod 3) = 2 := by
    fin_cases conj <;> decide
  rcases hval with h | h | h
  · exact absurd h hne
  · exact Or.inl h
  · exact Or.inr (by rw [h]; decide)

/-- Every unit `conj ∈ (ZMod 3)ˣ` is an involution (`conj² = 1`). -/
lemma zmod3_unit_sq (conj : (ZMod 3)ˣ) : (conj : ZMod 3) * (conj : ZMod 3) = 1 := by
  rcases zmod3_unit_eq_one_or_neg_one conj with h | h <;> rw [h] <;> ring

private lemma g_pow_add' {V : Type*} {G : SimpleGraph V} {g : G ≃g G} (hg3 : g ^ 3 = 1)
    (a b : Fin 3) (v : V) :
    (g ^ a.val) ((g ^ b.val) v) = (g ^ (a + b).val) v := by
  have hmul : g ^ a.val * g ^ b.val = g ^ (a + b).val := by
    rw [← pow_add]
    have hq : a.val + b.val = 3 * ((a.val + b.val) / 3) + (a + b).val := by
      change a.val + b.val = 3 * ((a.val + b.val) / 3) + (a.val + b.val) % 3
      exact (Nat.div_add_mod _ 3).symm
    rw [hq, pow_add, pow_mul, hg3, one_pow, one_mul]
  exact congrArg (fun φ : G ≃g G => φ v) hmul

private lemma g_pow_eq' {V : Type*} {G : SimpleGraph V} {g : G ≃g G} (hg3 : g ^ 3 = 1)
    (a : Fin 3) (v : V) :
    g ((g ^ a.val) v) = (g ^ (a + 1).val) v := by
  have := g_pow_add' hg3 1 a v
  simpa [add_comm] using this

/-! ### Section 1: Exact `27`-State Holonomy Dichotomy on `Fin 9` (`3p + r`) -/

/-- Explicit encoding `(p, r) ↦ 3p + r` between `Fin 3 × ZMod 3` and `Fin 9`, matching the
`3 * p + r` vertex indexing of `c99_wave18_p3/checker/src/lib.rs`. -/
def v9Equiv : Fin 3 × ZMod 3 ≃ Fin 9 where
  toFun pr := ⟨3 * pr.1.val + pr.2.val, by
    have h1 := pr.1.isLt
    have h2 : pr.2.val < 3 := ZMod.val_lt pr.2
    omega⟩
  invFun u := (⟨u.val / 3, by omega⟩, ((u.val % 3 : ℕ) : ZMod 3))
  left_inv pr := by
    rcases pr with ⟨p, r⟩
    fin_cases p <;> fin_cases r <;> decide
  right_inv u := by
    fin_cases u <;> decide

/-- Explicit vertex constructor `v9 p r = 3p + r` in `Fin 9`. -/
abbrev v9 (p : Fin 3) (r : ZMod 3) : Fin 9 := v9Equiv (p, r)

/-- The `9`-vertex induced Class-`3B` `Q = 2` triangle graph on `Fin 9` (`u = 3p + r`, `p ∈ Fin 3`,
`r ∈ ZMod 3`) with missing shifts `(m₀₁, m₁₂, m₀₂) ∈ (ZMod 3)³`:
for distinct orbits `p < q`, `3p + r ~ 3q + s` iff `s ≠ r + m_{p,q}`. -/
def q2TriGraph9 (m₀₁ m₁₂ m₀₂ : ZMod 3) : SimpleGraph (Fin 9) where
  Adj u v :=
    let pr := v9Equiv.symm u
    let qs := v9Equiv.symm v
    (pr.1 = 0 ∧ qs.1 = 1 ∧ qs.2 ≠ pr.2 + m₀₁) ∨ (pr.1 = 1 ∧ qs.1 = 0 ∧ pr.2 ≠ qs.2 + m₀₁) ∨
    (pr.1 = 1 ∧ qs.1 = 2 ∧ qs.2 ≠ pr.2 + m₁₂) ∨ (pr.1 = 2 ∧ qs.1 = 1 ∧ pr.2 ≠ qs.2 + m₁₂) ∨
    (pr.1 = 0 ∧ qs.1 = 2 ∧ qs.2 ≠ pr.2 + m₀₂) ∨ (pr.1 = 2 ∧ qs.1 = 0 ∧ pr.2 ≠ qs.2 + m₀₂)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
      ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp_all⟩

instance (m₀₁ m₁₂ m₀₂ : ZMod 3) : DecidableRel (q2TriGraph9 m₀₁ m₁₂ m₀₂).Adj := fun u v =>
  inferInstanceAs (Decidable (
    let pr := v9Equiv.symm u
    let qs := v9Equiv.symm v
    (pr.1 = 0 ∧ qs.1 = 1 ∧ qs.2 ≠ pr.2 + m₀₁) ∨ (pr.1 = 1 ∧ qs.1 = 0 ∧ pr.2 ≠ qs.2 + m₀₁) ∨
    (pr.1 = 1 ∧ qs.1 = 2 ∧ qs.2 ≠ pr.2 + m₁₂) ∨ (pr.1 = 2 ∧ qs.1 = 1 ∧ pr.2 ≠ qs.2 + m₁₂) ∨
    (pr.1 = 0 ∧ qs.1 = 2 ∧ qs.2 ≠ pr.2 + m₀₂) ∨ (pr.1 = 2 ∧ qs.1 = 0 ∧ pr.2 ≠ qs.2 + m₀₂)))

/-- The SRG `λ = 1` condition: every adjacent pair has exactly `1` common neighbor. -/
def SatisfiesLambdaOne {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  ∀ u v : W, H.Adj u v → (H.neighborFinset u ∩ H.neighborFinset v).card = 1

instance {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] : Decidable (SatisfiesLambdaOne H) :=
  inferInstanceAs (Decidable (∀ u v : W, H.Adj u v →
    (H.neighborFinset u ∩ H.neighborFinset v).card = 1))

/-- Explicit graph isomorphism `q2TriGraph9 m₀₁ m₁₂ m₀₂ ≃g q2TriGraph (toFin3 m₀₁) (toFin3 m₁₂)
(toFin3 m₀₂)` via `3p + r`. -/
def q2TriGraph9_iso_q2TriGraph (m₀₁ m₁₂ m₀₂ : ZMod 3) :
    q2TriGraph9 m₀₁ m₁₂ m₀₂ ≃g q2TriGraph (toFin3 m₀₁) (toFin3 m₁₂) (toFin3 m₀₂) where
  toEquiv := v9Equiv.symm.trans
    (Equiv.prodCongr (Equiv.refl (Fin 3)) ⟨toFin3, ofFin3, ofFin3_toFin3, toFin3_ofFin3⟩)
  map_rel_iff' := by
    intro u v
    have hne : ∀ a b c : ZMod 3, toFin3 b ≠ toFin3 a + toFin3 c ↔ b ≠ a + c := fun a b c => by
      rw [← toFin3_add]
      exact ⟨fun h he => h (congrArg toFin3 he), fun h he => h (toFin3_inj he)⟩
    change (q2TriGraph (toFin3 m₀₁) (toFin3 m₁₂) (toFin3 m₀₂)).Adj
        ((v9Equiv.symm u).1, toFin3 (v9Equiv.symm u).2)
        ((v9Equiv.symm v).1, toFin3 (v9Equiv.symm v).2) ↔
      (q2TriGraph9 m₀₁ m₁₂ m₀₂).Adj u v
    simp only [q2TriGraph, q2TriGraph9, hne]

private lemma q2TriGraph9_adj_v9 (m₀₁ m₁₂ m₀₂ : ZMod 3) (p q : Fin 3) (r s : ZMod 3) :
    (q2TriGraph9 m₀₁ m₁₂ m₀₂).Adj (v9 p r) (v9 q s) ↔
      (p = 0 ∧ q = 1 ∧ s ≠ r + m₀₁) ∨ (p = 1 ∧ q = 0 ∧ r ≠ s + m₀₁) ∨
      (p = 1 ∧ q = 2 ∧ s ≠ r + m₁₂) ∨ (p = 2 ∧ q = 1 ∧ r ≠ s + m₁₂) ∨
      (p = 0 ∧ q = 2 ∧ s ≠ r + m₀₂) ∨ (p = 2 ∧ q = 0 ∧ r ≠ s + m₀₂) := by
  simp only [q2TriGraph9, v9, Equiv.symm_apply_apply]

/-- For every non-holonomy-`0` triple `(m₀₁, m₁₂, m₀₂) ∈ (ZMod 3)³` (`m₀₁ + m₁₂ ≠ m₀₂`), the
`9`-vertex graph `q2TriGraph9 m₀₁ m₁₂ m₀₂` violates `λ = 1` by exhibiting an edge with `≥ 2`
common neighbors. -/
theorem q2TriGraph9_nonholonomy_violates_lambda1 {m₀₁ m₁₂ m₀₂ : ZMod 3}
    (hne : m₀₁ + m₁₂ ≠ m₀₂) :
    ∃ u v : Fin 9, (q2TriGraph9 m₀₁ m₁₂ m₀₂).Adj u v ∧
      2 ≤ ((q2TriGraph9 m₀₁ m₁₂ m₀₂).neighborFinset u ∩
        (q2TriGraph9 m₀₁ m₁₂ m₀₂).neighborFinset v).card := by
  have hneF : toFin3 m₀₁ + toFin3 m₁₂ ≠ toFin3 m₀₂ := by
    rw [← toFin3_add]
    intro h
    exact hne (toFin3_inj h)
  obtain ⟨p, q, w₁, w₂, hwne, hpq, hpw₁, hqw₁, hpw₂, hqw₂⟩ := q2TriGraph_violates_lambda1 hneF
  let e := (q2TriGraph9_iso_q2TriGraph m₀₁ m₁₂ m₀₂).symm
  refine ⟨e p, e q, e.map_rel_iff.mpr hpq, ?_⟩
  have hsub : ({e w₁, e w₂} : Finset (Fin 9)) ⊆
      (q2TriGraph9 m₀₁ m₁₂ m₀₂).neighborFinset (e p) ∩
        (q2TriGraph9 m₀₁ m₁₂ m₀₂).neighborFinset (e q) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (e.map_rel_iff.mpr hpw₁),
         (SimpleGraph.mem_neighborFinset _ _ _).mpr (e.map_rel_iff.mpr hqw₁)⟩
    · exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (e.map_rel_iff.mpr hpw₂),
         (SimpleGraph.mem_neighborFinset _ _ _).mpr (e.map_rel_iff.mpr hqw₂)⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair (e.injective.ne hwne)] at hle
  exact hle

/-- **Exact `27`-State Holonomy Dichotomy on `Fin 9`:**
For every `(m₀₁, m₁₂, m₀₂) ∈ (ZMod 3)³`, the following are all equivalent:
1. `q2TriGraph9 m₀₁ m₁₂ m₀₂ ≃g rook3` (it is a valid `L₂(3)`),
2. `SatisfiesLambdaOne (q2TriGraph9 m₀₁ m₁₂ m₀₂)` (`λ = 1` holds on all `9` vertices `3p + r`),
3. `IsInducedL23 (q2TriGraph9 m₀₁ m₁₂ m₀₂) Finset.univ`,
4. `m₀₁ + m₁₂ = m₀₂` (holonomy `0` in `ZMod 3`). -/
theorem q2TriGraph9_holonomy_dichotomy (m₀₁ m₁₂ m₀₂ : ZMod 3) :
    (Nonempty (q2TriGraph9 m₀₁ m₁₂ m₀₂ ≃g rook3) ↔ m₀₁ + m₁₂ = m₀₂) ∧
    (SatisfiesLambdaOne (q2TriGraph9 m₀₁ m₁₂ m₀₂) ↔ m₀₁ + m₁₂ = m₀₂) ∧
    (IsInducedL23 (q2TriGraph9 m₀₁ m₁₂ m₀₂) Finset.univ ↔ m₀₁ + m₁₂ = m₀₂) := by
  have hhol_iff : toFin3 m₀₁ + toFin3 m₁₂ = toFin3 m₀₂ ↔ m₀₁ + m₁₂ = m₀₂ := by
    rw [← toFin3_add]
    exact ⟨toFin3_inj, congrArg toFin3⟩
  have hiso : Nonempty (q2TriGraph9 m₀₁ m₁₂ m₀₂ ≃g rook3) ↔ m₀₁ + m₁₂ = m₀₂ := by
    rw [← hhol_iff, ← q2TriGraph_iso_l23_iff (toFin3 m₀₁) (toFin3 m₁₂) (toFin3 m₀₂)]
    exact ⟨fun ⟨e⟩ => ⟨(q2TriGraph9_iso_q2TriGraph m₀₁ m₁₂ m₀₂).symm.trans e⟩,
      fun ⟨e⟩ => ⟨(q2TriGraph9_iso_q2TriGraph m₀₁ m₁₂ m₀₂).trans e⟩⟩
  have hind_univ : ∀ H : SimpleGraph (Fin 9), [DecidableRel H.Adj] →
      IsInducedL23 H Finset.univ ↔ Nonempty (H ≃g rook3) := by
    intro H _
    rw [isInducedL23_iff_iso_rook3]
    let eUniv : H.induce ((Finset.univ : Finset (Fin 9)) : Set (Fin 9)) ≃g H :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, Finset.mem_univ x⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact ⟨fun ⟨e⟩ => ⟨eUniv.symm.trans e⟩, fun ⟨e⟩ => ⟨eUniv.trans e⟩⟩
  have hlam : SatisfiesLambdaOne (q2TriGraph9 m₀₁ m₁₂ m₀₂) ↔ m₀₁ + m₁₂ = m₀₂ := by
    constructor
    · intro h1
      by_contra hne
      obtain ⟨u, v, huv, h2⟩ := q2TriGraph9_nonholonomy_violates_lambda1 hne
      have hEq := h1 u v huv
      omega
    · intro hhol
      have hL23 : IsInducedL23 (q2TriGraph9 m₀₁ m₁₂ m₀₂) Finset.univ :=
        (hind_univ _).mpr (hiso.mpr hhol)
      intro u v huv
      have h := hL23.adj_common u (Finset.mem_univ u) v (Finset.mem_univ v) huv
      simpa using h
  refine ⟨hiso, hlam, ?_⟩
  rw [hind_univ, hiso]

/-- **Exact `9 / 27` vs. `18 / 27` Holonomy Cardinality Counts:**
Among all `27` triples `(m₀₁, m₁₂, m₀₂) ∈ (ZMod 3)³`, the subset satisfying `λ = 1` equals the
holonomy-`0` locus `{ m₀₁ + m₁₂ = m₀₂ }` and has cardinality `9`, while the `λ = 1`-violating
complement has cardinality `18`. -/
theorem q2TriGraph9_holonomy_counts :
    Fintype.card (ZMod 3 × ZMod 3 × ZMod 3) = 27 ∧
    (Finset.univ.filter fun m : ZMod 3 × ZMod 3 × ZMod 3 =>
      SatisfiesLambdaOne (q2TriGraph9 m.1 m.2.1 m.2.2)) =
      (Finset.univ.filter fun m : ZMod 3 × ZMod 3 × ZMod 3 => m.1 + m.2.1 = m.2.2) ∧
    (Finset.univ.filter fun m : ZMod 3 × ZMod 3 × ZMod 3 =>
      SatisfiesLambdaOne (q2TriGraph9 m.1 m.2.1 m.2.2)).card = 9 ∧
    (Finset.univ.filter fun m : ZMod 3 × ZMod 3 × ZMod 3 =>
      ¬ SatisfiesLambdaOne (q2TriGraph9 m.1 m.2.1 m.2.2)).card = 18 := by
  have heq :
      (Finset.univ.filter fun m : ZMod 3 × ZMod 3 × ZMod 3 =>
        SatisfiesLambdaOne (q2TriGraph9 m.1 m.2.1 m.2.2)) =
      (Finset.univ.filter fun m : ZMod 3 × ZMod 3 × ZMod 3 => m.1 + m.2.1 = m.2.2) := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (q2TriGraph9_holonomy_dichotomy a b c).2.1
  have hneq :
      (Finset.univ.filter fun m : ZMod 3 × ZMod 3 × ZMod 3 =>
        ¬ SatisfiesLambdaOne (q2TriGraph9 m.1 m.2.1 m.2.2)) =
      (Finset.univ.filter fun m : ZMod 3 × ZMod 3 × ZMod 3 => m.1 + m.2.1 ≠ m.2.2) := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_congr (q2TriGraph9_holonomy_dichotomy a b c).2.1
  refine ⟨by decide, heq, ?_, ?_⟩
  · rw [heq]; decide
  · rw [hneq]; decide

/-! ### Section 2: Coherent Gauge Action `F(x, r) = (σ x, conj * r + φ x)` & `mapShift` -/

/-- Gauge transport of a directed `ZMod 3` shift `m` on `(x, y)` under
`F(z, r) = (σ z, conj * r + φ z)`:
`r'_y - r'_x = conj * (r_y - r_x) + φ y - φ x`. -/
def mapShift {α : Type*} (conj : (ZMod 3)ˣ) (φ : α → ZMod 3) (m : ZMod 3) (x y : α) : ZMod 3 :=
  (conj : ZMod 3) * m + φ y - φ x

/-- `mapShift` is strictly compatible with shift antisymmetry `m_yx = -m_xy`. -/
theorem mapShift_antisymm {α : Type*} (conj : (ZMod 3)ˣ) (φ : α → ZMod 3) (m : ZMod 3) (x y : α) :
    mapShift conj φ (-m) y x = - mapShift conj φ m x y := by
  unfold mapShift
  ring

/-- `mapShift` scales the holonomy defect `(m₀₁ + m₁₂) - m₀₂` by the unit `conj ∈ (ZMod 3)ˣ`. -/
theorem mapShift_holonomy_defect {α : Type*} (conj : (ZMod 3)ˣ) (φ : α → ZMod 3)
    (m₀₁ m₁₂ m₀₂ : ZMod 3) (a b c : α) :
    (mapShift conj φ m₀₁ a b + mapShift conj φ m₁₂ b c) - mapShift conj φ m₀₂ a c =
      (conj : ZMod 3) * ((m₀₁ + m₁₂) - m₀₂) := by
  unfold mapShift
  ring

/-- `mapShift` preserves the holonomy-`0` cocycle `m₀₁ + m₁₂ = m₀₂` (if and only if). -/
theorem mapShift_preserves_holonomy_iff {α : Type*} (conj : (ZMod 3)ˣ) (φ : α → ZMod 3)
    (m₀₁ m₁₂ m₀₂ : ZMod 3) (a b c : α) :
    mapShift conj φ m₀₁ a b + mapShift conj φ m₁₂ b c = mapShift conj φ m₀₂ a c ↔
      m₀₁ + m₁₂ = m₀₂ := by
  constructor
  · intro h
    have hdef := mapShift_holonomy_defect conj φ m₀₁ m₁₂ m₀₂ a b c
    rw [h, sub_self] at hdef
    have hmul : (conj : ZMod 3) * ((conj : ZMod 3) * (m₀₁ + m₁₂ - m₀₂)) = 0 := by
      rw [← hdef, mul_zero]
    rw [← mul_assoc, zmod3_unit_sq conj, one_mul] at hmul
    exact sub_eq_zero.mp hmul
  · intro h
    have hdef := mapShift_holonomy_defect conj φ m₀₁ m₁₂ m₀₂ a b c
    rw [h, sub_self, mul_zero] at hdef
    exact sub_eq_zero.mp hdef

/-- Vertex-level shift transport under `F(z, r) = (σ z, conj * r + φ z)`:
`r'_y - r'_x = mapShift conj φ m x y ↔ r_y - r_x = m`. -/
theorem mapShift_vertex_equiv {α : Type*} (conj : (ZMod 3)ˣ) (φ : α → ZMod 3)
    (m : ZMod 3) (x y : α) (r_x r_y : ZMod 3) :
    ((conj : ZMod 3) * r_y + φ y) - ((conj : ZMod 3) * r_x + φ x) = mapShift conj φ m x y ↔
      r_y - r_x = m := by
  unfold mapShift
  constructor
  · intro h
    have h1 : (conj : ZMod 3) * (r_y - r_x) = (conj : ZMod 3) * m := by
      have : ((conj : ZMod 3) * r_y + φ y) - ((conj : ZMod 3) * r_x + φ x) - (φ y - φ x) =
          (conj : ZMod 3) * m + φ y - φ x - (φ y - φ x) := congrArg (· - (φ y - φ x)) h
      linear_combination this
    have h2 : (conj : ZMod 3) * ((conj : ZMod 3) * (r_y - r_x)) =
        (conj : ZMod 3) * ((conj : ZMod 3) * m) := congrArg ((conj : ZMod 3) * ·) h1
    rw [← mul_assoc, ← mul_assoc, zmod3_unit_sq conj, one_mul, one_mul] at h2
    exact h2
  · intro h
    rw [← h]
    ring

/-- The orbit-gauge group `OrbitGauge α ≅ (ZMod 3)ˣ × (Perm α ⋉ (α → ZMod 3))` acting on
`α × ZMod 3` via `(x, r) ↦ (σ x, conj * r + φ x)`. -/
@[ext]
structure OrbitGauge (α : Type*) where
  conj : (ZMod 3)ˣ
  σ : Equiv.Perm α
  φ : α → ZMod 3

namespace OrbitGauge

variable {α : Type*}

instance : One (OrbitGauge α) where
  one := ⟨1, 1, 0⟩

instance : Mul (OrbitGauge α) where
  mul g₂ g₁ :=
    ⟨g₂.conj * g₁.conj, g₂.σ * g₁.σ, fun x => (g₂.conj : ZMod 3) * g₁.φ x + g₂.φ (g₁.σ x)⟩

instance : Inv (OrbitGauge α) where
  inv g := ⟨g.conj⁻¹, g.σ⁻¹, fun y => - ((g.conj⁻¹ : (ZMod 3)ˣ) : ZMod 3) * g.φ (g.σ⁻¹ y)⟩

instance : Group (OrbitGauge α) where
  mul_assoc a b c := by
    apply OrbitGauge.ext
    · exact mul_assoc a.conj b.conj c.conj
    · exact mul_assoc a.σ b.σ c.σ
    · funext x
      change ((a.conj * b.conj : (ZMod 3)ˣ) : ZMod 3) * c.φ x +
          ((a.conj : ZMod 3) * b.φ (c.σ x) + a.φ (b.σ (c.σ x))) =
        (a.conj : ZMod 3) * ((b.conj : ZMod 3) * c.φ x + b.φ (c.σ x)) + a.φ ((b.σ * c.σ) x)
      simp only [Units.val_mul, Equiv.Perm.coe_mul, Function.comp_apply]
      ring
  one_mul a := by
    apply OrbitGauge.ext
    · exact one_mul a.conj
    · exact one_mul a.σ
    · funext x
      change ((1 : (ZMod 3)ˣ) : ZMod 3) * a.φ x + (0 : α → ZMod 3) (a.σ x) = a.φ x
      simp
  mul_one a := by
    apply OrbitGauge.ext
    · exact mul_one a.conj
    · exact mul_one a.σ
    · funext x
      change (a.conj : ZMod 3) * (0 : α → ZMod 3) x + a.φ ((1 : Equiv.Perm α) x) = a.φ x
      simp
  inv_mul_cancel a := by
    apply OrbitGauge.ext
    · exact inv_mul_cancel a.conj
    · exact inv_mul_cancel a.σ
    · funext x
      change ((a.conj⁻¹ : (ZMod 3)ˣ) : ZMod 3) * a.φ x +
          (-((a.conj⁻¹ : (ZMod 3)ˣ) : ZMod 3) * a.φ (a.σ⁻¹ (a.σ x))) = 0
      simp

/-- Vertex action `(x, r) ↦ (σ x, conj * r + φ x)` of `OrbitGauge α` on `α × ZMod 3`. -/
def actVertex (g : OrbitGauge α) (p : α × ZMod 3) : α × ZMod 3 :=
  (g.σ p.1, (g.conj : ZMod 3) * p.2 + g.φ p.1)

/-- Directed shifted-edge action `((x, y), m) ↦ ((σ x, σ y), mapShift conj φ m x y)`. -/
def actEdge (g : OrbitGauge α) (e : (α × α) × ZMod 3) : (α × α) × ZMod 3 :=
  ((g.σ e.1.1, g.σ e.1.2), mapShift g.conj g.φ e.2 e.1.1 e.1.2)

/-- Gauged holonomy-`0` triple action `((a, b, c), (m₀₁, m₁₂)) ↦ ((σ a, σ b, σ c),
(mapShift conj φ m₀₁ a b, mapShift conj φ m₁₂ b c))`. -/
def actGaugedTriple (g : OrbitGauge α) (t : (α × α × α) × (ZMod 3 × ZMod 3)) :
    (α × α × α) × (ZMod 3 × ZMod 3) :=
  ((g.σ t.1.1, g.σ t.1.2.1, g.σ t.1.2.2),
    (mapShift g.conj g.φ t.2.1 t.1.1 t.1.2.1, mapShift g.conj g.φ t.2.2 t.1.2.1 t.1.2.2))

end OrbitGauge

/-- Identity law for `mapShift`: the identity gauge `(1, 0)` fixes every shift. -/
theorem mapShift_id {α : Type*} (m : ZMod 3) (x y : α) :
    mapShift (1 : (ZMod 3)ˣ) (0 : α → ZMod 3) m x y = m := by
  simp [mapShift]

/-- Composition law for `mapShift`: sequential application of two orbit gauges equals applying
their group product `g₂ * g₁`. -/
theorem mapShift_comp {α : Type*} (g₂ g₁ : OrbitGauge α) (m : ZMod 3) (x y : α) :
    mapShift g₂.conj g₂.φ (mapShift g₁.conj g₁.φ m x y) (g₁.σ x) (g₁.σ y) =
      mapShift (g₂ * g₁).conj (g₂ * g₁).φ m x y := by
  change (g₂.conj : ZMod 3) * ((g₁.conj : ZMod 3) * m + g₁.φ y - g₁.φ x) +
      g₂.φ (g₁.σ y) - g₂.φ (g₁.σ x) =
    ((g₂.conj * g₁.conj : (ZMod 3)ˣ) : ZMod 3) * m +
      ((g₂.conj : ZMod 3) * g₁.φ y + g₂.φ (g₁.σ y)) -
      ((g₂.conj : ZMod 3) * g₁.φ x + g₂.φ (g₁.σ x))
  simp only [Units.val_mul]
  ring

/-- `OrbitGauge.actVertex` is a genuine group action on `α × ZMod 3`. -/
theorem orbitGauge_actVertex_action {α : Type*} :
    (∀ p : α × ZMod 3, OrbitGauge.actVertex (1 : OrbitGauge α) p = p) ∧
    (∀ g₂ g₁ : OrbitGauge α, ∀ p : α × ZMod 3,
      OrbitGauge.actVertex g₂ (OrbitGauge.actVertex g₁ p) =
        OrbitGauge.actVertex (g₂ * g₁) p) := by
  constructor
  · rintro ⟨x, r⟩
    change ((1 : Equiv.Perm α) x, ((1 : (ZMod 3)ˣ) : ZMod 3) * r + (0 : α → ZMod 3) x) = (x, r)
    simp
  · intro g₂ g₁ ⟨x, r⟩
    apply Prod.ext
    · rfl
    · change (g₂.conj : ZMod 3) * ((g₁.conj : ZMod 3) * r + g₁.φ x) + g₂.φ (g₁.σ x) =
        ((g₂.conj * g₁.conj : (ZMod 3)ˣ) : ZMod 3) * r +
          ((g₂.conj : ZMod 3) * g₁.φ x + g₂.φ (g₁.σ x))
      simp only [Units.val_mul]
      ring

/-- `OrbitGauge.actEdge` and `OrbitGauge.actGaugedTriple` are genuine group actions (identity +
composition). -/
theorem orbitGauge_actEdge_and_triple_action {α : Type*} :
    (∀ e : (α × α) × ZMod 3, OrbitGauge.actEdge (1 : OrbitGauge α) e = e) ∧
    (∀ g₂ g₁ : OrbitGauge α, ∀ e : (α × α) × ZMod 3,
      OrbitGauge.actEdge g₂ (OrbitGauge.actEdge g₁ e) = OrbitGauge.actEdge (g₂ * g₁) e) ∧
    (∀ t : (α × α × α) × (ZMod 3 × ZMod 3),
      OrbitGauge.actGaugedTriple (1 : OrbitGauge α) t = t) ∧
    (∀ g₂ g₁ : OrbitGauge α, ∀ t : (α × α × α) × (ZMod 3 × ZMod 3),
      OrbitGauge.actGaugedTriple g₂ (OrbitGauge.actGaugedTriple g₁ t) =
        OrbitGauge.actGaugedTriple (g₂ * g₁) t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨x, y⟩, m⟩
    change ((x, y), mapShift 1 0 m x y) = ((x, y), m)
    rw [mapShift_id]
  · intro g₂ g₁ ⟨⟨x, y⟩, m⟩
    apply Prod.ext
    · rfl
    · exact mapShift_comp g₂ g₁ m x y
  · rintro ⟨⟨a, b, c⟩, ⟨m₀₁, m₁₂⟩⟩
    change ((a, b, c), (mapShift 1 0 m₀₁ a b, mapShift 1 0 m₁₂ b c)) = ((a, b, c), (m₀₁, m₁₂))
    rw [mapShift_id, mapShift_id]
  · intro g₂ g₁ ⟨⟨a, b, c⟩, ⟨m₀₁, m₁₂⟩⟩
    apply Prod.ext
    · rfl
    · exact Prod.ext (mapShift_comp g₂ g₁ m₀₁ a b) (mapShift_comp g₂ g₁ m₁₂ b c)

/-- **9-Vertex Gauge Equivariance:** For any `conj ∈ (ZMod 3)ˣ`, `φ : Fin 3 → ZMod 3`, and
missing-shift triple `(m₀₁, m₁₂, m₀₂) ∈ (ZMod 3)³`, the vertex bijection
`v9 p r ↦ v9 p (conj * r + φ p)` is a graph isomorphism transporting `q2TriGraph9 m₀₁ m₁₂ m₀₂`
to `q2TriGraph9 (mapShift conj φ m₀₁ 0 1) (mapShift conj φ m₁₂ 1 2) (mapShift conj φ m₀₂ 0 2)`. -/
def q2TriGraph9GaugeIso (conj : (ZMod 3)ˣ) (φ : Fin 3 → ZMod 3) (m₀₁ m₁₂ m₀₂ : ZMod 3) :
    q2TriGraph9 m₀₁ m₁₂ m₀₂ ≃g
      q2TriGraph9 (mapShift conj φ m₀₁ 0 1) (mapShift conj φ m₁₂ 1 2) (mapShift conj φ m₀₂ 0 2) :=
  let eCoord : Fin 3 × ZMod 3 ≃ Fin 3 × ZMod 3 :=
    { toFun := fun pr => (pr.1, (conj : ZMod 3) * pr.2 + φ pr.1)
      invFun := fun pr => (pr.1, (conj : ZMod 3) * (pr.2 - φ pr.1))
      left_inv := fun ⟨p, r⟩ => by
        dsimp only
        refine Prod.ext rfl ?_
        calc
          (conj : ZMod 3) * ((conj : ZMod 3) * r + φ p - φ p)
              = ((conj : ZMod 3) * (conj : ZMod 3)) * r := by ring
          _ = r := by rw [zmod3_unit_sq conj, one_mul]
      right_inv := fun ⟨p, r⟩ => by
        dsimp only
        refine Prod.ext rfl ?_
        calc
          (conj : ZMod 3) * ((conj : ZMod 3) * (r - φ p)) + φ p
              = ((conj : ZMod 3) * (conj : ZMod 3)) * (r - φ p) + φ p := by ring
          _ = r := by rw [zmod3_unit_sq conj, one_mul]; ring }
  { toEquiv := v9Equiv.symm.trans (eCoord.trans v9Equiv)
    map_rel_iff' := by
      intro u v
      have hne_iff : ∀ (x y : Fin 3) (r s m : ZMod 3),
          ((conj : ZMod 3) * s + φ y ≠ ((conj : ZMod 3) * r + φ x) + mapShift conj φ m x y) ↔
            s ≠ r + m := fun x y r s m => by
        have h := mapShift_vertex_equiv conj φ m x y r s
        constructor <;> intro hne heq <;> apply hne
        · have hs : s - r = m := by rw [heq]; ring
          have := h.mpr hs
          linear_combination this
        · have hs : ((conj : ZMod 3) * s + φ y) - ((conj : ZMod 3) * r + φ x) =
              mapShift conj φ m x y := by rw [heq]; ring
          have := h.mp hs
          linear_combination this
      obtain ⟨⟨p, r⟩, rfl⟩ := v9Equiv.surjective u
      obtain ⟨⟨q, s⟩, rfl⟩ := v9Equiv.surjective v
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      dsimp only [eCoord]
      rw [q2TriGraph9_adj_v9, q2TriGraph9_adj_v9]
      match p, q with
      | 0, 0 | 1, 1 | 2, 2 => simp
      | 0, 1 => simpa using hne_iff 0 1 r s m₀₁
      | 1, 0 => simpa using hne_iff 0 1 s r m₀₁
      | 1, 2 => simpa using hne_iff 1 2 r s m₁₂
      | 2, 1 => simpa using hne_iff 1 2 s r m₁₂
      | 0, 2 => simpa using hne_iff 0 2 r s m₀₂
      | 2, 0 => simpa using hne_iff 0 2 s r m₀₂ }

/-- Antisymmetric `3 × 3` missing-shift matrix `ms` associated with a holonomy-`0` gauge
`(m₀₁, m₁₂)` (`m₀₂ = m₀₁ + m₁₂`), matching `c99_wave18_p3/checker/src/lib.rs:4323`. -/
def holonomyZeroShiftMat (m₀₁ m₁₂ : ZMod 3) : Fin 3 → Fin 3 → ZMod 3
  | 0, 0 => 0
  | 0, 1 => m₀₁
  | 0, 2 => m₀₁ + m₁₂
  | 1, 0 => -m₀₁
  | 1, 1 => 0
  | 1, 2 => m₁₂
  | 2, 0 => -(m₀₁ + m₁₂)
  | 2, 1 => -m₁₂
  | 2, 2 => 0

/-- Antisymmetry and full `3`-index cocycle property of `holonomyZeroShiftMat`. -/
theorem holonomyZeroShiftMat_cocycle (m₀₁ m₁₂ : ZMod 3) :
    (∀ i j : Fin 3, holonomyZeroShiftMat m₀₁ m₁₂ j i = - holonomyZeroShiftMat m₀₁ m₁₂ i j) ∧
    (∀ i j k : Fin 3,
      holonomyZeroShiftMat m₀₁ m₁₂ i j + holonomyZeroShiftMat m₀₁ m₁₂ j k =
        holonomyZeroShiftMat m₀₁ m₁₂ i k) := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> simp [holonomyZeroShiftMat]
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [holonomyZeroShiftMat]

/-! ### Section 3: Full `Aut(H, H_w, A_TI)` Group & Global `99`-Vertex Transport -/

/-- The `(H, H_w, A_TI)` orbit-shift specification of a `p = 3` Case-1 Conway-99 instance:
- `hMat`: symmetric, irreflexive `6 × 6` adjacency matrix of `H_6`,
- `sMat`: `T × T` edge shifts (`sMat v u = -sMat u v` on `H_6`-edges),
- `atiShift`: `T × I` edge shifts (`none` where `X[t, j] = 0`, `some s` where `X[t, j] = 1`). -/
structure Case1AtiData where
  hMat : Fin 6 → Fin 6 → Bool
  sMat : Fin 6 → Fin 6 → ZMod 3
  atiShift : Fin 6 → Fin 27 → Option (ZMod 3)
  hMat_symm : ∀ u v : Fin 6, hMat u v = hMat v u
  hMat_irrefl : ∀ u : Fin 6, hMat u u = false
  sMat_antisymm : ∀ u v : Fin 6, hMat u v = true → sMat v u = - sMat u v

/-- A `P3Case1Frame G g` realizes `D : Case1AtiData` when:
1. For distinct `T`-orbits `u ≠ v`, `tVert u r_u ~ tVert v r_v` iff
   `D.hMat u v = true ∧ ofFin3 r_v - ofFin3 r_u = D.sMat u v`.
2. For every `T`-orbit `t` and `I`-orbit `j`, `tVert t r_t ~ iVert j r_j` iff
   `D.atiShift t j = some (ofFin3 r_j - ofFin3 r_t)`. -/
structure RealizesAtiData {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (D : Case1AtiData) : Prop where
  tt_adj : ∀ u v : Fin 6, u ≠ v → ∀ r_u r_v : Fin 3,
    G.Adj (F.tVert u r_u) (F.tVert v r_v) ↔
      D.hMat u v = true ∧ ofFin3 r_v - ofFin3 r_u = D.sMat u v
  ti_adj : ∀ t : Fin 6, ∀ j : Fin 27, ∀ r_t r_j : Fin 3,
    G.Adj (F.tVert t r_t) (F.iVert j r_j) ↔
      D.atiShift t j = some (ofFin3 r_j - ofFin3 r_t)

/-- An explicit element `(conj, π, φT, σ, φI) ∈ Aut(H, H_w, A_TI)` satisfying the exact equations
of `check_ati_aut_witness` (`c99_wave18_p3/checker/src/lib.rs:3750-3790`).
Its global `99`-vertex action is:
- `F(tVert (π t) r) = tVert t (toFin3 (conj * ofFin3 r - φT t))` on `T`-orbits,
- `F(iVert j r) = iVert (σ j) (toFin3 (conj * ofFin3 r + φI j))` on `I`-orbits. -/
@[ext]
structure AtiAutWitness (D : Case1AtiData) where
  conj : (ZMod 3)ˣ
  π : Equiv.Perm (Fin 6)
  φT : Fin 6 → ZMod 3
  σ : Equiv.Perm (Fin 27)
  φI : Fin 27 → ZMod 3
  preserves_h : ∀ u v : Fin 6, D.hMat (π u) (π v) = D.hMat u v
  preserves_s : ∀ u v : Fin 6, D.hMat u v = true →
    (conj : ZMod 3) * D.sMat (π u) (π v) + φT u - φT v = D.sMat u v
  preserves_ati : ∀ (t : Fin 6) (j : Fin 27),
    D.atiShift t (σ j) = (D.atiShift (π t) j).map (fun s => (conj : ZMod 3) * s + φT t + φI j)

/-- Upper-triangular verification sufficiency (`u < v`, matching the Rust loop `for v in (u+1)..6`
in `check_ati_aut_witness`): checking `preserves_h` and `preserves_s` for `u < v` implies all
`(u, v) : Fin 6 × Fin 6`. -/
lemma atiAutWitness_upper_tri_suffices (D : Case1AtiData) (conj : (ZMod 3)ˣ)
    (π : Equiv.Perm (Fin 6)) (φT : Fin 6 → ZMod 3)
    (hh : ∀ u v : Fin 6, u < v → D.hMat (π u) (π v) = D.hMat u v)
    (hs : ∀ u v : Fin 6, u < v → D.hMat u v = true →
      (conj : ZMod 3) * D.sMat (π u) (π v) + φT u - φT v = D.sMat u v) :
    (∀ u v : Fin 6, D.hMat (π u) (π v) = D.hMat u v) ∧
    (∀ u v : Fin 6, D.hMat u v = true →
      (conj : ZMod 3) * D.sMat (π u) (π v) + φT u - φT v = D.sMat u v) := by
  have hh_all : ∀ u v : Fin 6, D.hMat (π u) (π v) = D.hMat u v := by
    intro u v
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact hh u v hlt
    · rw [D.hMat_irrefl, D.hMat_irrefl]
    · rw [D.hMat_symm (π u) (π v), D.hMat_symm u v]
      exact hh v u hgt
  refine ⟨hh_all, fun u v huv => ?_⟩
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact hs u v hlt huv
  · rw [D.hMat_irrefl] at huv; cases huv
  · have hvu : D.hMat v u = true := by rw [D.hMat_symm]; exact huv
    have hpvu : D.hMat (π v) (π u) = true := by rw [hh_all]; exact hvu
    have h1 := hs v u hgt hvu
    rw [D.sMat_antisymm (π v) (π u) hpvu, D.sMat_antisymm v u hvu]
    linear_combination -h1

namespace AtiAutWitness

variable {D : Case1AtiData}

/-- Restriction of an `Aut(H, H_w, A_TI)` witness to its `I`-orbit gauge `(conj, σ, φI)`. -/
def toIGauge (w : AtiAutWitness D) : OrbitGauge (Fin 27) :=
  ⟨w.conj, w.σ, w.φI⟩

instance : One (AtiAutWitness D) where
  one :=
    { conj := 1
      π := 1
      φT := 0
      σ := 1
      φI := 0
      preserves_h := fun _ _ => rfl
      preserves_s := fun _ _ _ => by simp
      preserves_ati := fun t j => by
        change D.atiShift t j = (D.atiShift t j).map
          (fun s => ((1 : (ZMod 3)ˣ) : ZMod 3) * s + (0 : Fin 6 → ZMod 3) t + (0 : Fin 27 → ZMod 3) j)
        cases D.atiShift t j <;> simp }

instance : Mul (AtiAutWitness D) where
  mul w₂ w₁ :=
    { conj := w₂.conj * w₁.conj
      π := w₁.π * w₂.π
      φT := fun t => (w₂.conj : ZMod 3) * w₁.φT (w₂.π t) + w₂.φT t
      σ := w₂.σ * w₁.σ
      φI := fun j => (w₂.conj : ZMod 3) * w₁.φI j + w₂.φI (w₁.σ j)
      preserves_h := fun u v => by
        change D.hMat (w₁.π (w₂.π u)) (w₁.π (w₂.π v)) = D.hMat u v
        rw [w₁.preserves_h, w₂.preserves_h]
      preserves_s := fun u v huv => by
        have h2 : D.hMat (w₂.π u) (w₂.π v) = true := by rw [w₂.preserves_h]; exact huv
        have hs1 := w₁.preserves_s (w₂.π u) (w₂.π v) h2
        have hs2 := w₂.preserves_s u v huv
        change ((w₂.conj * w₁.conj : (ZMod 3)ˣ) : ZMod 3) *
            D.sMat (w₁.π (w₂.π u)) (w₁.π (w₂.π v)) +
            ((w₂.conj : ZMod 3) * w₁.φT (w₂.π u) + w₂.φT u) -
            ((w₂.conj : ZMod 3) * w₁.φT (w₂.π v) + w₂.φT v) = D.sMat u v
        simp only [Units.val_mul]
        linear_combination (w₂.conj : ZMod 3) * hs1 + hs2
      preserves_ati := fun t j => by
        change D.atiShift t (w₂.σ (w₁.σ j)) =
          (D.atiShift (w₁.π (w₂.π t)) j).map (fun s =>
            ((w₂.conj * w₁.conj : (ZMod 3)ˣ) : ZMod 3) * s +
              ((w₂.conj : ZMod 3) * w₁.φT (w₂.π t) + w₂.φT t) +
              ((w₂.conj : ZMod 3) * w₁.φI j + w₂.φI (w₁.σ j)))
        rw [w₂.preserves_ati t (w₁.σ j), w₁.preserves_ati (w₂.π t) j, Option.map_map]
        congr 1
        funext s
        simp only [Function.comp_apply, Units.val_mul]
        ring }

instance : Inv (AtiAutWitness D) where
  inv w :=
    { conj := w.conj⁻¹
      π := w.π⁻¹
      φT := fun t => - ((w.conj⁻¹ : (ZMod 3)ˣ) : ZMod 3) * w.φT (w.π⁻¹ t)
      σ := w.σ⁻¹
      φI := fun j => - ((w.conj⁻¹ : (ZMod 3)ˣ) : ZMod 3) * w.φI (w.σ⁻¹ j)
      preserves_h := fun u v => by
        have h := w.preserves_h (w.π⁻¹ u) (w.π⁻¹ v)
        simpa using h.symm
      preserves_s := fun u v huv => by
        have hp : D.hMat (w.π⁻¹ u) (w.π⁻¹ v) = true := by
          have h := w.preserves_h (w.π⁻¹ u) (w.π⁻¹ v)
          simpa [huv] using h.symm
        have hs := w.preserves_s (w.π⁻¹ u) (w.π⁻¹ v) hp
        have hpu : w.π (w.π⁻¹ u) = u := w.π.apply_symm_apply u
        have hpv : w.π (w.π⁻¹ v) = v := w.π.apply_symm_apply v
        rw [hpu, hpv] at hs
        have hmul : ((w.conj⁻¹ : (ZMod 3)ˣ) : ZMod 3) * (w.conj : ZMod 3) = 1 :=
          Units.inv_mul w.conj
        linear_combination -((w.conj⁻¹ : (ZMod 3)ˣ) : ZMod 3) * hs +
          D.sMat u v * hmul
      preserves_ati := fun t j => by
        have h := w.preserves_ati (w.π⁻¹ t) (w.σ⁻¹ j)
        have hpt : w.π (w.π⁻¹ t) = t := w.π.apply_symm_apply t
        have hqj : w.σ (w.σ⁻¹ j) = j := w.σ.apply_symm_apply j
        rw [hpt, hqj] at h
        rw [h, Option.map_map]
        have hmul : ((w.conj⁻¹ : (ZMod 3)ˣ) : ZMod 3) * (w.conj : ZMod 3) = 1 :=
          Units.inv_mul w.conj
        have hid :
            ((fun s => ((w.conj⁻¹ : (ZMod 3)ˣ) : ZMod 3) * s +
                -((w.conj⁻¹ : (ZMod 3)ˣ) : ZMod 3) * w.φT (w.π⁻¹ t) +
                -((w.conj⁻¹ : (ZMod 3)ˣ) : ZMod 3) * w.φI (w.σ⁻¹ j)) ∘
              fun s => (w.conj : ZMod 3) * s + w.φT (w.π⁻¹ t) + w.φI (w.σ⁻¹ j)) = id := by
          funext s
          simp only [Function.comp_apply, id_eq]
          linear_combination s * hmul
        change D.atiShift t (w.σ⁻¹ j) = Option.map _ (D.atiShift t (w.σ⁻¹ j))
        rw [hid, Option.map_id]
        rfl }

instance : Group (AtiAutWitness D) where
  mul_assoc a b c := by
    apply AtiAutWitness.ext
    · exact mul_assoc a.conj b.conj c.conj
    · exact (mul_assoc c.π b.π a.π).symm
    · funext x
      change ((a.conj * b.conj : (ZMod 3)ˣ) : ZMod 3) * c.φT ((b.π * a.π) x) +
          ((a.conj : ZMod 3) * b.φT (a.π x) + a.φT x) =
        (a.conj : ZMod 3) * ((b.conj : ZMod 3) * c.φT (b.π (a.π x)) + b.φT (a.π x)) + a.φT x
      simp only [Units.val_mul, Equiv.Perm.coe_mul, Function.comp_apply]
      ring
    · exact mul_assoc a.σ b.σ c.σ
    · funext x
      change ((a.conj * b.conj : (ZMod 3)ˣ) : ZMod 3) * c.φI x +
          ((a.conj : ZMod 3) * b.φI (c.σ x) + a.φI (b.σ (c.σ x))) =
        (a.conj : ZMod 3) * ((b.conj : ZMod 3) * c.φI x + b.φI (c.σ x)) + a.φI ((b.σ * c.σ) x)
      simp only [Units.val_mul, Equiv.Perm.coe_mul, Function.comp_apply]
      ring
  one_mul a := by
    apply AtiAutWitness.ext
    · exact one_mul a.conj
    · exact mul_one a.π
    · funext x
      change ((1 : (ZMod 3)ˣ) : ZMod 3) * a.φT ((1 : Equiv.Perm (Fin 6)) x) +
          (0 : Fin 6 → ZMod 3) x = a.φT x
      simp
    · exact one_mul a.σ
    · funext x
      change ((1 : (ZMod 3)ˣ) : ZMod 3) * a.φI x + (0 : Fin 27 → ZMod 3) (a.σ x) = a.φI x
      simp
  mul_one a := by
    apply AtiAutWitness.ext
    · exact mul_one a.conj
    · exact one_mul a.π
    · funext x
      change (a.conj : ZMod 3) * (0 : Fin 6 → ZMod 3) (a.π x) + a.φT x = a.φT x
      simp
    · exact mul_one a.σ
    · funext x
      change (a.conj : ZMod 3) * (0 : Fin 27 → ZMod 3) x + a.φI ((1 : Equiv.Perm (Fin 27)) x) =
          a.φI x
      simp
  inv_mul_cancel a := by
    apply AtiAutWitness.ext
    · exact inv_mul_cancel a.conj
    · exact mul_inv_cancel a.π
    · funext x
      change ((a.conj⁻¹ : (ZMod 3)ˣ) : ZMod 3) * a.φT (a.π⁻¹ x) +
          (-((a.conj⁻¹ : (ZMod 3)ˣ) : ZMod 3) * a.φT (a.π⁻¹ x)) = 0
      ring
    · exact inv_mul_cancel a.σ
    · funext x
      change ((a.conj⁻¹ : (ZMod 3)ˣ) : ZMod 3) * a.φI x +
          (-((a.conj⁻¹ : (ZMod 3)ˣ) : ZMod 3) * a.φI (a.σ⁻¹ (a.σ x))) = 0
      simp

/-- Projection `AtiAutWitness D →* OrbitGauge (Fin 27)` is a group homomorphism. -/
def toIGaugeHom (D : Case1AtiData) : AtiAutWitness D →* OrbitGauge (Fin 27) where
  toFun := toIGauge
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Coordinate bijection on `(Fin 6 ⊕ Fin 27) × Fin 3` induced by `w : AtiAutWitness D`. -/
def coordEquiv (w : AtiAutWitness D) :
    (Fin 6 ⊕ Fin 27) × Fin 3 ≃ (Fin 6 ⊕ Fin 27) × Fin 3 where
  toFun x :=
    match x.1 with
    | Sum.inl u => (Sum.inl (w.π.symm u), toFin3 ((w.conj : ZMod 3) * ofFin3 x.2 - w.φT (w.π.symm u)))
    | Sum.inr j => (Sum.inr (w.σ j), toFin3 ((w.conj : ZMod 3) * ofFin3 x.2 + w.φI j))
  invFun y :=
    match y.1 with
    | Sum.inl t => (Sum.inl (w.π t), toFin3 ((w.conj : ZMod 3) * (ofFin3 y.2 + w.φT t)))
    | Sum.inr dj => (Sum.inr (w.σ.symm dj), toFin3 ((w.conj : ZMod 3) * (ofFin3 y.2 - w.φI (w.σ.symm dj))))
  left_inv x := by
    rcases x with ⟨u | j, r⟩
    · dsimp only
      apply Prod.ext (by simp)
      rw [ofFin3_toFin3]
      apply ofFin3_inj
      rw [ofFin3_toFin3]
      have hsq := zmod3_unit_sq w.conj
      linear_combination ofFin3 r * hsq
    · dsimp only
      apply Prod.ext (by simp)
      simp only [Equiv.symm_apply_apply, ofFin3_toFin3]
      apply ofFin3_inj
      rw [ofFin3_toFin3]
      have hsq := zmod3_unit_sq w.conj
      linear_combination ofFin3 r * hsq
  right_inv y := by
    rcases y with ⟨t | dj, r⟩
    · dsimp only
      apply Prod.ext (by simp)
      simp only [Equiv.symm_apply_apply, ofFin3_toFin3]
      apply ofFin3_inj
      rw [ofFin3_toFin3]
      have hsq := zmod3_unit_sq w.conj
      linear_combination (ofFin3 r + w.φT t) * hsq
    · dsimp only
      apply Prod.ext (by simp)
      rw [ofFin3_toFin3]
      apply ofFin3_inj
      rw [ofFin3_toFin3]
      have hsq := zmod3_unit_sq w.conj
      linear_combination (ofFin3 r - w.φI (w.σ.symm dj)) * hsq

/-- Coordinate bijection `(Fin 6 ⊕ Fin 27) × Fin 3 ≃ V` of a `P3Case1Frame`. -/
noncomputable def frameEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) :
    (Fin 6 ⊕ Fin 27) × Fin 3 ≃ V :=
  Equiv.ofBijective _ F.vert_bij

/-- The global `99`-vertex bijection `V ≃ V` induced by `w : AtiAutWitness D` on `F`. -/
noncomputable def vertexEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (w : AtiAutWitness D) : V ≃ V :=
  (frameEquiv F).symm.trans ((w.coordEquiv).trans (frameEquiv F))

lemma vertexEquiv_tVert {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (w : AtiAutWitness D)
    (t : Fin 6) (r : Fin 3) :
    w.vertexEquiv F (F.tVert (w.π t) r) =
      F.tVert t (toFin3 ((w.conj : ZMod 3) * ofFin3 r - w.φT t)) := by
  have h1 : (frameEquiv F).symm (F.tVert (w.π t) r) = (Sum.inl (w.π t), r) :=
    (frameEquiv F).symm_apply_eq.mpr rfl
  simp only [vertexEquiv, Equiv.trans_apply, h1, coordEquiv, Equiv.coe_fn_mk,
    Equiv.symm_apply_apply]
  rfl

lemma vertexEquiv_iVert {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (w : AtiAutWitness D)
    (j : Fin 27) (r : Fin 3) :
    w.vertexEquiv F (F.iVert j r) =
      F.iVert (w.σ j) (toFin3 ((w.conj : ZMod 3) * ofFin3 r + w.φI j)) := by
  have h1 : (frameEquiv F).symm (F.iVert j r) = (Sum.inr j, r) :=
    (frameEquiv F).symm_apply_eq.mpr rfl
  simp only [vertexEquiv, Equiv.trans_apply, h1, coordEquiv, Equiv.coe_fn_mk]
  rfl

lemma vertexEquiv_symm_tVert {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (w : AtiAutWitness D)
    (t : Fin 6) (r : Fin 3) :
    (w.vertexEquiv F).symm (F.tVert t r) =
      F.tVert (w.π t) (toFin3 ((w.conj : ZMod 3) * (ofFin3 r + w.φT t))) := by
  have h1 : (frameEquiv F).symm (F.tVert t r) = (Sum.inl t, r) :=
    (frameEquiv F).symm_apply_eq.mpr rfl
  simp only [vertexEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, h1, coordEquiv,
    Equiv.coe_fn_symm_mk]
  rfl

lemma vertexEquiv_symm_iVert {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (w : AtiAutWitness D)
    (dj : Fin 27) (r : Fin 3) :
    (w.vertexEquiv F).symm (F.iVert dj r) =
      F.iVert (w.σ.symm dj) (toFin3 ((w.conj : ZMod 3) * (ofFin3 r - w.φI (w.σ.symm dj)))) := by
  have h1 : (frameEquiv F).symm (F.iVert dj r) = (Sum.inr dj, r) :=
    (frameEquiv F).symm_apply_eq.mpr rfl
  simp only [vertexEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, h1, coordEquiv,
    Equiv.coe_fn_symm_mk]
  rfl

lemma vertexEquiv_symm_iVert_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (w : AtiAutWitness D)
    (j : Fin 27) (r : Fin 3) :
    (w.vertexEquiv F).symm (F.iVert (w.σ j) r) =
      F.iVert j (toFin3 ((w.conj : ZMod 3) * (ofFin3 r - w.φI j))) := by
  rw [vertexEquiv_symm_iVert, Equiv.symm_apply_apply]

/-- `vertexEquiv` conjugates the order-`3` automorphism `g` to `g ^ conj`. -/
lemma vertexEquiv_symm_g {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    (w : AtiAutWitness D) (v : V) :
    (w.vertexEquiv F).symm (g v) =
      (g ^ (toFin3 (w.conj : ZMod 3)).val) ((w.vertexEquiv F).symm v) := by
  obtain ⟨⟨t | dj, r⟩, rfl⟩ := F.vert_bij.2 v
  · change (w.vertexEquiv F).symm (g (F.tVert t r)) =
      (g ^ (toFin3 (w.conj : ZMod 3)).val) ((w.vertexEquiv F).symm (F.tVert t r))
    have hg : g (F.tVert t r) = F.tVert t (r + 1) := g_pow_eq' hg3 r (F.tRep t)
    rw [hg, vertexEquiv_symm_tVert, vertexEquiv_symm_tVert]
    change F.tVert (w.π t) _ = (g ^ (toFin3 (w.conj : ZMod 3)).val) (F.tVert (w.π t) _)
    rw [P3Case1Frame.tVert, P3Case1Frame.tVert, g_pow_add' hg3]
    refine congrArg (fun k : Fin 3 => (g ^ k.val) (F.tRep (w.π t))) ?_
    rw [← toFin3_add]
    congr 1
    rw [ofFin3_add, ofFin3_one]
    ring
  · change (w.vertexEquiv F).symm (g (F.iVert dj r)) =
      (g ^ (toFin3 (w.conj : ZMod 3)).val) ((w.vertexEquiv F).symm (F.iVert dj r))
    have hg : g (F.iVert dj r) = F.iVert dj (r + 1) := g_pow_eq' hg3 r (F.iRep dj)
    rw [hg, vertexEquiv_symm_iVert, vertexEquiv_symm_iVert]
    change F.iVert (w.σ.symm dj) _ = (g ^ (toFin3 (w.conj : ZMod 3)).val) (F.iVert (w.σ.symm dj) _)
    rw [P3Case1Frame.iVert, P3Case1Frame.iVert, g_pow_add' hg3]
    refine congrArg (fun k : Fin 3 => (g ^ k.val) (F.iRep (w.σ.symm dj))) ?_
    rw [← toFin3_add]
    congr 1
    rw [ofFin3_add, ofFin3_one]
    ring

end AtiAutWitness

/-! ### Section 4: Gauged Class-`3B` Realization, `srg(99, 14, 1, 2)` Transport & `W3G` Soundness -/

/-- A `P3Case1Frame G g` realizes the gauged Class-`3B` triple `((a, b, c), (m₀₁, m₁₂))` when
`a, b, c : Fin 27` are pairwise distinct independent orbits forming a `Q = 2` triangle with
missing shifts `m₀₁` on `(a, b)`, `m₁₂` on `(b, c)`, and `m₀₁ + m₁₂` on `(a, c)`. -/
def RealizesGaugedClass3B {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g)
    (a b c : Fin 27) (m₀₁ m₁₂ : ZMod 3) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
  (∀ r₁ r₂ : Fin 3, G.Adj (F.iVert a r₁) (F.iVert b r₂) ↔ ofFin3 r₂ ≠ ofFin3 r₁ + m₀₁) ∧
  (∀ r₁ r₂ : Fin 3, G.Adj (F.iVert b r₁) (F.iVert c r₂) ↔ ofFin3 r₂ ≠ ofFin3 r₁ + m₁₂) ∧
  (∀ r₁ r₂ : Fin 3, G.Adj (F.iVert a r₁) (F.iVert c r₂) ↔ ofFin3 r₂ ≠ ofFin3 r₁ + (m₀₁ + m₁₂))

/-- In any Conway-99 graph with a `P3Case1Frame G g`, every `Q = 2` triangle `(a, b, c)` in
`F.q2IGraph` realizes a unique holonomy-`0` gauge `(m₀₁, m₁₂) ∈ (ZMod 3)²` (the third missing
shift `m₀₂` is forced to equal `m₀₁ + m₁₂` by the `λ = 1` holonomy dichotomy). -/
theorem exists_gaugedClass3B_of_q2_triangle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : G ≃g G}
    (hG : IsConway99 G) (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    {a b c : Fin 27}
    (hab : (F.q2IGraph hg3).Adj a b) (hbc : (F.q2IGraph hg3).Adj b c)
    (hac : (F.q2IGraph hg3).Adj a c) :
    ∃! m : ZMod 3 × ZMod 3, RealizesGaugedClass3B F a b c m.1 m.2 := by
  obtain ⟨m₀₁, hm₀₁⟩ := F.q2I_exists_missing_shift hg3 hab
  obtain ⟨m₁₂, hm₁₂⟩ := F.q2I_exists_missing_shift hg3 hbc
  obtain ⟨m₀₂, hm₀₂⟩ := F.q2I_exists_missing_shift hg3 hac
  let uv : Fin 3 → Fin 27 := ![a, b, c]
  let ψ : Fin 3 × Fin 3 → V := fun p => F.iVert (uv p.1) p.2
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
    obtain ⟨hu, hs⟩ := F.iVert_inj h
    have hr : r₁ = r₂ := by
      have h01 := hab.1; have h12 := hbc.1; have h02 := hac.1
      fin_cases r₁ <;> fin_cases r₂ <;> simp_all [uv]
    exact Prod.ext hr hs
  have hψ_adj : ∀ p q : Fin 3 × Fin 3,
      G.Adj (ψ p) (ψ q) ↔ (q2TriGraph m₀₁ m₁₂ m₀₂).Adj p q := by
    rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
    match r₁, r₂ with
    | 0, 0 | 1, 1 | 2, 2 => simp [ψ, uv, q2TriGraph, F.iVert_nadj_self hg3]
    | 0, 1 => simpa [ψ, uv, q2TriGraph] using hm₀₁ s₁ s₂
    | 1, 0 => simpa [ψ, uv, q2TriGraph] using
        Iff.trans ⟨fun h => h.symm, fun h => h.symm⟩ (hm₀₁ s₂ s₁)
    | 1, 2 => simpa [ψ, uv, q2TriGraph] using hm₁₂ s₁ s₂
    | 2, 1 => simpa [ψ, uv, q2TriGraph] using
        Iff.trans ⟨fun h => h.symm, fun h => h.symm⟩ (hm₁₂ s₂ s₁)
    | 0, 2 => simpa [ψ, uv, q2TriGraph] using hm₀₂ s₁ s₂
    | 2, 0 => simpa [ψ, uv, q2TriGraph] using
        Iff.trans ⟨fun h => h.symm, fun h => h.symm⟩ (hm₀₂ s₂ s₁)
  have hhol : m₀₁ + m₁₂ = m₀₂ := by
    by_contra hne
    obtain ⟨p, q, w₁, w₂, hwne, hpq, hpw₁, hqw₁, hpw₂, hqw₂⟩ := q2TriGraph_violates_lambda1 hne
    have h1 := hG.srg.adj_common ((hψ_adj p q).mpr hpq)
    have hsub : ({ψ w₁, ψ w₂} : Finset V) ⊆ G.neighborFinset (ψ p) ∩ G.neighborFinset (ψ q) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr ((hψ_adj p w₁).mpr hpw₁),
           (SimpleGraph.mem_neighborFinset G _ _).mpr ((hψ_adj q w₁).mpr hqw₁)⟩
      · exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr ((hψ_adj p w₂).mpr hpw₂),
           (SimpleGraph.mem_neighborFinset G _ _).mpr ((hψ_adj q w₂).mpr hqw₂)⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (hψ_inj.ne hwne)] at hle
    omega
  have hlift : ∀ (r₁ r₂ m : Fin 3), (r₂ ≠ r₁ + m) ↔ (ofFin3 r₂ ≠ ofFin3 r₁ + ofFin3 m) := by
    intro r₁ r₂ m
    rw [← ofFin3_add]
    exact ⟨fun h he => h (ofFin3_inj he), fun h he => h (congrArg ofFin3 he)⟩
  have hm01' : ∀ r₁ r₂ : Fin 3, G.Adj (F.iVert a r₁) (F.iVert b r₂) ↔
      ofFin3 r₂ ≠ ofFin3 r₁ + ofFin3 m₀₁ := fun r₁ r₂ => (hm₀₁ r₁ r₂).trans (hlift r₁ r₂ m₀₁)
  have hm12' : ∀ r₁ r₂ : Fin 3, G.Adj (F.iVert b r₁) (F.iVert c r₂) ↔
      ofFin3 r₂ ≠ ofFin3 r₁ + ofFin3 m₁₂ := fun r₁ r₂ => (hm₁₂ r₁ r₂).trans (hlift r₁ r₂ m₁₂)
  have hm02' : ∀ r₁ r₂ : Fin 3, G.Adj (F.iVert a r₁) (F.iVert c r₂) ↔
      ofFin3 r₂ ≠ ofFin3 r₁ + (ofFin3 m₀₁ + ofFin3 m₁₂) := fun r₁ r₂ => by
    rw [← ofFin3_add, hhol]
    exact (hm₀₂ r₁ r₂).trans (hlift r₁ r₂ m₀₂)
  refine ⟨(ofFin3 m₀₁, ofFin3 m₁₂), ⟨hab.1, hbc.1, hac.1, hm01', hm12', hm02'⟩, ?_⟩
  rintro ⟨n₀₁, n₁₂⟩ ⟨_, _, _, hn₀₁, hn₁₂, _⟩
  apply Prod.ext
  · by_contra hne
    have h1 := (hm01' 0 (toFin3 n₀₁)).mpr (by rw [ofFin3_zero, zero_add, ofFin3_toFin3]; exact hne)
    have h2 := (hn₀₁ 0 (toFin3 n₀₁)).mp h1
    exact h2 (by rw [ofFin3_zero, zero_add, ofFin3_toFin3])
  · by_contra hne
    have h1 := (hm12' 0 (toFin3 n₁₂)).mpr (by rw [ofFin3_zero, zero_add, ofFin3_toFin3]; exact hne)
    have h2 := (hn₁₂ 0 (toFin3 n₁₂)).mp h1
    exact h2 (by rw [ofFin3_zero, zero_add, ofFin3_toFin3])

/-- `IsConway99` is invariant under graph isomorphism. -/
theorem isConway99_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {G' : SimpleGraph W} [DecidableRel G'.Adj]
    (e : G ≃g G') (hG : IsConway99 G) : IsConway99 G' := by
  have hdeg : ∀ w : W, (G'.neighborFinset w).card = (G.neighborFinset (e.symm w)).card := by
    intro w
    refine Finset.card_bij (fun x _ => e.symm x) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢
      exact e.symm.map_rel_iff.mpr hx
    · intro y hy
      refine ⟨e y, ?_, e.symm_apply_apply y⟩
      rw [SimpleGraph.mem_neighborFinset] at hy ⊢
      have := e.map_rel_iff.mpr hy
      simpa using this
  have hcn : ∀ w₁ w₂ : W,
      (G'.neighborFinset w₁ ∩ G'.neighborFinset w₂).card =
        (G.neighborFinset (e.symm w₁) ∩ G.neighborFinset (e.symm w₂)).card := by
    intro w₁ w₂
    refine Finset.card_bij (fun x _ => e.symm x) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
    · intro x hx
      rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
            (e.symm.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset G' _ _).mp h1)),
         (SimpleGraph.mem_neighborFinset G _ _).mpr
            (e.symm.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset G' _ _).mp h2))⟩
    · intro y hy
      rcases Finset.mem_inter.mp hy with ⟨h1, h2⟩
      refine ⟨e y, Finset.mem_inter.mpr ⟨?_, ?_⟩, e.symm_apply_apply y⟩
      · have := e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset G _ _).mp h1)
        exact (SimpleGraph.mem_neighborFinset G' _ _).mpr (by simpa using this)
      · have := e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset G _ _).mp h2)
        exact (SimpleGraph.mem_neighborFinset G' _ _).mpr (by simpa using this)
  refine ⟨(Fintype.card_congr e.toEquiv).symm.trans hG.card_eq, ?_⟩
  refine ⟨fun w => (hdeg w).trans (hG.srg.deg (e.symm w)), ?_, ?_⟩
  · intro w₁ w₂ hadj
    rw [hcn]
    exact hG.srg.adj_common (e.symm.map_rel_iff.mpr hadj)
  · intro w₁ w₂ hne hna
    rw [hcn]
    exact hG.srg.nonadj_common (e.symm.injective.ne hne) (fun h => hna (e.symm.map_rel_iff.mp h))

/-- The transported graph `G'` on `V` obtained by pushing `G` forward along `w.vertexEquiv F`. -/
noncomputable def transportGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) {D : Case1AtiData}
    (w : AtiAutWitness D) : SimpleGraph V where
  Adj u v := G.Adj ((w.vertexEquiv F).symm u) ((w.vertexEquiv F).symm v)
  symm := ⟨fun _ _ h => G.adj_symm h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

noncomputable instance transportGraphDecidableRel {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : G ≃g G} (F : P3Case1Frame G g)
    {D : Case1AtiData} (w : AtiAutWitness D) :
    DecidableRel (transportGraph F w).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj ((w.vertexEquiv F).symm u) ((w.vertexEquiv F).symm v)))

/-- Explicit graph isomorphism `G ≃g transportGraph F w` given by `w.vertexEquiv F`. -/
noncomputable def transportGraphIso {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) {D : Case1AtiData}
    (w : AtiAutWitness D) : G ≃g transportGraph F w where
  toEquiv := w.vertexEquiv F
  map_rel_iff' := by
    intro u v
    change G.Adj ((w.vertexEquiv F).symm (w.vertexEquiv F u))
        ((w.vertexEquiv F).symm (w.vertexEquiv F v)) ↔ G.Adj u v
    simp

/-- The transported graph `transportGraph F w` is a valid Conway-99 `srg(99, 14, 1, 2)`. -/
theorem transportGraph_isConway99 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : G ≃g G}
    (hG : IsConway99 G) (F : P3Case1Frame G g) {D : Case1AtiData} (w : AtiAutWitness D) :
    IsConway99 (transportGraph F w) :=
  isConway99_of_iso (transportGraphIso F w) hG

/-- The same underlying order-`3` vertex permutation `g` remains an automorphism of
`transportGraph F w`. -/
noncomputable def transportAut {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    {D : Case1AtiData} (w : AtiAutWitness D) :
    transportGraph F w ≃g transportGraph F w where
  toEquiv := g.toEquiv
  map_rel_iff' := by
    intro u v
    change G.Adj ((w.vertexEquiv F).symm (g u)) ((w.vertexEquiv F).symm (g v)) ↔
      G.Adj ((w.vertexEquiv F).symm u) ((w.vertexEquiv F).symm v)
    rw [w.vertexEquiv_symm_g F hg3 u, w.vertexEquiv_symm_g F hg3 v]
    exact (g ^ (toFin3 (w.conj : ZMod 3)).val).map_rel_iff

private lemma transportAut_pow_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    {D : Case1AtiData} (w : AtiAutWitness D) (k : ℕ) (v : V) :
    ((transportAut F hg3 w) ^ k) v = (g ^ k) v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change g (((transportAut F hg3 w) ^ k) v) = g ((g ^ k) v)
    rw [ih]

/-- `transportAut F hg3 w` has order dividing `3`. -/
theorem transportAut_pow_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    {D : Case1AtiData} (w : AtiAutWitness D) :
    (transportAut F hg3 w) ^ 3 = 1 := by
  ext v
  rw [transportAut_pow_apply F hg3 w 3 v]
  exact congrArg (fun φ : G ≃g G => φ v) hg3

/-- The exact same orbit representatives `(F.tRep, F.iRep)` form a `P3Case1Frame` for
`(transportGraph F w, transportAut F hg3 w)`. -/
noncomputable def transportFrame {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    {D : Case1AtiData} (w : AtiAutWitness D) :
    P3Case1Frame (transportGraph F w) (transportAut F hg3 w) where
  tRep := F.tRep
  iRep := F.iRep
  t_adj := fun a => by
    change G.Adj ((w.vertexEquiv F).symm (F.tVert a 0)) ((w.vertexEquiv F).symm (g (F.tVert a 0)))
    have hg0 : g (F.tVert a 0) = F.tVert a 1 := g_pow_eq' hg3 0 (F.tRep a)
    rw [hg0, w.vertexEquiv_symm_tVert, w.vertexEquiv_symm_tVert]
    refine (F.tVert_adj_self hg3 (w.π a)).mpr ?_
    intro heq
    have h1 : (w.conj : ZMod 3) * (ofFin3 0 + w.φT a) =
        (w.conj : ZMod 3) * (ofFin3 1 + w.φT a) := toFin3_inj heq
    have hsq := zmod3_unit_sq w.conj
    have h01 : (0 : ZMod 3) = 1 := by
      rw [ofFin3_zero, ofFin3_one] at h1
      linear_combination (w.conj : ZMod 3) * h1 - (0 - 1) * hsq
    exact absurd h01 (by decide)
  i_nadj := fun u => by
    change ¬ G.Adj ((w.vertexEquiv F).symm (F.iVert u 0))
        ((w.vertexEquiv F).symm (g (F.iVert u 0)))
    have hg0 : g (F.iVert u 0) = F.iVert u 1 := g_pow_eq' hg3 0 (F.iRep u)
    rw [hg0, w.vertexEquiv_symm_iVert, w.vertexEquiv_symm_iVert]
    exact F.iVert_nadj_self hg3 (w.σ.symm u) _ _
  vert_bij := by
    have hfun : (fun x : (Fin 6 ⊕ Fin 27) × Fin 3 =>
        match x.1 with
        | Sum.inl a => ((transportAut F hg3 w) ^ x.2.val) (F.tRep a)
        | Sum.inr u => ((transportAut F hg3 w) ^ x.2.val) (F.iRep u)) =
      (fun x : (Fin 6 ⊕ Fin 27) × Fin 3 =>
        match x.1 with
        | Sum.inl a => (g ^ x.2.val) (F.tRep a)
        | Sum.inr u => (g ^ x.2.val) (F.iRep u)) := by
      funext x
      rcases x with ⟨a | u, s⟩
      · exact transportAut_pow_apply F hg3 w s.val (F.tRep a)
      · exact transportAut_pow_apply F hg3 w s.val (F.iRep u)
    show Function.Bijective (fun x : (Fin 6 ⊕ Fin 27) × Fin 3 =>
        match x.1 with
        | Sum.inl a => ((transportAut F hg3 w) ^ x.2.val) (F.tRep a)
        | Sum.inr u => ((transportAut F hg3 w) ^ x.2.val) (F.iRep u))
    rw [hfun]
    exact F.vert_bij

private lemma transportFrame_tVert {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    {D : Case1AtiData} (w : AtiAutWitness D) (a : Fin 6) (r : Fin 3) :
    (transportFrame F hg3 w).tVert a r = F.tVert a r :=
  transportAut_pow_apply F hg3 w r.val (F.tRep a)

private lemma transportFrame_iVert {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    {D : Case1AtiData} (w : AtiAutWitness D) (u : Fin 27) (r : Fin 3) :
    (transportFrame F hg3 w).iVert u r = F.iVert u r :=
  transportAut_pow_apply F hg3 w r.val (F.iRep u)

/-- **`Aut(H, H_w, A_TI)` Invariance Theorem:**
If `F` realizes `D : Case1AtiData` and `w : AtiAutWitness D`, then `transportFrame F hg3 w` on
`transportGraph F w` realizes the **exact same** `(H, H_w, A_TI)` data `D`. -/
theorem transportFrame_realizesAtiData {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    {D : Case1AtiData} (hD : RealizesAtiData F D) (w : AtiAutWitness D) :
    RealizesAtiData (transportFrame F hg3 w) D where
  tt_adj := fun u v huv r_u r_v => by
    rw [transportFrame_tVert, transportFrame_tVert]
    change G.Adj ((w.vertexEquiv F).symm (F.tVert u r_u))
        ((w.vertexEquiv F).symm (F.tVert v r_v)) ↔ _
    rw [w.vertexEquiv_symm_tVert, w.vertexEquiv_symm_tVert,
      hD.tt_adj (w.π u) (w.π v) (w.π.injective.ne huv), w.preserves_h u v,
      ofFin3_toFin3, ofFin3_toFin3]
    constructor
    · rintro ⟨hh, hs⟩
      refine ⟨hh, ?_⟩
      have hws := w.preserves_s u v hh
      have hsq := zmod3_unit_sq w.conj
      linear_combination (w.conj : ZMod 3) * hs + hws -
        (ofFin3 r_v + w.φT v - ofFin3 r_u - w.φT u) * hsq
    · rintro ⟨hh, hs⟩
      refine ⟨hh, ?_⟩
      have hws := w.preserves_s u v hh
      have hsq := zmod3_unit_sq w.conj
      linear_combination (w.conj : ZMod 3) * (hs - hws) + D.sMat (w.π u) (w.π v) * hsq
  ti_adj := fun t dj r_t r_j => by
    rw [transportFrame_tVert, transportFrame_iVert]
    change G.Adj ((w.vertexEquiv F).symm (F.tVert t r_t))
        ((w.vertexEquiv F).symm (F.iVert dj r_j)) ↔ _
    let j := w.σ.symm dj
    have hdj : dj = w.σ j := (w.σ.apply_symm_apply dj).symm
    rw [hdj, w.vertexEquiv_symm_tVert, w.vertexEquiv_symm_iVert_apply, hD.ti_adj,
      w.preserves_ati t j, ofFin3_toFin3, ofFin3_toFin3]
    cases hsrc : D.atiShift (w.π t) j with
    | none => simp
    | some s_src =>
      simp only [Option.map_some, Option.some.injEq]
      have hsq := zmod3_unit_sq w.conj
      constructor
      · intro h
        linear_combination (w.conj : ZMod 3) * h +
          (ofFin3 r_j - w.φI j - ofFin3 r_t - w.φT t) * hsq
      · intro h
        linear_combination (w.conj : ZMod 3) * h - s_src * hsq

/-- **Pairwise `I × I` Missing-Shift Transport:**
Under `w : AtiAutWitness D`, an `I × I` pair `(u, v)` with missing shift `m` in `G` transports to
`(w.σ u, w.σ v)` with missing shift `mapShift w.conj w.φI m u v` in `transportGraph F w`. -/
theorem transportFrame_iPair_missing_shift {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    {D : Case1AtiData} (w : AtiAutWitness D) {u v : Fin 27} {m : ZMod 3}
    (huv : ∀ r₁ r₂ : Fin 3, G.Adj (F.iVert u r₁) (F.iVert v r₂) ↔
      ofFin3 r₂ ≠ ofFin3 r₁ + m) :
    ∀ r₁ r₂ : Fin 3,
      (transportGraph F w).Adj ((transportFrame F hg3 w).iVert (w.σ u) r₁)
          ((transportFrame F hg3 w).iVert (w.σ v) r₂) ↔
        ofFin3 r₂ ≠ ofFin3 r₁ + mapShift w.conj w.φI m u v := by
  intro r₁ r₂
  rw [transportFrame_iVert, transportFrame_iVert]
  change G.Adj ((w.vertexEquiv F).symm (F.iVert (w.σ u) r₁))
      ((w.vertexEquiv F).symm (F.iVert (w.σ v) r₂)) ↔ _
  rw [w.vertexEquiv_symm_iVert_apply, w.vertexEquiv_symm_iVert_apply, huv,
    ofFin3_toFin3, ofFin3_toFin3]
  unfold mapShift
  have hsq := zmod3_unit_sq w.conj
  constructor <;> intro hne heq <;> apply hne
  · linear_combination (w.conj : ZMod 3) * heq + m * hsq
  · linear_combination (w.conj : ZMod 3) * heq -
      (ofFin3 r₂ - w.φI v - (ofFin3 r₁ - w.φI u)) * hsq

/-- **Direct-Order Gauged Class-`3B` Witness Transport:**
Any `P3Case1Frame G g` realizing `((a, b, c), (m₀₁, m₁₂))` transports under `w : AtiAutWitness D`
to `transportFrame F hg3 w` realizing
`((w.σ a, w.σ b, w.σ c), (mapShift w.conj w.φI m₀₁ a b, mapShift w.conj w.φI m₁₂ b c))`. -/
theorem transportFrame_realizesGaugedClass3B {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    {D : Case1AtiData} (w : AtiAutWitness D)
    {a b c : Fin 27} {m₀₁ m₁₂ : ZMod 3}
    (h3B : RealizesGaugedClass3B F a b c m₀₁ m₁₂) :
    RealizesGaugedClass3B (transportFrame F hg3 w) (w.σ a) (w.σ b) (w.σ c)
      (mapShift w.conj w.φI m₀₁ a b) (mapShift w.conj w.φI m₁₂ b c) := by
  rcases h3B with ⟨hab, hbc, hac, h01, h12, h02⟩
  have hhol : mapShift w.conj w.φI m₀₁ a b + mapShift w.conj w.φI m₁₂ b c =
      mapShift w.conj w.φI (m₀₁ + m₁₂) a c :=
    (mapShift_preserves_holonomy_iff w.conj w.φI m₀₁ m₁₂ (m₀₁ + m₁₂) a b c).mpr rfl
  refine ⟨w.σ.injective.ne hab, w.σ.injective.ne hbc, w.σ.injective.ne hac,
    transportFrame_iPair_missing_shift F hg3 w h01,
    transportFrame_iPair_missing_shift F hg3 w h12, ?_⟩
  rw [hhol]
  exact transportFrame_iPair_missing_shift F hg3 w h02

/-- **Permuted / Reindexed Gauged Class-`3B` Witness Transport (Exact `W3G` Transport):**
Matches `c99_wave18_p3/checker/src/lib.rs:4314-4331`: if `p : Equiv.Perm (Fin 3)` reindexes the
image of `src = ![a, b, c]` under `w.σ` onto `dst = ![ra, rb, rc]` (`∀ i, w.σ (src (p i)) = dst i`),
and `gm₀₁, gm₁₂, gm₀₂` are computed from `holonomyZeroShiftMat m₀₁ m₁₂` via `mapShift`, then
`gm₀₁ + gm₁₂ = gm₀₂` AND `transportFrame F hg3 w` realizes `((ra, rb, rc), (gm₀₁, gm₁₂))`. -/
theorem transportFrame_realizesGaugedClass3B_perm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {g : G ≃g G} (F : P3Case1Frame G g) (hg3 : g ^ 3 = 1)
    {D : Case1AtiData} (w : AtiAutWitness D)
    {a b c ra rb rc : Fin 27} {m₀₁ m₁₂ : ZMod 3}
    (p : Equiv.Perm (Fin 3))
    (himg : ∀ i : Fin 3, w.σ (![a, b, c] (p i)) = ![ra, rb, rc] i)
    (h3B : RealizesGaugedClass3B F a b c m₀₁ m₁₂) :
    let src : Fin 3 → Fin 27 := ![a, b, c]
    let ms := holonomyZeroShiftMat m₀₁ m₁₂
    let gm₀₁ := mapShift w.conj w.φI (ms (p 0) (p 1)) (src (p 0)) (src (p 1))
    let gm₁₂ := mapShift w.conj w.φI (ms (p 1) (p 2)) (src (p 1)) (src (p 2))
    let gm₀₂ := mapShift w.conj w.φI (ms (p 0) (p 2)) (src (p 0)) (src (p 2))
    gm₀₁ + gm₁₂ = gm₀₂ ∧ RealizesGaugedClass3B (transportFrame F hg3 w) ra rb rc gm₀₁ gm₁₂ := by
  intro src ms gm₀₁ gm₁₂ gm₀₂
  rcases h3B with ⟨hab, hbc, hac, h01, h12, h02⟩
  have hcoc := (holonomyZeroShiftMat_cocycle m₀₁ m₁₂).2 (p 0) (p 1) (p 2)
  have hhol : gm₀₁ + gm₁₂ = gm₀₂ :=
    (mapShift_preserves_holonomy_iff w.conj w.φI _ _ _ _ _ _).mpr hcoc
  have hsrc_ne : ∀ i j : Fin 3, i ≠ j → src i ≠ src j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [src, hab, hab.symm, hbc, hbc.symm, hac, hac.symm] at hij ⊢
  have hpair_src : ∀ i j : Fin 3, i ≠ j → ∀ r₁ r₂ : Fin 3,
      G.Adj (F.iVert (src i) r₁) (F.iVert (src j) r₂) ↔
        ofFin3 r₂ ≠ ofFin3 r₁ + ms i j := by
    intro i j hij r₁ r₂
    have hrev : ∀ (u v : Fin 27) (m : ZMod 3),
        (∀ s₁ s₂ : Fin 3, G.Adj (F.iVert u s₁) (F.iVert v s₂) ↔ ofFin3 s₂ ≠ ofFin3 s₁ + m) →
        (G.Adj (F.iVert v r₁) (F.iVert u r₂) ↔ ofFin3 r₂ ≠ ofFin3 r₁ + (-m)) := by
      intro u v m h
      rw [G.adj_comm, h r₂ r₁]
      exact ⟨fun hn he => hn (by linear_combination -he), fun hn he => hn (by linear_combination -he)⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01 r₁ r₂
    · exact h02 r₁ r₂
    · exact hrev a b m₀₁ h01
    · exact absurd rfl hij
    · exact h12 r₁ r₂
    · exact hrev a c (m₀₁ + m₁₂) h02
    · exact hrev b c m₁₂ h12
    · exact absurd rfl hij
  have h0 : w.σ (src (p 0)) = ra := himg 0
  have h1 : w.σ (src (p 1)) = rb := himg 1
  have h2 : w.σ (src (p 2)) = rc := himg 2
  have hp01 : p 0 ≠ p 1 := p.injective.ne (by decide)
  have hp12 : p 1 ≠ p 2 := p.injective.ne (by decide)
  have hp02 : p 0 ≠ p 2 := p.injective.ne (by decide)
  refine ⟨hhol, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h0, ← h1]; exact w.σ.injective.ne (hsrc_ne _ _ hp01)
  · rw [← h1, ← h2]; exact w.σ.injective.ne (hsrc_ne _ _ hp12)
  · rw [← h0, ← h2]; exact w.σ.injective.ne (hsrc_ne _ _ hp02)
  · rw [← h0, ← h1]
    exact transportFrame_iPair_missing_shift F hg3 w (hpair_src (p 0) (p 1) hp01)
  · rw [← h1, ← h2]
    exact transportFrame_iPair_missing_shift F hg3 w (hpair_src (p 1) (p 2) hp12)
  · rw [← h0, ← h2, hhol]
    exact transportFrame_iPair_missing_shift F hg3 w (hpair_src (p 0) (p 2) hp02)

/-- **`W3G` Unsatisfiability Soundness Theorem:**
Discharges the exact `W3G` reduction axiom used by `H#121 X#0` (`100%`) and `H#122 X#0` (`5/5`):
if a `W3G` witness `(w, p)` maps raw gauged triple `((a, b, c), (m₀₁, m₁₂))` to representative
`((ra, rb, rc), (rm₀₁, rm₁₂))`, and no Conway-99 realization of `D` realizes
`((ra, rb, rc), (rm₀₁, rm₁₂))`, then no Conway-99 realization of `D` realizes
`((a, b, c), (m₀₁, m₁₂))`. -/
theorem w3g_unsat_soundness {V : Type*} [Fintype V] [DecidableEq V]
    (D : Case1AtiData) (w : AtiAutWitness D)
    {a b c ra rb rc : Fin 27} {m₀₁ m₁₂ rm₀₁ rm₁₂ : ZMod 3}
    (p : Equiv.Perm (Fin 3))
    (himg : ∀ i : Fin 3, w.σ (![a, b, c] (p i)) = ![ra, rb, rc] i)
    (hm01 : mapShift w.conj w.φI (holonomyZeroShiftMat m₀₁ m₁₂ (p 0) (p 1))
        (![a, b, c] (p 0)) (![a, b, c] (p 1)) = rm₀₁)
    (hm12 : mapShift w.conj w.φI (holonomyZeroShiftMat m₀₁ m₁₂ (p 1) (p 2))
        (![a, b, c] (p 1)) (![a, b, c] (p 2)) = rm₁₂)
    (hrep_unsat : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (g' : G' ≃g G')
      (F' : P3Case1Frame G' g'),
      IsConway99 G' → g' ^ 3 = 1 → RealizesAtiData F' D →
      ¬ RealizesGaugedClass3B F' ra rb rc rm₀₁ rm₁₂) :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (g : G ≃g G) (F : P3Case1Frame G g),
      IsConway99 G → g ^ 3 = 1 → RealizesAtiData F D →
      ¬ RealizesGaugedClass3B F a b c m₀₁ m₁₂ := by
  intro G _ g F hG hg3 hD h3B
  have htr := (transportFrame_realizesGaugedClass3B_perm F hg3 w p himg h3B).2
  rw [hm01, hm12] at htr
  exact hrep_unsat (transportGraph F w) (transportAut F hg3 w) (transportFrame F hg3 w)
    (transportGraph_isConway99 hG F w) (transportAut_pow_three F hg3 w)
    (transportFrame_realizesAtiData F hg3 hD w) htr

/-- **Exact `C99G 1` Class-`3B` Coverage Elimination Theorem:**
If every sorted `X`-row-sum-`1` raw candidate triple `(a < b < c)` together with every
holonomy-`0` gauge `(m₀₁, m₁₂) ∈ (ZMod 3)²` has a `W3G` witness `(w, p)` mapping it to an UNSAT
representative `((ra, rb, rc), (rm₀₁, rm₁₂))`, then NO Conway-99 realization `(G, g, F)` of `D`
can contain ANY `g`-stabilized Class-`3B` induced `L₂(3)` subgraph. -/
theorem c99g_coverage_eliminates_class3B {V : Type*} [Fintype V] [DecidableEq V]
    (D : Case1AtiData)
    (hcov : ∀ (a b c : Fin 27), a < b → b < c →
      (∀ t : Fin 6,
        (D.atiShift t a).isSome.toNat + (D.atiShift t b).isSome.toNat +
          (D.atiShift t c).isSome.toNat = 1) →
      ∀ (m₀₁ m₁₂ : ZMod 3),
        ∃ (ra rb rc : Fin 27) (rm₀₁ rm₁₂ : ZMod 3) (w : AtiAutWitness D) (p : Equiv.Perm (Fin 3)),
          (∀ i : Fin 3, w.σ (![a, b, c] (p i)) = ![ra, rb, rc] i) ∧
          mapShift w.conj w.φI (holonomyZeroShiftMat m₀₁ m₁₂ (p 0) (p 1))
              (![a, b, c] (p 0)) (![a, b, c] (p 1)) = rm₀₁ ∧
          mapShift w.conj w.φI (holonomyZeroShiftMat m₀₁ m₁₂ (p 1) (p 2))
              (![a, b, c] (p 1)) (![a, b, c] (p 2)) = rm₁₂ ∧
          ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (g' : G' ≃g G')
            (F' : P3Case1Frame G' g'),
            IsConway99 G' → g' ^ 3 = 1 → RealizesAtiData F' D →
            ¬ RealizesGaugedClass3B F' ra rb rc rm₀₁ rm₁₂)
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : G ≃g G) (F : P3Case1Frame G g)
    (hG : IsConway99 G) (hg3 : g ^ 3 = 1) (hD : RealizesAtiData F D) :
    ¬ ∃ H : Finset V, Nonempty (G.induce (H : Set V) ≃g rook3) ∧
      (∀ x ∈ H, g x ∈ H) ∧ (∀ x ∈ H, ¬ G.Adj x (g x)) := by
  intro hex
  obtain ⟨u₀, u₁, u₂, h01, h12, h02⟩ := (class3B_iff_q2_triangle hG F hg3).mp hex
  have hsort : ∃ a b c : Fin 27, a < b ∧ b < c ∧
      (F.q2IGraph hg3).Adj a b ∧ (F.q2IGraph hg3).Adj b c ∧ (F.q2IGraph hg3).Adj a c := by
    have h01ne : u₀ ≠ u₁ := h01.1
    have h12ne : u₁ ≠ u₂ := h12.1
    have h02ne : u₀ ≠ u₂ := h02.1
    rcases lt_or_gt_of_ne h01ne with h_01 | h_10
    · rcases lt_or_gt_of_ne h12ne with h_12 | h_21
      · exact ⟨u₀, u₁, u₂, h_01, h_12, h01, h12, h02⟩
      · rcases lt_or_gt_of_ne h02ne with h_02 | h_20
        · exact ⟨u₀, u₂, u₁, h_02, h_21, h02, h12.symm, h01⟩
        · exact ⟨u₂, u₀, u₁, h_20, h_01, h02.symm, h01, h12.symm⟩
    · rcases lt_or_gt_of_ne h02ne with h_02 | h_20
      · exact ⟨u₁, u₀, u₂, h_10, h_02, h01.symm, h02, h12⟩
      · rcases lt_or_gt_of_ne h12ne with h_12 | h_21
        · exact ⟨u₁, u₂, u₀, h_12, h_20, h12, h02.symm, h01.symm⟩
        · exact ⟨u₂, u₁, u₀, h_21, h_10, h12.symm, h01.symm, h02.symm⟩
  obtain ⟨a, b, c, hab_lt, hbc_lt, hab, hbc, hac⟩ := hsort
  have hx_card : ∀ (t : Fin 6) (u : Fin 27),
      (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert t 0) (F.iVert u s)).card =
        (D.atiShift t u).isSome.toNat := by
    intro t u
    cases hati : D.atiShift t u with
    | none =>
      have hemp : (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert t 0) (F.iVert u s)) = ∅ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [hD.ti_adj, hati]
        simp
      rw [hemp]; rfl
    | some s₀ =>
      have hsing :
          (Finset.univ.filter fun s : Fin 3 => G.Adj (F.tVert t 0) (F.iVert u s)) = {toFin3 s₀} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [hD.ti_adj, hati, ofFin3_zero, sub_zero]
        simp only [Option.some.injEq]
        exact ⟨fun h => by rw [h, toFin3_ofFin3], fun h => by rw [h, ofFin3_toFin3]⟩
      rw [hsing, Finset.card_singleton]; rfl
  have hxsum : ∀ t : Fin 6,
      (D.atiShift t a).isSome.toNat + (D.atiShift t b).isSome.toNat +
        (D.atiShift t c).isSome.toNat = 1 := by
    intro t
    have h1 := q2_triangle_x_row_sum_eq_one hG F hg3 hab hbc hac t
    rw [hx_card t a, hx_card t b, hx_card t c] at h1
    exact h1
  obtain ⟨⟨m₀₁, m₁₂⟩, h3B, _⟩ := exists_gaugedClass3B_of_q2_triangle hG F hg3 hab hbc hac
  obtain ⟨ra, rb, rc, rm₀₁, rm₁₂, w, p, himg, hm01, hm12, hrep_unsat⟩ :=
    hcov a b c hab_lt hbc_lt hxsum m₀₁ m₁₂
  exact w3g_unsat_soundness D w p himg hm01 hm12 hrep_unsat G g F hG hg3 hD h3B

end L23Class3BGauge

end Graphs.Conway99
