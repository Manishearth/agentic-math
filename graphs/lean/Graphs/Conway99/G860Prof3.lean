import Graphs.Conway99.G8915SpectralKernel
import Graphs.Conway99.Q3Profile
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional Refutation of `g8[860]` (Wagner Graph `V₈`) Outer Profile 3 (`p₃ = 0`)

Formalizes Wave 35 `asym`'s unconditional (`df = 56`, zero `#L₂(3) = 0` assumption, zero symmetry
assumption, pure `ℤ`, zero floating point, zero `ℝ`, zero `native_decide`) refutation of
`g8[860]` Outer Profile 3 (`cert_w35_g860_prof3_refute.json`) inside **ANY** Conway-99 graph
`G = srg(99, 14, 1, 2)` — via **BOTH** the pure-`ℤ` `M₋` spectral mechanism AND an independent
`3`-line combinatorial `18 ≤ 17` refutation:

1. **Wagner Graph `g8[860]` (`V₈`) & Exact `39` Conway-Local Extensions (`g860_valid_ext_cards`):**
   `g8[860]` (atlas mask `15062688`: `3`-regular, triangle-free, `12` edges, `|Aut(V₈)| = 16`)
   has exact `39` Conway-local `1`-vertex extensions: `1` empty, `8` singletons, `20` pairs,
   `8` triples, and `2` quadruples (`Q_A = {1, 2, 5, 6}` and `Q_B = {0, 3, 4, 7}`, each inducing
   `2 K₂`), with `0` extensions of size `≥ 5` and `0` extensions to `L₂(3)`.
2. **Exact `19`-Cell Outer Profile 3 Equivalence (`conway99_g860_prof3_iff_exact_19cells`):**
   For any induced `H ≅ g8[860]` in any `IsConway99 G`, the following are equivalent:
   - `HasG860Profile3 G H e`: both size-`4` attachments `Q_A` and `Q_B` are occupied;
   - `|{w ∉ H | |N(w) ∩ H| = 4}| = 2` (always `≤ 2`);
   - Exact `19`-cell Profile-3 cardinality vector matching `cert_w35_g860_prof3_refute.json`
     (`|W₀| = 17`, `|S_i| = 8` for all `i : Fin 8`, `|P_k| = 1` for all `8` cross-edges,
     `|Q_A| = |Q_B| = 1`, all other `20` extensions empty — `5`-class histogram
     `[17 W₀, 64 S₆₄, 8 P₈, 0 T₃, 2 Q₂]`, `jcnt = [(2996, 17), (4106, 64), (5093, 8), (5301, 2)]`).
3. **Exact `5 × 5` Coarse Directed Edge Matrix `E₅(t)` & Pure-`ℤ` Spectral `M₋` Refutation
   (`conway99_g860_prof3_edgeMatrix5`, `conway99_g860_prof3_mminus_5class`,
   `conway99_g860_prof3_spectral_refutation`):**
   Using only `H`-pair common-neighbor counts & degrees (without `cn(u_A, u_B) = 2`), every entry
   of the `5 × 5` directed edge matrix on `(H: 8, S₆₄: 64, P₈: 8, Q₂: 2, W₀: 17)` is determined by
   the single non-negative integer `t = e(P₈, P₈)`:
   `9 (3 wᵀ D w - wᵀ E₅(t) w) + (dᵀ w)² = gap₀(w) - 18 t (2 w₁ - w₂ - w₄)²`.
   Refutes Profile 3 via **three** explicit pure-`ℤ` Rayleigh witnesses:
   - Minimal `{-1, 0, +1}` witness `w = [0, 1, 0, -1, 0]` (`1_{S₆₄} - 1_{Q₂}`): `-134 - 72 t < 0`;
   - Minimal zero-sum witness `w = [-1, 1, -2, -3, -2]`: `-342 - 648 t < 0` (`3 q - a = -38 - 72 t`);
   - Exact `Aut(V₈)`-symmetrized Wave-35 cert vector `w = [269, 711, -297, -2000, -1454]`
     (verified by `decide` to equal `(1/2) ∑_{σ ∈ orb(v_int)} σ · v_int` for the literal `27`-entry
     `v_int` of `cert_w35_g860_prof3_refute.json`): `-452,439,104 - 181,222,722 t < 0`!
4. **Independent `3`-Line Combinatorial `18 ≤ 17` Refutation & Headline Corollary
   (`conway99_g860_prof3_combinatorial_refutation`, `conway99_g860_no_prof3_and_deg4_le_one`):**
   Independently proves `18 = |(N(u_A) ∩ W₀) ∪ (N(u_B) ∩ W₀)| ≤ |W₀| = 17` (from `|N(u_A) ∩ W₀| = 10`,
   `|N(u_B) ∩ W₀| = 10`, `u_A ≁ u_B`, `|N(u_A) ∩ N(u_B) ∩ W₀| = 2`), yielding unconditionally
   `p₃ = 0` and **`|{w ∉ H | |N(w) ∩ H| = 4}| ≤ 1`** for every induced `g8[860]` in Conway-99.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Pure `Fin 8` Combinatorics of `g8[860]` (Wagner Graph `V₈`) -/

section G860Defs

/-- Adjacency predicate of `g8[860]` (Wagner graph `V₈`, atlas mask `15062688`):
`12` edges `{(0,5), (0,6), (0,7), (1,4), (1,6), (1,7), (2,3), (2,5), (2,7), (3,4), (3,6), (4,5)}`. -/
def g860AdjBool (i j : Fin 8) : Bool :=
  match i.val, j.val with
  | 0, 5 | 5, 0 | 0, 6 | 6, 0 | 0, 7 | 7, 0 => true
  | 1, 4 | 4, 1 | 1, 6 | 6, 1 | 1, 7 | 7, 1 => true
  | 2, 3 | 3, 2 | 2, 5 | 5, 2 | 2, 7 | 7, 2 => true
  | 3, 4 | 4, 3 | 3, 6 | 6, 3 | 4, 5 | 5, 4 => true
  | _, _ => false

/-- The `8`-vertex `3`-regular triangle-free Wagner graph `g8[860] = V₈`. -/
def g860 : SimpleGraph (Fin 8) where
  Adj i j := g860AdjBool i j = true
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i h => by revert i h; decide⟩

instance : DecidableRel g860.Adj := fun i j => by
  unfold g860; infer_instance

/-- First size-`4` valid attachment `Q_A = {1, 2, 5, 6}` (induces `2 K₂`: `(1, 6)` and `(2, 5)`). -/
def g860QuadA : Finset (Fin 8) := {1, 2, 5, 6}

/-- Second size-`4` valid attachment `Q_B = {0, 3, 4, 7}` (induces `2 K₂`: `(0, 7)` and `(3, 4)`). -/
def g860QuadB : Finset (Fin 8) := {0, 3, 4, 7}

/-- Explicit endpoint pairs of the `8` cross-edges between `Q_A` and `Q_B` (with `fst ∈ Q_A`,
`snd ∈ Q_B`). -/
def g860CrossEdgePair (k : Fin 8) : Fin 8 × Fin 8 :=
  match k.val with
  | 0 => (5, 0)
  | 1 => (6, 0)
  | 2 => (1, 4)
  | 3 => (1, 7)
  | 4 => (2, 3)
  | 5 => (2, 7)
  | 6 => (6, 3)
  | _ => (5, 4)

/-- The `8` cross-edge `2`-element attachment subsets of `g8[860]`. -/
def g860CrossEdge8 (k : Fin 8) : Finset (Fin 8) :=
  {(g860CrossEdgePair k).1, (g860CrossEdgePair k).2}

/-- Conway-local `1`-vertex extension validity predicate on `g8[860]`:
1. every distinct pair `u, v ∈ S` has `cn_{g860}(u, v) < λ` (if `u ~ v`) or `< μ` (if `u ≁ v`);
2. every `u ∈ S` has at most `1` neighbor inside `S` (`λ = 1` on the edge `w ~ u`). -/
abbrev g860IsValidExt (S : Finset (Fin 8)) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
    (g860.neighborFinset u ∩ g860.neighborFinset v).card < if g860.Adj u v then 1 else 2) ∧
  (∀ u ∈ S, (g860.neighborFinset u ∩ S).card ≤ 1)

/-- Explicit `39`-element finset `P(Q_A) ∪ P(Q_B) ∪ CrossEdges_8` of all Conway-local valid
extensions of `g8[860]`. -/
def g860ValidExt39 : Finset (Finset (Fin 8)) :=
  g860QuadA.powerset ∪ g860QuadB.powerset ∪ Finset.univ.image g860CrossEdge8

/-- Exact Profile-3 cell size vector across all `2⁸ = 256` subsets of `Fin 8` (matching
`cert_w35_g860_prof3_refute.json`'s `19` active cells `[17, 8⁸, 1⁸, 1²]` and `0` elsewhere). -/
def g860Prof3CellSize (S : Finset (Fin 8)) : ℕ :=
  if S = ∅ then 17
  else if S.card = 1 then 8
  else if S ∈ Finset.univ.image g860CrossEdge8 then 1
  else if S = g860QuadA ∨ S = g860QuadB then 1
  else 0

/-- Exact `27`-entry integer Rayleigh vector `v_int` from Wave 35's
`cert_w35_g860_prof3_refute.json` (`8` `H₈` coords + `19` Profile-3 outer cells ordered
`∅, {0}, {1}, {2}, {3}, {2,3}, {4}, {1,4}, {5}, {0,5}, {4,5}, {6}, {0,6}, {3,6}, Q_A, {7}, {1,7}, {2,7}, Q_B`). -/
def g860CertVInt27 (i : Fin 27) : ℤ :=
  match i.val with
  | 0  => 153
  | 1  => 116
  | 2  => 153
  | 3  => 116
  | 4  => 116
  | 5  => 153
  | 6  => 116
  | 7  => 153
  | 8  => -727
  | 9  => 386
  | 10 => 325
  | 11 => 386
  | 12 => 325
  | 13 => -93
  | 14 => 325
  | 15 => -82
  | 16 => 386
  | 17 => -326
  | 18 => -93
  | 19 => 325
  | 20 => -93
  | 21 => -82
  | 22 => -1000
  | 23 => 386
  | 24 => -93
  | 25 => -326
  | _  => -1000

/-- Ordered list of the `19` active Profile-3 cells matching `g860CertVInt27 (8 + a)`. -/
def g860CertCell19 (a : Fin 19) : Finset (Fin 8) :=
  match a.val with
  | 0  => ∅
  | 1  => {0}
  | 2  => {1}
  | 3  => {2}
  | 4  => {3}
  | 5  => {2, 3}
  | 6  => {4}
  | 7  => {1, 4}
  | 8  => {5}
  | 9  => {0, 5}
  | 10 => {4, 5}
  | 11 => {6}
  | 12 => {0, 6}
  | 13 => {3, 6}
  | 14 => g860QuadA
  | 15 => {7}
  | 16 => {1, 7}
  | 17 => {2, 7}
  | _  => g860QuadB

/-- Four explicit automorphisms `σ₀, σ₁, σ₂, σ₃ ∈ Aut(g8[860])` representing the `4`-element
`Aut(V₈)`-orbit of `g860CertVInt27` (summing pointwise to `2 · [269, 711, -297, -2000, -1454]`). -/
def g860AutRep4 (r : Fin 4) (u : Fin 8) : Fin 8 :=
  match r.val, u.val with
  | 0, _ => u
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 1 | 1, 3 => 4
  | 1, 4 => 3 | 1, 5 => 6 | 1, 6 => 5 | 1, _ => 7
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 3 | 2, 3 => 2
  | 2, 4 => 5 | 2, 5 => 4 | 2, 6 => 7 | 2, _ => 6
  | _, 0 => 1 | _, 1 => 3 | _, 2 => 0 | _, 3 => 5
  | _, 4 => 2 | _, 5 => 7 | _, 6 => 4 | _, _ => 6

/-- Action of a permutation `σ : Fin 8 → Fin 8` on a `19`-cell index `a : Fin 19` (mapping
`g860CertCell19 a` to its image cell under `σ`). -/
def g860ActCell19 (σ : Fin 8 → Fin 8) (a : Fin 19) : Fin 19 :=
  let img := (g860CertCell19 a).image σ
  if img = g860CertCell19 0 then 0
  else if img = g860CertCell19 1 then 1
  else if img = g860CertCell19 2 then 2
  else if img = g860CertCell19 3 then 3
  else if img = g860CertCell19 4 then 4
  else if img = g860CertCell19 5 then 5
  else if img = g860CertCell19 6 then 6
  else if img = g860CertCell19 7 then 7
  else if img = g860CertCell19 8 then 8
  else if img = g860CertCell19 9 then 9
  else if img = g860CertCell19 10 then 10
  else if img = g860CertCell19 11 then 11
  else if img = g860CertCell19 12 then 12
  else if img = g860CertCell19 13 then 13
  else if img = g860CertCell19 14 then 14
  else if img = g860CertCell19 15 then 15
  else if img = g860CertCell19 16 then 16
  else if img = g860CertCell19 17 then 17
  else 18

private lemma g860_quadA_disjoint_quadB : Disjoint g860QuadA g860QuadB := by decide
private lemma g860_quadA_union_quadB : g860QuadA ∪ g860QuadB = Finset.univ := by decide
private lemma g860_quadA_card : g860QuadA.card = 4 := by decide
private lemma g860_quadB_card : g860QuadB.card = 4 := by decide

private lemma g860_quadA_nonadj_cn (u v : Fin 8) (hu : u ∈ g860QuadA) (hv : v ∈ g860QuadA)
    (hne : u ≠ v) (hna : ¬ g860.Adj u v) :
    (g860.neighborFinset u ∩ g860.neighborFinset v).card = 1 := by
  revert u v hu hv hne hna; decide

private lemma g860_quadB_nonadj_cn (u v : Fin 8) (hu : u ∈ g860QuadB) (hv : v ∈ g860QuadB)
    (hne : u ≠ v) (hna : ¬ g860.Adj u v) :
    (g860.neighborFinset u ∩ g860.neighborFinset v).card = 1 := by
  revert u v hu hv hne hna; decide

private lemma g860_cross_nonadj_cn (u v : Fin 8) (hu : u ∈ g860QuadA) (hv : v ∈ g860QuadB)
    (hna : ¬ g860.Adj u v) :
    (g860.neighborFinset u ∩ g860.neighborFinset v).card = 2 := by
  revert u v hu hv hna; decide

private lemma g860_quadA_each_has_adj (u : Fin 8) (hu : u ∈ g860QuadA) :
    ∃ v ∈ g860QuadA, g860.Adj u v := by
  revert u hu; decide

private lemma g860_quadB_each_has_adj (u : Fin 8) (hu : u ∈ g860QuadB) :
    ∃ v ∈ g860QuadB, g860.Adj u v := by
  revert u hu; decide

private lemma g860_quadB_two_in_quadA (u : Fin 8) (hu : u ∈ g860QuadB) :
    (g860.neighborFinset u ∩ g860QuadA).card = 2 := by
  revert u hu; decide

private lemma g860_quadA_two_in_quadB (u : Fin 8) (hu : u ∈ g860QuadA) :
    (g860.neighborFinset u ∩ g860QuadB).card = 2 := by
  revert u hu; decide

private lemma g860_crossEdge8_spec :
    (∀ k : Fin 8, (g860CrossEdgePair k).1 ∈ g860QuadA ∧ (g860CrossEdgePair k).2 ∈ g860QuadB ∧
      g860.Adj (g860CrossEdgePair k).1 (g860CrossEdgePair k).2) ∧
    (∀ a b : Fin 8, a ∈ g860QuadA → b ∈ g860QuadB → g860.Adj a b →
      ∃ k : Fin 8, g860CrossEdge8 k = {a, b}) ∧
    Function.Injective g860CrossEdge8 ∧
    (∀ u : Fin 8, (Finset.univ.filter fun k : Fin 8 => u ∈ g860CrossEdge8 k).card = 2) ∧
    (∀ k : Fin 8, (g860CrossEdge8 k).card = 2) := by
  decide

private lemma g860_quadA_valid_sub {S : Finset (Fin 8)} (hS : S ⊆ g860QuadA) :
    g860IsValidExt S := by
  have hp : ∀ u ∈ g860QuadA, ∀ v ∈ g860QuadA, u ≠ v →
      (g860.neighborFinset u ∩ g860.neighborFinset v).card < if g860.Adj u v then 1 else 2 := by
    decide
  have hd : ∀ u ∈ g860QuadA, (g860.neighborFinset u ∩ g860QuadA).card ≤ 1 := by decide
  refine ⟨fun u hu v hv huv => hp u (hS hu) v (hS hv) huv, fun u hu => ?_⟩
  exact le_trans (Finset.card_le_card (Finset.inter_subset_inter_left hS)) (hd u (hS hu))

private lemma g860_quadB_valid_sub {S : Finset (Fin 8)} (hS : S ⊆ g860QuadB) :
    g860IsValidExt S := by
  have hp : ∀ u ∈ g860QuadB, ∀ v ∈ g860QuadB, u ≠ v →
      (g860.neighborFinset u ∩ g860.neighborFinset v).card < if g860.Adj u v then 1 else 2 := by
    decide
  have hd : ∀ u ∈ g860QuadB, (g860.neighborFinset u ∩ g860QuadB).card ≤ 1 := by decide
  refine ⟨fun u hu v hv huv => hp u (hS hu) v (hS hv) huv, fun u hu => ?_⟩
  exact le_trans (Finset.card_le_card (Finset.inter_subset_inter_left hS)) (hd u (hS hu))

private lemma g860_crossEdge8_valid : ∀ k : Fin 8, g860IsValidExt (g860CrossEdge8 k) := by decide

private lemma g860_isValidExt_iff_mem_39 (S : Finset (Fin 8)) :
    g860IsValidExt S ↔ S ∈ g860ValidExt39 := by
  constructor
  · rintro ⟨hpair, hdeg1⟩
    simp only [g860ValidExt39, Finset.mem_union, Finset.mem_powerset, Finset.mem_image,
      Finset.mem_univ, true_and]
    by_cases hA : S ⊆ g860QuadA
    · exact Or.inl (Or.inl hA)
    · by_cases hB : S ⊆ g860QuadB
      · exact Or.inl (Or.inr hB)
      · right
        have hnotA : ∃ b ∈ S, b ∉ g860QuadA := Finset.not_subset.mp hA
        have hnotB : ∃ a ∈ S, a ∉ g860QuadB := Finset.not_subset.mp hB
        obtain ⟨b, hbS, hbNotA⟩ := hnotA
        obtain ⟨a, haS, haNotB⟩ := hnotB
        have haA : a ∈ g860QuadA :=
          (Finset.mem_union.mp (by rw [g860_quadA_union_quadB]; exact Finset.mem_univ a)).resolve_right haNotB
        have hbB : b ∈ g860QuadB :=
          (Finset.mem_union.mp (by rw [g860_quadA_union_quadB]; exact Finset.mem_univ b)).resolve_left hbNotA
        have hcross_adj : ∀ x ∈ S, ∀ y ∈ S, x ∈ g860QuadA → y ∈ g860QuadB → g860.Adj x y := by
          intro x hx y hy hxA hyB
          by_contra hna
          have hxy : x ≠ y := fun h => Finset.disjoint_left.mp g860_quadA_disjoint_quadB hxA (h ▸ hyB)
          have hlt := hpair x hx y hy hxy
          rw [ite_eq_right hna, g860_cross_nonadj_cn x y hxA hyB hna] at hlt
          omega
        have hab : g860.Adj a b := hcross_adj a haS b hbS haA hbB
        have hSab : S = {a, b} := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hxS
            have hx_or : x ∈ g860QuadA ∨ x ∈ g860QuadB :=
              Finset.mem_union.mp (by rw [g860_quadA_union_quadB]; exact Finset.mem_univ x)
            rcases hx_or with hxA | hxB
            · left
              have hxb : g860.Adj x b := hcross_adj x hxS b hbS hxA hbB
              exact Finset.card_le_one.mp (hdeg1 b hbS) x
                (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset g860 _ _).mpr hxb.symm, hxS⟩)
                a
                (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset g860 _ _).mpr hab.symm, haS⟩)
            · right
              have hax : g860.Adj a x := hcross_adj a haS x hxS haA hxB
              exact Finset.card_le_one.mp (hdeg1 a haS) x
                (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset g860 _ _).mpr hax, hxS⟩)
                b
                (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset g860 _ _).mpr hab, hbS⟩)
          · rintro (rfl | rfl) <;> assumption
        obtain ⟨k, hk⟩ := g860_crossEdge8_spec.2.1 a b haA hbB hab
        exact ⟨k, hk.trans hSab.symm⟩
  · intro hm
    simp only [g860ValidExt39, Finset.mem_union, Finset.mem_powerset, Finset.mem_image,
      Finset.mem_univ, true_and] at hm
    rcases hm with (hA | hB) | ⟨k, rfl⟩
    · exact g860_quadA_valid_sub hA
    · exact g860_quadB_valid_sub hB
    · exact g860_crossEdge8_valid k

private lemma g860_filter_isValidExt_eq_39 :
    Finset.univ.filter g860IsValidExt = g860ValidExt39 := by
  ext S; simp [g860_isValidExt_iff_mem_39]

/-- **Exact `g8[860]` (`V₈`) Structural, Valid-Extension (`39`), & Wave-35 Cert Symmetrization Theorem:**
1. `g860` is `3`-regular and triangle-free (`12` edges, `24` directed edges);
2. Exactly `39` subsets of `Fin 8` are Conway-local valid extensions: `1` empty, `8` singletons,
   `20` pairs, `8` triples, `2` quadruples (`g860QuadA` and `g860QuadB`), and `0` of size `≥ 5`;
3. `g860AutRep4 0..3` are genuine automorphisms of `g860` preserving the `19` Profile-3 cells,
   and summing `g860CertVInt27` over this `4`-element `Aut(V₈)`-orbit gives **identically**
   `2 · [269, 711, -297, -2000, -1454]` on `(H, S₆₄, P₈, Q₂, W₀)`! -/
theorem g860_valid_ext_cards :
    (∀ u : Fin 8, (g860.neighborFinset u).card = 3) ∧
    (∀ u v : Fin 8, g860.Adj u v → (g860.neighborFinset u ∩ g860.neighborFinset v).card = 0) ∧
    (Finset.univ.filter g860IsValidExt).card = 39 ∧
    (Finset.univ.filter fun S : Finset (Fin 8) => g860IsValidExt S ∧ S.card = 0).card = 1 ∧
    (Finset.univ.filter fun S : Finset (Fin 8) => g860IsValidExt S ∧ S.card = 1).card = 8 ∧
    (Finset.univ.filter fun S : Finset (Fin 8) => g860IsValidExt S ∧ S.card = 2).card = 20 ∧
    (Finset.univ.filter fun S : Finset (Fin 8) => g860IsValidExt S ∧ S.card = 3).card = 8 ∧
    (Finset.univ.filter fun S : Finset (Fin 8) => g860IsValidExt S ∧ S.card = 4).card = 2 ∧
    (∀ S : Finset (Fin 8), g860IsValidExt S → S.card ≤ 4) ∧
    (∀ S : Finset (Fin 8), g860IsValidExt S → S.card = 4 → S = g860QuadA ∨ S = g860QuadB) ∧
    (∀ r : Fin 4, ∀ u v : Fin 8, g860.Adj (g860AutRep4 r u) (g860AutRep4 r v) ↔ g860.Adj u v) ∧
    (∀ r : Fin 4, ∀ a : Fin 19,
      (g860CertCell19 a).image (g860AutRep4 r) = g860CertCell19 (g860ActCell19 (g860AutRep4 r) a)) ∧
    (∀ u : Fin 8, (∑ r : Fin 4, g860CertVInt27 ⟨(g860AutRep4 r u).val, by omega⟩) = 2 * 269) ∧
    (∀ a : Fin 19,
      (∑ r : Fin 4, g860CertVInt27 ⟨8 + (g860ActCell19 (g860AutRep4 r) a).val, by omega⟩) =
        2 * (if (g860CertCell19 a).card = 0 then -1454
             else if (g860CertCell19 a).card = 1 then 711
             else if (g860CertCell19 a).card = 2 then -297
             else -2000)) := by
  have hflt_card : ∀ c : ℕ,
      (Finset.univ.filter fun S : Finset (Fin 8) => g860IsValidExt S ∧ S.card = c) =
      g860ValidExt39.filter fun S => S.card = c := fun c => by
    ext S; simp [g860_isValidExt_iff_mem_39]
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · rw [g860_filter_isValidExt_eq_39]; decide
  · rw [hflt_card 0]; decide
  · rw [hflt_card 1]; decide
  · rw [hflt_card 2]; decide
  · rw [hflt_card 3]; decide
  · rw [hflt_card 4]; decide
  · intro S hS
    have hm := (g860_isValidExt_iff_mem_39 S).mp hS
    simp only [g860ValidExt39, Finset.mem_union, Finset.mem_powerset, Finset.mem_image,
      Finset.mem_univ, true_and] at hm
    rcases hm with (hA | hB) | ⟨k, rfl⟩
    · exact le_trans (Finset.card_le_card hA) (by rw [g860_quadA_card])
    · exact le_trans (Finset.card_le_card hB) (by rw [g860_quadB_card])
    · have hc2 := g860_crossEdge8_spec.2.2.2.2 k; omega
  · intro S hS hc4
    have hm := (g860_isValidExt_iff_mem_39 S).mp hS
    simp only [g860ValidExt39, Finset.mem_union, Finset.mem_powerset, Finset.mem_image,
      Finset.mem_univ, true_and] at hm
    rcases hm with (hA | hB) | ⟨k, rfl⟩
    · exact Or.inl (Finset.eq_of_subset_of_card_le hA (by rw [g860_quadA_card, hc4]))
    · exact Or.inr (Finset.eq_of_subset_of_card_le hB (by rw [g860_quadB_card, hc4]))
    · have hc2 := g860_crossEdge8_spec.2.2.2.2 k; omega

private lemma g860_prof3CellSize_sum :
    (∑ S : Finset (Fin 8), g860Prof3CellSize S) = 91 := by
  have hsub : Finset.univ.image g860CertCell19 ⊆ (Finset.univ : Finset (Finset (Fin 8))) :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · have hinj : Function.Injective g860CertCell19 := by decide
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    decide
  · intro S _ hnot
    by_contra hne0
    have hmem : S ∈ Finset.univ.image g860CertCell19 := by
      dsimp only [g860Prof3CellSize] at hne0
      by_cases h0 : S = ∅
      · subst h0; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      · by_cases hc1 : S.card = 1
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
          exact (by decide : ∀ u : Fin 8, ({u} : Finset (Fin 8)) ∈ Finset.univ.image g860CertCell19) i
        · by_cases hce : S ∈ Finset.univ.image g860CrossEdge8
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hce
            exact (by decide : ∀ j : Fin 8, g860CrossEdge8 j ∈ Finset.univ.image g860CertCell19) k
          · by_cases hq : S = g860QuadA ∨ S = g860QuadB
            · rcases hq with rfl | rfl
              · exact Finset.mem_image.mpr ⟨14, Finset.mem_univ _, rfl⟩
              · exact Finset.mem_image.mpr ⟨18, Finset.mem_univ _, rfl⟩
            · simp [h0, hc1, hce, hq] at hne0
    exact hnot hmem

end G860Defs

/-! ### Section 2: `19`-Cell Outer Profile 3 Characterization in Any Conway-99 Graph -/

section G860Profile3

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Attachment set `N_G(w) ∩ H` pulled back to `Fin 8` along `e : g860 ≃g G.induce H`. -/
def attachSetG860 {H : Finset V} (e : g860 ≃g G.induce (H : Set V)) (w : V) : Finset (Fin 8) :=
  Finset.univ.filter fun i : Fin 8 => G.Adj w (e i).1

/-- Outer vertices `w ∉ H` whose exact attachment set in `H` equals `S : Finset (Fin 8)`. -/
def attachClassG860 (H : Finset V) (e : g860 ≃g G.induce (H : Set V))
    (S : Finset (Fin 8)) : Finset V :=
  (Finset.univ \ H).filter fun w : V => attachSetG860 e w = S

/-- `H ≅ g8[860]` realizes Outer Profile 3 iff both size-`4` attachments `Q_A = {1, 2, 5, 6}` and
`Q_B = {0, 3, 4, 7}` are occupied outside `H`. -/
def HasG860Profile3 (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (e : g860 ≃g G.induce (H : Set V)) : Prop :=
  (attachClassG860 H e g860QuadA).Nonempty ∧ (attachClassG860 H e g860QuadB).Nonempty

/-- The `64`-vertex singleton union `S₆₄ = ⋃_{i : Fin 8} attachClass {i}`. -/
def g860S64Set (H : Finset V) (e : g860 ≃g G.induce (H : Set V)) : Finset V :=
  Finset.univ.biUnion fun i : Fin 8 => attachClassG860 H e {i}

/-- The `8`-vertex cross-edge-mate union `P₈ = ⋃_{k : Fin 8} attachClass (g860CrossEdge8 k)`. -/
def g860P8Set (H : Finset V) (e : g860 ≃g G.induce (H : Set V)) : Finset V :=
  Finset.univ.biUnion fun k : Fin 8 => attachClassG860 H e (g860CrossEdge8 k)

/-- The `2`-vertex quadruple union `Q₂ = attachClass Q_A ∪ attachClass Q_B`. -/
def g860Q2Set (H : Finset V) (e : g860 ≃g G.induce (H : Set V)) : Finset V :=
  attachClassG860 H e g860QuadA ∪ attachClassG860 H e g860QuadB

/-- The `17`-vertex isolated set `W₀ = attachClass ∅`. -/
def g860W0Set (H : Finset V) (e : g860 ≃g G.induce (H : Set V)) : Finset V :=
  attachClassG860 H e ∅

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma g860_card_H {H : Finset V} (e : g860 ≃g G.induce (H : Set V)) : H.card = 8 := by
  have h := Fintype.card_congr e.toEquiv
  simpa using h.symm

private lemma g860_card_attachSet {H : Finset V} (e : g860 ≃g G.induce (H : Set V)) (w : V) :
    (attachSetG860 e w).card = (G.neighborFinset w ∩ H).card := by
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

private lemma g860_cn_in_H {H : Finset V} (e : g860 ≃g G.induce (H : Set V)) (u v : Fin 8) :
    (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1 ∩ H).card =
      (g860.neighborFinset u ∩ g860.neighborFinset v).card := by
  refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨huv, hxH⟩
    rcases Finset.mem_inter.mp huv with ⟨hux, hvx⟩
    have hu' : g860.Adj u (e.symm ⟨x, hxH⟩) := by
      have : (G.induce (H : Set V)).Adj (e u) (e (e.symm ⟨x, hxH⟩)) := by
        simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hux
      exact e.map_rel_iff.mp this
    have hv' : g860.Adj v (e.symm ⟨x, hxH⟩) := by
      have : (G.induce (H : Set V)).Adj (e v) (e (e.symm ⟨x, hxH⟩)) := by
        simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hvx
      exact e.map_rel_iff.mp this
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset g860 _ _).mpr hu',
       (SimpleGraph.mem_neighborFinset g860 _ _).mpr hv'⟩
  · intro x₁ hx₁ x₂ hx₂ h
    have := congrArg (fun y => (e y).1) h
    simpa using this
  · intro k hk
    rcases Finset.mem_inter.mp hk with ⟨huk, hvk⟩
    have hux : G.Adj (e u).1 (e k).1 :=
      e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g860 _ _).mp huk)
    have hvx : G.Adj (e v).1 (e k).1 :=
      e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g860 _ _).mp hvk)
    refine ⟨(e k).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hux,
       (SimpleGraph.mem_neighborFinset G _ _).mpr hvx⟩, (e k).2⟩, by simp⟩

private lemma g860_cn_outer_eq (hG : IsConway99 G) {H : Finset V}
    (e : g860 ≃g G.induce (H : Set V)) {u v : Fin 8} (huv : u ≠ v) :
    ((G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) \ H).card +
      (g860.neighborFinset u ∩ g860.neighborFinset v).card =
      if g860.Adj u v then 1 else 2 := by
  have hpart := Finset.card_sdiff_add_card_inter
    (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) H
  rw [g860_cn_in_H e u v] at hpart
  have hene : (e u).1 ≠ (e v).1 := fun h => huv (e.injective (Subtype.ext h))
  by_cases hadj : g860.Adj u v
  · rw [ite_eq_left hadj]
    have hadjG : G.Adj (e u).1 (e v).1 := e.map_rel_iff.mpr hadj
    rw [hG.srg.adj_common hadjG] at hpart
    exact hpart
  · rw [ite_eq_right hadj]
    have hnaG : ¬ G.Adj (e u).1 (e v).1 := fun h => hadj (e.map_rel_iff.mp h)
    rw [hG.srg.nonadj_common hene hnaG] at hpart
    exact hpart

private lemma g860_attachSet_isValidExt (hG : IsConway99 G) {H : Finset V}
    (e : g860 ≃g G.induce (H : Set V)) {w : V} (hw : w ∉ H) :
    g860IsValidExt (attachSetG860 e w) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    have hwu : G.Adj w (e u).1 := (Finset.mem_filter.mp hu).2
    have hwv : G.Adj w (e v).1 := (Finset.mem_filter.mp hv).2
    have hwm : w ∈ (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) \ H :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwu.symm,
         (SimpleGraph.mem_neighborFinset G _ _).mpr hwv.symm⟩, hw⟩
    have hpos : 0 < ((G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) \ H).card :=
      Finset.card_pos.mpr ⟨w, hwm⟩
    have hsum := g860_cn_outer_eq hG e huv
    omega
  · intro u hu
    have hwu : G.Adj w (e u).1 := (Finset.mem_filter.mp hu).2
    have hsub : (g860.neighborFinset u ∩ attachSetG860 e w).image (fun j => (e j).1) ⊆
        G.neighborFinset w ∩ G.neighborFinset (e u).1 := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_inter.mp hj with ⟨huj, hjw⟩
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hjw).2,
         (SimpleGraph.mem_neighborFinset G _ _).mpr
           (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g860 _ _).mp huj))⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h => e.injective (Subtype.ext h)),
      hG.srg.adj_common hwu] at hle
    exact hle

omit [Fintype V] [DecidableEq V] in
private lemma g860_mem_attachSet_adj {H : Finset V} (e : g860 ≃g G.induce (H : Set V))
    {w : V} {S : Finset (Fin 8)} (hatt : attachSetG860 e w = S) {i : Fin 8} (hi : i ∈ S) :
    G.Adj w (e i).1 := by
  have hm : i ∈ attachSetG860 e w := hatt.symm ▸ hi
  exact (Finset.mem_filter.mp hm).2

private lemma g860_attachClass_quadA_le_one (hG : IsConway99 G) {H : Finset V}
    (e : g860 ≃g G.induce (H : Set V)) :
    (attachClassG860 H e g860QuadA).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
  have h1 : attachSetG860 e w₁ = g860QuadA := (Finset.mem_filter.mp hw₁).2
  have h2 : attachSetG860 e w₂ = g860QuadA := (Finset.mem_filter.mp hw₂).2
  have h1_1 : G.Adj w₁ (e 1).1 := g860_mem_attachSet_adj e h1 (by decide)
  have h1_6 : G.Adj w₁ (e 6).1 := g860_mem_attachSet_adj e h1 (by decide)
  have h2_1 : G.Adj w₂ (e 1).1 := g860_mem_attachSet_adj e h2 (by decide)
  have h2_6 : G.Adj w₂ (e 6).1 := g860_mem_attachSet_adj e h2 (by decide)
  have hadj16 : G.Adj (e 1).1 (e 6).1 := e.map_rel_iff.mpr (by decide : g860.Adj 1 6)
  have hcn1 : (G.neighborFinset (e 1).1 ∩ G.neighborFinset (e 6).1).card ≤ 1 := by
    rw [hG.srg.adj_common hadj16]
  exact Finset.card_le_one.mp hcn1 w₁
    (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h1_1.symm,
      (SimpleGraph.mem_neighborFinset G _ _).mpr h1_6.symm⟩)
    w₂
    (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h2_1.symm,
      (SimpleGraph.mem_neighborFinset G _ _).mpr h2_6.symm⟩)

private lemma g860_attachClass_quadB_le_one (hG : IsConway99 G) {H : Finset V}
    (e : g860 ≃g G.induce (H : Set V)) :
    (attachClassG860 H e g860QuadB).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
  have h1 : attachSetG860 e w₁ = g860QuadB := (Finset.mem_filter.mp hw₁).2
  have h2 : attachSetG860 e w₂ = g860QuadB := (Finset.mem_filter.mp hw₂).2
  have h1_0 : G.Adj w₁ (e 0).1 := g860_mem_attachSet_adj e h1 (by decide)
  have h1_7 : G.Adj w₁ (e 7).1 := g860_mem_attachSet_adj e h1 (by decide)
  have h2_0 : G.Adj w₂ (e 0).1 := g860_mem_attachSet_adj e h2 (by decide)
  have h2_7 : G.Adj w₂ (e 7).1 := g860_mem_attachSet_adj e h2 (by decide)
  have hadj07 : G.Adj (e 0).1 (e 7).1 := e.map_rel_iff.mpr (by decide : g860.Adj 0 7)
  have hcn1 : (G.neighborFinset (e 0).1 ∩ G.neighborFinset (e 7).1).card ≤ 1 := by
    rw [hG.srg.adj_common hadj07]
  exact Finset.card_le_one.mp hcn1 w₁
    (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h1_0.symm,
      (SimpleGraph.mem_neighborFinset G _ _).mpr h1_7.symm⟩)
    w₂
    (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h2_0.symm,
      (SimpleGraph.mem_neighborFinset G _ _).mpr h2_7.symm⟩)

private lemma g860_deg4_eq_q2Set (hG : IsConway99 G) {H : Finset V}
    (e : g860 ≃g G.induce (H : Set V)) :
    ((Finset.univ \ H).filter fun w : V => (G.neighborFinset w ∩ H).card = 4) =
      g860Q2Set H e := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, g860Q2Set,
    Finset.mem_union, attachClassG860]
  constructor
  · rintro ⟨hw, hdeg4⟩
    have hval := g860_attachSet_isValidExt hG e hw
    have hc4 : (attachSetG860 e w).card = 4 := by rw [g860_card_attachSet, hdeg4]
    rcases g860_valid_ext_cards.2.2.2.2.2.2.2.2.2.1 _ hval hc4 with hA | hB
    · exact Or.inl ⟨hw, hA⟩
    · exact Or.inr ⟨hw, hB⟩
  · rintro (⟨hw, hA⟩ | ⟨hw, hB⟩)
    · exact ⟨hw, by rw [← g860_card_attachSet, hA, g860_quadA_card]⟩
    · exact ⟨hw, by rw [← g860_card_attachSet, hB, g860_quadB_card]⟩

private lemma g860_quadA_disjoint_attachClass_quadB {H : Finset V}
    (e : g860 ≃g G.induce (H : Set V)) :
    Disjoint (attachClassG860 H e g860QuadA) (attachClassG860 H e g860QuadB) := by
  rw [Finset.disjoint_left]; intro w h1 h2
  have heq : g860QuadA = g860QuadB :=
    (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
  exact absurd heq (by decide)

/-- **Exact `19`-Cell Outer Profile 3 Equivalence Theorem:**
For **ANY** Conway-99 graph `G` and **ANY** induced `H ≅ g8[860]` (`e : g860 ≃g G.induce H`):
1. `|attachClass Q_A| ≤ 1`, `|attachClass Q_B| ≤ 1`, and `|{w ∉ H | |N(w) ∩ H| = 4}| ≤ 2`;
2. `HasG860Profile3 G H e` (`Q_A` and `Q_B` both occupied)
   ↔ `|{w ∉ H | |N(w) ∩ H| = 4}| = 2`
   ↔ `∀ S : Finset (Fin 8), (attachClassG860 H e S).card = g860Prof3CellSize S` (the exact `19`-cell
     Profile-3 cardinality vector `[17, 8⁸, 1⁸, 1²]` matching `cert_w35_g860_prof3_refute.json`). -/
theorem conway99_g860_prof3_iff_exact_19cells (hG : IsConway99 G) {H : Finset V}
    (e : g860 ≃g G.induce (H : Set V)) :
    (attachClassG860 H e g860QuadA).card ≤ 1 ∧
    (attachClassG860 H e g860QuadB).card ≤ 1 ∧
    ((Finset.univ \ H).filter fun w : V => (G.neighborFinset w ∩ H).card = 4).card ≤ 2 ∧
    (HasG860Profile3 G H e ↔
      ((Finset.univ \ H).filter fun w : V => (G.neighborFinset w ∩ H).card = 4).card = 2) ∧
    (HasG860Profile3 G H e ↔
      ∀ S : Finset (Fin 8), (attachClassG860 H e S).card = g860Prof3CellSize S) := by
  have hA1 := g860_attachClass_quadA_le_one hG e
  have hB1 := g860_attachClass_quadB_le_one hG e
  have hdeg4_card : ((Finset.univ \ H).filter fun w : V => (G.neighborFinset w ∩ H).card = 4).card =
      (attachClassG860 H e g860QuadA).card + (attachClassG860 H e g860QuadB).card := by
    rw [g860_deg4_eq_q2Set hG e, g860Q2Set,
      Finset.card_union_of_disjoint (g860_quadA_disjoint_attachClass_quadB e)]
  have hdeg4_le2 : ((Finset.univ \ H).filter fun w : V => (G.neighborFinset w ∩ H).card = 4).card ≤ 2 := by
    omega
  have hiff_deg4 : HasG860Profile3 G H e ↔
      ((Finset.univ \ H).filter fun w : V => (G.neighborFinset w ∩ H).card = 4).card = 2 := by
    rw [hdeg4_card, HasG860Profile3, ← Finset.card_pos, ← Finset.card_pos]
    omega
  have hiff_19 : HasG860Profile3 G H e ↔
      ∀ S : Finset (Fin 8), (attachClassG860 H e S).card = g860Prof3CellSize S := by
    constructor
    · rintro ⟨⟨uA, huA⟩, ⟨uB, huB⟩⟩
      have huA_out : uA ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp huA).1).2
      have huA_att : attachSetG860 e uA = g860QuadA := (Finset.mem_filter.mp huA).2
      have huB_out : uB ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp huB).1).2
      have huB_att : attachSetG860 e uB = g860QuadB := (Finset.mem_filter.mp huB).2
      have hno_pairA : ∀ w ∉ H, w ≠ uA → ∀ i ∈ attachSetG860 e w, ∀ j ∈ attachSetG860 e w,
          i ∈ g860QuadA → j ∈ g860QuadA → i = j := by
        intro w hw hne i hi j hj hiA hjA
        by_contra hij
        have hwi : G.Adj w (e i).1 := (Finset.mem_filter.mp hi).2
        have hwj : G.Adj w (e j).1 := (Finset.mem_filter.mp hj).2
        have huAi : G.Adj uA (e i).1 := g860_mem_attachSet_adj e huA_att hiA
        have huAj : G.Adj uA (e j).1 := g860_mem_attachSet_adj e huA_att hjA
        have hsub : ({w, uA} : Finset V) ⊆
            (G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1) \ H := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwi.symm,
               (SimpleGraph.mem_neighborFinset G _ _).mpr hwj.symm⟩, hw⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr huAi.symm,
               (SimpleGraph.mem_neighborFinset G _ _).mpr huAj.symm⟩, huA_out⟩
        have hge2 : 2 ≤ ((G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1) \ H).card := by
          calc 2 = ({w, uA} : Finset V).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card hsub
        have hsum := g860_cn_outer_eq hG e hij
        by_cases hadj : g860.Adj i j
        · rw [ite_eq_left hadj] at hsum; omega
        · rw [ite_eq_right hadj, g860_quadA_nonadj_cn i j hiA hjA hij hadj] at hsum; omega
      have hno_pairB : ∀ w ∉ H, w ≠ uB → ∀ i ∈ attachSetG860 e w, ∀ j ∈ attachSetG860 e w,
          i ∈ g860QuadB → j ∈ g860QuadB → i = j := by
        intro w hw hne i hi j hj hiB hjB
        by_contra hij
        have hwi : G.Adj w (e i).1 := (Finset.mem_filter.mp hi).2
        have hwj : G.Adj w (e j).1 := (Finset.mem_filter.mp hj).2
        have huBi : G.Adj uB (e i).1 := g860_mem_attachSet_adj e huB_att hiB
        have huBj : G.Adj uB (e j).1 := g860_mem_attachSet_adj e huB_att hjB
        have hsub : ({w, uB} : Finset V) ⊆
            (G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1) \ H := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwi.symm,
               (SimpleGraph.mem_neighborFinset G _ _).mpr hwj.symm⟩, hw⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr huBi.symm,
               (SimpleGraph.mem_neighborFinset G _ _).mpr huBj.symm⟩, huB_out⟩
        have hge2 : 2 ≤ ((G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1) \ H).card := by
          calc 2 = ({w, uB} : Finset V).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card hsub
        have hsum := g860_cn_outer_eq hG e hij
        by_cases hadj : g860.Adj i j
        · rw [ite_eq_left hadj] at hsum; omega
        · rw [ite_eq_right hadj, g860_quadB_nonadj_cn i j hiB hjB hij hadj] at hsum; omega
      have hno_cross_nonadj : ∀ w ∉ H, ∀ i ∈ attachSetG860 e w, ∀ j ∈ attachSetG860 e w,
          i ∈ g860QuadA → j ∈ g860QuadB → g860.Adj i j := by
        intro w hw i hi j hj hiA hjB
        by_contra hna
        have hij : i ≠ j := fun h =>
          Finset.disjoint_left.mp g860_quadA_disjoint_quadB hiA (h ▸ hjB)
        have hwi : G.Adj w (e i).1 := (Finset.mem_filter.mp hi).2
        have hwj : G.Adj w (e j).1 := (Finset.mem_filter.mp hj).2
        have hwm : w ∈ (G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1) \ H :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwi.symm,
             (SimpleGraph.mem_neighborFinset G _ _).mpr hwj.symm⟩, hw⟩
        have hpos : 0 < ((G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1) \ H).card :=
          Finset.card_pos.mpr ⟨w, hwm⟩
        have hsum := g860_cn_outer_eq hG e hij
        rw [ite_eq_right hna, g860_cross_nonadj_cn i j hiA hjB hna] at hsum
        omega
      have hall_in_19 : ∀ w ∉ H, g860Prof3CellSize (attachSetG860 e w) ≠ 0 := by
        intro w hw
        by_cases h1 : w = uA
        · subst h1; rw [huA_att]; decide
        · by_cases h2 : w = uB
          · subst h2; rw [huB_att]; decide
          · set S := attachSetG860 e w
            have hA_le1 : (S ∩ g860QuadA).card ≤ 1 :=
              Finset.card_le_one.mpr fun i hi j hj =>
                hno_pairA w hw h1 i (Finset.mem_inter.mp hi).1 j (Finset.mem_inter.mp hj).1
                  (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2
            have hB_le1 : (S ∩ g860QuadB).card ≤ 1 :=
              Finset.card_le_one.mpr fun i hi j hj =>
                hno_pairB w hw h2 i (Finset.mem_inter.mp hi).1 j (Finset.mem_inter.mp hj).1
                  (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2
            have hS_union : S = (S ∩ g860QuadA) ∪ (S ∩ g860QuadB) := by
              rw [← Finset.inter_union_distrib_left, g860_quadA_union_quadB, Finset.inter_univ]
            rcases Finset.eq_empty_or_nonempty (S ∩ g860QuadA) with hAe | ⟨a, ha⟩ <;>
              rcases Finset.eq_empty_or_nonempty (S ∩ g860QuadB) with hBe | ⟨b, hb⟩
            · have hSe : S = ∅ := by rw [hS_union, hAe, hBe, Finset.union_empty]
              rw [hSe]; decide
            · have hBeq : S ∩ g860QuadB = {b} :=
                Finset.eq_singleton_iff_unique_mem.mpr ⟨hb, fun x hx =>
                  Finset.card_le_one.mp hB_le1 x hx b hb⟩
              have hS1 : S = {b} := by rw [hS_union, hAe, hBeq, Finset.empty_union]
              rw [hS1]; dsimp only [g860Prof3CellSize]
              have hne0 : ({b} : Finset (Fin 8)) ≠ ∅ := (Finset.singleton_nonempty b).ne_empty
              simp [hne0]
            · have hAeq : S ∩ g860QuadA = {a} :=
                Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun x hx =>
                  Finset.card_le_one.mp hA_le1 x hx a ha⟩
              have hS1 : S = {a} := by rw [hS_union, hAeq, hBe, Finset.union_empty]
              rw [hS1]; dsimp only [g860Prof3CellSize]
              have hne0 : ({a} : Finset (Fin 8)) ≠ ∅ := (Finset.singleton_nonempty a).ne_empty
              simp [hne0]
            · have hAeq : S ∩ g860QuadA = {a} :=
                Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun x hx =>
                  Finset.card_le_one.mp hA_le1 x hx a ha⟩
              have hBeq : S ∩ g860QuadB = {b} :=
                Finset.eq_singleton_iff_unique_mem.mpr ⟨hb, fun x hx =>
                  Finset.card_le_one.mp hB_le1 x hx b hb⟩
              have hSab : S = {a, b} := by
                rw [hS_union, hAeq, hBeq]; ext x; simp
              have hadj : g860.Adj a b :=
                hno_cross_nonadj w hw a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
                  (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2
              obtain ⟨k, hk⟩ := g860_crossEdge8_spec.2.1 a b
                (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2 hadj
              rw [hSab, ← hk]
              have hmem : g860CrossEdge8 k ∈ Finset.univ.image g860CrossEdge8 :=
                Finset.mem_image_of_mem _ (Finset.mem_univ k)
              have hc2 : (g860CrossEdge8 k).card = 2 := g860_crossEdge8_spec.2.2.2.2 k
              dsimp only [g860Prof3CellSize]
              have hne0 : g860CrossEdge8 k ≠ ∅ := fun h0 => by rw [h0] at hc2; simp at hc2
              have hne1 : (g860CrossEdge8 k).card ≠ 1 := by omega
              simp [hne0, hne1, hmem]
      have hcard_QA : (attachClassG860 H e g860QuadA).card = 1 := by
        have hpos : 0 < (attachClassG860 H e g860QuadA).card := Finset.card_pos.mpr ⟨uA, huA⟩
        omega
      have hcard_QB : (attachClassG860 H e g860QuadB).card = 1 := by
        have hpos : 0 < (attachClassG860 H e g860QuadB).card := Finset.card_pos.mpr ⟨uB, huB⟩
        omega
      have hcard_cross : ∀ k : Fin 8, (attachClassG860 H e (g860CrossEdge8 k)).card = 1 := by
        intro k
        set a := (g860CrossEdgePair k).1
        set b := (g860CrossEdgePair k).2
        have hsp := g860_crossEdge8_spec.1 k
        have haA : a ∈ g860QuadA := hsp.1
        have hbB : b ∈ g860QuadB := hsp.2.1
        have hab : g860.Adj a b := hsp.2.2
        have hne_ab : a ≠ b := g860.ne_of_adj hab
        have hcn0 : (g860.neighborFinset a ∩ g860.neighborFinset b).card = 0 :=
          g860_valid_ext_cards.2.1 a b hab
        have houter1 : ((G.neighborFinset (e a).1 ∩ G.neighborFinset (e b).1) \ H).card = 1 := by
          have := g860_cn_outer_eq hG e hne_ab
          rw [ite_eq_left hab, hcn0] at this; omega
        have hce_eq : attachClassG860 H e (g860CrossEdge8 k) =
            (G.neighborFinset (e a).1 ∩ G.neighborFinset (e b).1) \ H := by
          ext w
          simp only [attachClassG860, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
            true_and, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨hw, hatt⟩
            have ha' : G.Adj w (e a).1 := g860_mem_attachSet_adj e hatt (by simp [g860CrossEdge8, a])
            have hb' : G.Adj w (e b).1 := g860_mem_attachSet_adj e hatt (by simp [g860CrossEdge8, b])
            exact ⟨⟨ha'.symm, hb'.symm⟩, hw⟩
          · rintro ⟨⟨hwa, hwb⟩, hw⟩
            refine ⟨hw, ?_⟩
            have hwneA : w ≠ uA := fun h => by
              have hb_in : b ∈ attachSetG860 e w :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb.symm⟩
              rw [h, huA_att] at hb_in
              exact Finset.disjoint_left.mp g860_quadA_disjoint_quadB hb_in hbB
            have hwneB : w ≠ uB := fun h => by
              have ha_in : a ∈ attachSetG860 e w :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa.symm⟩
              rw [h, huB_att] at ha_in
              exact Finset.disjoint_left.mp g860_quadA_disjoint_quadB haA ha_in
            ext x
            simp only [g860CrossEdge8, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx
              have hx_or : x ∈ g860QuadA ∨ x ∈ g860QuadB :=
                Finset.mem_union.mp (by rw [g860_quadA_union_quadB]; exact Finset.mem_univ x)
              rcases hx_or with hxA | hxB
              · exact Or.inl (hno_pairA w hw hwneA x hx a
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa.symm⟩) hxA haA)
              · exact Or.inr (hno_pairB w hw hwneB x hx b
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb.symm⟩) hxB hbB)
            · rintro (rfl | rfl)
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa.symm⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb.symm⟩
        rw [hce_eq, houter1]
      have hcard_zero : ∀ S : Finset (Fin 8), g860Prof3CellSize S = 0 →
          (attachClassG860 H e S).card = 0 := by
        intro S hS0
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun w hw hatt => ?_)
        exact hall_in_19 w (Finset.mem_sdiff.mp hw).2 (hatt ▸ hS0)
      have hcard_sing : ∀ i : Fin 8, (attachClassG860 H e {i}).card = 8 := by
        intro i
        have hnb_out : (G.neighborFinset (e i).1 \ H).card = 11 := by
          have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset (e i).1) H
          have hin : (G.neighborFinset (e i).1 ∩ H).card = 3 := by
            have hbij : (G.neighborFinset (e i).1 ∩ H).card = (g860.neighborFinset i).card := by
              refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
              · intro x hx
                rcases Finset.mem_inter.mp hx with ⟨hix, hxH⟩
                have hadj : (G.induce (H : Set V)).Adj (e i) (e (e.symm ⟨x, hxH⟩)) := by
                  simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hix
                exact (SimpleGraph.mem_neighborFinset g860 _ _).mpr (e.map_rel_iff.mp hadj)
              · intro x₁ hx₁ x₂ hx₂ h; simpa using congrArg (fun y => (e y).1) h
              · intro j hj
                exact ⟨(e j).1, Finset.mem_inter.mpr
                  ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
                    (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g860 _ _).mp hj)),
                   (e j).2⟩, by simp⟩
            rw [hbij, g860_valid_ext_cards.1 i]
          rw [hG.srg.deg (e i).1, hin] at hpart; omega
        have hfiber : G.neighborFinset (e i).1 \ H =
            (Finset.univ.filter fun S : Finset (Fin 8) => i ∈ S).biUnion (attachClassG860 H e) := by
          ext w
          simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_biUnion,
            Finset.mem_filter, Finset.mem_univ, true_and, attachClassG860]
          constructor
          · rintro ⟨hiw, hw⟩
            exact ⟨attachSetG860 e w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiw.symm⟩, hw, rfl⟩
          · rintro ⟨S, hiS, hw, rfl⟩
            exact ⟨(Finset.mem_filter.mp hiS).2.symm, hw⟩
        have hdisj : Set.PairwiseDisjoint
            (↑(Finset.univ.filter fun S : Finset (Fin 8) => i ∈ S) : Set (Finset (Fin 8)))
            (attachClassG860 H e) := by
          intro S₁ _ S₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro w h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hfiber, Finset.card_biUnion hdisj] at hnb_out
        have hsum_split :
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 8) => i ∈ S), (attachClassG860 H e S).card) =
            (attachClassG860 H e {i}).card + 3 := by
          let keep : Finset (Finset (Fin 8)) :=
            insert {i}
              ((Finset.univ.filter fun k : Fin 8 => i ∈ g860CrossEdge8 k).image g860CrossEdge8 ∪
                {if i ∈ g860QuadA then g860QuadA else g860QuadB})
          have hkeep_sub : keep ⊆ Finset.univ.filter (fun S : Finset (Fin 8) => i ∈ S) := by
            intro S hS
            simp only [keep, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
              Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hS ⊢
            rcases hS with rfl | ⟨k, hk, rfl⟩ | rfl
            · exact Finset.mem_singleton_self i
            · exact hk
            · by_cases hiA : i ∈ g860QuadA
              · simp [hiA]
              · simp only [hiA, ↓reduceIte]
                have : i ∈ g860QuadA ∪ g860QuadB := by
                  rw [g860_quadA_union_quadB]; exact Finset.mem_univ i
                exact (Finset.mem_union.mp this).resolve_left hiA
          rw [← Finset.sum_subset hkeep_sub]
          · have hnot1 : ({i} : Finset (Fin 8)) ∉
                (Finset.univ.filter fun k : Fin 8 => i ∈ g860CrossEdge8 k).image g860CrossEdge8 ∪
                  {if i ∈ g860QuadA then g860QuadA else g860QuadB} := by
              simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_singleton, not_or]
              refine ⟨?_, ?_⟩
              · rintro ⟨k, _, hk⟩
                have hc2 := g860_crossEdge8_spec.2.2.2.2 k
                rw [hk, Finset.card_singleton] at hc2; omega
              · intro heq
                by_cases hiA : i ∈ g860QuadA
                · simp only [hiA, ↓reduceIte] at heq
                  have hc4 := g860_quadA_card; rw [← heq, Finset.card_singleton] at hc4; omega
                · simp only [hiA, ↓reduceIte] at heq
                  have hc4 := g860_quadB_card; rw [← heq, Finset.card_singleton] at hc4; omega
            have hdisj2 : Disjoint
                ((Finset.univ.filter fun k : Fin 8 => i ∈ g860CrossEdge8 k).image g860CrossEdge8)
                {if i ∈ g860QuadA then g860QuadA else g860QuadB} := by
              rw [Finset.disjoint_singleton_right]
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              rintro ⟨k, _, hk⟩
              have hc2 := g860_crossEdge8_spec.2.2.2.2 k
              by_cases hiA : i ∈ g860QuadA
              · simp only [hiA, ↓reduceIte] at hk; rw [hk, g860_quadA_card] at hc2; omega
              · simp only [hiA, ↓reduceIte] at hk; rw [hk, g860_quadB_card] at hc2; omega
            rw [Finset.sum_insert hnot1, Finset.sum_union hdisj2, Finset.sum_singleton,
              Finset.sum_image (fun _ _ _ _ h => g860_crossEdge8_spec.2.2.1 h)]
            have hcsum : (∑ k ∈ Finset.univ.filter (fun k : Fin 8 => i ∈ g860CrossEdge8 k),
                (attachClassG860 H e (g860CrossEdge8 k)).card) = 2 := by
              simp_rw [hcard_cross, Finset.sum_const, smul_eq_mul, mul_one,
                g860_crossEdge8_spec.2.2.2.1 i]
            have hqsum : (attachClassG860 H e (if i ∈ g860QuadA then g860QuadA else g860QuadB)).card = 1 := by
              by_cases hiA : i ∈ g860QuadA <;> simp [hiA, hcard_QA, hcard_QB]
            rw [hcsum, hqsum]
          · intro S hS hnot
            refine hcard_zero S ?_
            have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
            have hne0 : S ≠ ∅ := fun h0 => by rw [h0] at hiS; simp at hiS
            have hne1 : S.card ≠ 1 := fun hc1 => by
              obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hc1
              have hij : i = j := Finset.mem_singleton.mp hiS
              subst hij
              exact hnot (Finset.mem_insert_self _ _)
            have hnot_ce : S ∉ Finset.univ.image g860CrossEdge8 := fun hm => by
              obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
              exact hnot (Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩, rfl⟩)))
            have hnot_q : ¬ (S = g860QuadA ∨ S = g860QuadB) := by
              rintro (rfl | rfl)
              · exact hnot (Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [hiS])))
              · have hnotA : i ∉ g860QuadA := fun hiA =>
                  Finset.disjoint_left.mp g860_quadA_disjoint_quadB hiA hiS
                exact hnot (Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [hnotA])))
            dsimp only [g860Prof3CellSize]
            simp [hne0, hne1, hnot_ce, hnot_q]
        omega
      have hcard_empty : (attachClassG860 H e ∅).card = 17 := by
        have htot : (∑ S : Finset (Fin 8), (attachClassG860 H e S).card) = 91 := by
          have hcov : (Finset.univ \ H) = Finset.univ.biUnion (attachClassG860 H e) := by
            ext w; simp [attachClassG860]
          have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Finset (Fin 8))) : Set (Finset (Fin 8)))
              (attachClassG860 H e) := by
            intro S₁ _ S₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro w h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          have h91 : (Finset.univ \ H).card = 91 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ, hG.card_eq,
              g860_card_H e]
          rw [hcov, Finset.card_biUnion hdisj] at h91
          exact h91
        have hrest : ∀ S : Finset (Fin 8), S ≠ ∅ →
            (attachClassG860 H e S).card = g860Prof3CellSize S := by
          intro S hne0
          by_cases hc1 : S.card = 1
          · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
            rw [hcard_sing i]; dsimp only [g860Prof3CellSize]; simp [hne0]
          · by_cases hce : S ∈ Finset.univ.image g860CrossEdge8
            · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hce
              rw [hcard_cross k]; dsimp only [g860Prof3CellSize]; simp [hne0, hc1, hce]
            · by_cases hq : S = g860QuadA ∨ S = g860QuadB
              · rcases hq with rfl | rfl
                · rw [hcard_QA]; decide
                · rw [hcard_QB]; decide
              · have h0 : g860Prof3CellSize S = 0 := by
                  dsimp only [g860Prof3CellSize]; simp [hne0, hc1, hce, hq]
                rw [hcard_zero S h0, h0]
        have hsum_eq : (∑ S ∈ (Finset.univ : Finset (Finset (Fin 8))).erase ∅,
              (attachClassG860 H e S).card) =
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin 8))).erase ∅, g860Prof3CellSize S :=
          Finset.sum_congr rfl fun S hS => hrest S (Finset.mem_erase.mp hS).1
        have h1 := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin 8)))
          (fun S => (attachClassG860 H e S).card) (Finset.mem_univ ∅)
        have h2 := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin 8)))
          g860Prof3CellSize (Finset.mem_univ ∅)
        have h0val : g860Prof3CellSize ∅ = 17 := by decide
        rw [htot] at h1
        rw [g860_prof3CellSize_sum, h0val] at h2
        omega
      intro S
      by_cases h0 : S = ∅
      · subst h0; rw [hcard_empty]; decide
      · by_cases hc1 : S.card = 1
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc1
          rw [hcard_sing i]; dsimp only [g860Prof3CellSize]; simp [h0]
        · by_cases hce : S ∈ Finset.univ.image g860CrossEdge8
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hce
            rw [hcard_cross k]; dsimp only [g860Prof3CellSize]; simp [h0, hc1, hce]
          · by_cases hq : S = g860QuadA ∨ S = g860QuadB
            · rcases hq with rfl | rfl
              · rw [hcard_QA]; decide
              · rw [hcard_QB]; decide
            · have hz : g860Prof3CellSize S = 0 := by
                dsimp only [g860Prof3CellSize]; simp [h0, hc1, hce, hq]
              rw [hcard_zero S hz, hz]
    · intro hall
      refine ⟨Finset.card_pos.mp ?_, Finset.card_pos.mp ?_⟩
      · rw [hall g860QuadA]; decide
      · rw [hall g860QuadB]; decide
  exact ⟨hA1, hB1, hdeg4_le2, hiff_deg4, hiff_19⟩

end G860Profile3

/-! ### Section 3: Exact `5 × 5` Coarse Directed Edge Matrix `E₅(t)` & Pure-`ℤ` Spectral Refutation -/

section G860Spectral5

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Sizes `[8, 64, 8, 2, 17]` of the `5` coarse Profile-3 vertex classes `(H, S₆₄, P₈, Q₂, W₀)`. -/
def g860Cls5Size : Fin 5 → ℕ
  | ⟨0, _⟩ => 8
  | ⟨1, _⟩ => 64
  | ⟨2, _⟩ => 8
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 17

/-- The `5` coarse vertex classes partitioning all `99` vertices under `g8[860]` Profile 3:
`0 ↦ H` (`8`), `1 ↦ S₆₄` (`64`), `2 ↦ P₈` (`8`), `3 ↦ Q₂` (`2`), `4 ↦ W₀` (`17`). -/
def g860Cls5 (H : Finset V) (e : g860 ≃g G.induce (H : Set V)) : Fin 5 → Finset V
  | ⟨0, _⟩ => H
  | ⟨1, _⟩ => g860S64Set H e
  | ⟨2, _⟩ => g860P8Set H e
  | ⟨3, _⟩ => g860Q2Set H e
  | ⟨4, _⟩ => g860W0Set H e

/-- Exact `5 × 5` coarse directed edge-count matrix `E₅(t)` on `(H: 8, S₆₄: 64, P₈: 8, Q₂: 2, W₀: 17)`
parameterized by the single non-negative integer `t = e(P₈, P₈)`. -/
def g860EdgeMatrix5 (t : ℤ) : Fin 5 → Fin 5 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => 24
  | ⟨0, _⟩, ⟨1, _⟩ => 64
  | ⟨0, _⟩, ⟨2, _⟩ => 16
  | ⟨0, _⟩, ⟨3, _⟩ => 8
  | ⟨0, _⟩, ⟨4, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 64
  | ⟨1, _⟩, ⟨1, _⟩ => 640 + 8 * t
  | ⟨1, _⟩, ⟨2, _⟩ => 64 - 4 * t
  | ⟨1, _⟩, ⟨3, _⟩ => 0
  | ⟨1, _⟩, ⟨4, _⟩ => 128 - 4 * t
  | ⟨2, _⟩, ⟨0, _⟩ => 16
  | ⟨2, _⟩, ⟨1, _⟩ => 64 - 4 * t
  | ⟨2, _⟩, ⟨2, _⟩ => 2 * t
  | ⟨2, _⟩, ⟨3, _⟩ => 0
  | ⟨2, _⟩, ⟨4, _⟩ => 32 + 2 * t
  | ⟨3, _⟩, ⟨0, _⟩ => 8
  | ⟨3, _⟩, ⟨1, _⟩ => 0
  | ⟨3, _⟩, ⟨2, _⟩ => 0
  | ⟨3, _⟩, ⟨3, _⟩ => 0
  | ⟨3, _⟩, ⟨4, _⟩ => 20
  | ⟨4, _⟩, ⟨0, _⟩ => 0
  | ⟨4, _⟩, ⟨1, _⟩ => 128 - 4 * t
  | ⟨4, _⟩, ⟨2, _⟩ => 32 + 2 * t
  | ⟨4, _⟩, ⟨3, _⟩ => 20
  | ⟨4, _⟩, ⟨4, _⟩ => 58 + 2 * t

/-- Unnormalized `5`-class Conway-99 `M₋` quadratic form
`9 (3 wᵀ D w - wᵀ E₅(t) w) + (dᵀ w)²` in pure `ℤ`. -/
def g860Prof3MMinus5 (w : Fin 5 → ℤ) (t : ℤ) : ℤ :=
  let S : ℤ := ∑ i : Fin 5, (g860Cls5Size i : ℤ) * w i
  let Q : ℤ := ∑ i : Fin 5, (g860Cls5Size i : ℤ) * (w i * w i)
  let A : ℤ := ∑ i : Fin 5, ∑ j : Fin 5, g860EdgeMatrix5 t i j * (w i * w j)
  9 * (3 * Q - A) + S * S

private lemma sum_fin5_g860 {α : Type*} [AddCommMonoid α] (f : Fin 5 → α) :
    ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [add_assoc]

private lemma g860Prof3MMinus5_expand (w : Fin 5 → ℤ) (t : ℤ) :
    g860Prof3MMinus5 w t =
      9 * (3 * (8 * (w 0 * w 0) + 64 * (w 1 * w 1) + 8 * (w 2 * w 2) +
                2 * (w 3 * w 3) + 17 * (w 4 * w 4)) -
        ((24 * (w 0 * w 0) + 64 * (w 0 * w 1) + 16 * (w 0 * w 2) + 8 * (w 0 * w 3) + 0 * (w 0 * w 4)) +
         (64 * (w 1 * w 0) + (640 + 8 * t) * (w 1 * w 1) + (64 - 4 * t) * (w 1 * w 2) +
           0 * (w 1 * w 3) + (128 - 4 * t) * (w 1 * w 4)) +
         (16 * (w 2 * w 0) + (64 - 4 * t) * (w 2 * w 1) + (2 * t) * (w 2 * w 2) +
           0 * (w 2 * w 3) + (32 + 2 * t) * (w 2 * w 4)) +
         (8 * (w 3 * w 0) + 0 * (w 3 * w 1) + 0 * (w 3 * w 2) + 0 * (w 3 * w 3) + 20 * (w 3 * w 4)) +
         (0 * (w 4 * w 0) + (128 - 4 * t) * (w 4 * w 1) + (32 + 2 * t) * (w 4 * w 2) +
           20 * (w 4 * w 3) + (58 + 2 * t) * (w 4 * w 4)))) +
      (8 * w 0 + 64 * w 1 + 8 * w 2 + 2 * w 3 + 17 * w 4) *
      (8 * w 0 + 64 * w 1 + 8 * w 2 + 2 * w 3 + 17 * w 4) := by
  unfold g860Prof3MMinus5
  rw [sum_fin5_g860, sum_fin5_g860, sum_fin5_g860]
  simp_rw [sum_fin5_g860]
  rfl

private lemma g860Prof3MMinus5_t_linear (w : Fin 5 → ℤ) (t : ℤ) :
    g860Prof3MMinus5 w t =
      g860Prof3MMinus5 w 0 - 18 * t * (2 * w 1 - w 2 - w 4) ^ 2 := by
  rw [g860Prof3MMinus5_expand w t, g860Prof3MMinus5_expand w 0]
  ring

private lemma dirEdgeCount_comm_g860 (A B : Finset V) :
    dirEdgeCount G A B = dirEdgeCount G B A := by
  have hr : ∀ X Y : Finset V,
      dirEdgeCount G X Y = ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then 1 else 0 := fun X Y => by
    unfold dirEdgeCount
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter]; congr 1; ext y
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]; exact and_comm
  rw [hr A B, hr B A, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by simp only [G.adj_comm x y]

private lemma g860_q2_outer_neighbors_in_w0 (hG : IsConway99 G) {H : Finset V}
    (e : g860 ≃g G.induce (H : Set V)) {u : V} (hu : u ∈ g860Q2Set H e) :
    u ∉ H ∧ (G.neighborFinset u ∩ H).card = 4 ∧ G.neighborFinset u \ H ⊆ g860W0Set H e := by
  have hu_out : u ∉ H := by
    rcases Finset.mem_union.mp hu with hA | hB
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hA).1).2
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hB).1).2
  have hu_att : attachSetG860 e u = g860QuadA ∨ attachSetG860 e u = g860QuadB := by
    rcases Finset.mem_union.mp hu with hA | hB
    · exact Or.inl (Finset.mem_filter.mp hA).2
    · exact Or.inr (Finset.mem_filter.mp hB).2
  have hdeg4 : (G.neighborFinset u ∩ H).card = 4 := by
    rw [← g860_card_attachSet e u]
    rcases hu_att with hA | hB
    · rw [hA, g860_quadA_card]
    · rw [hB, g860_quadB_card]
  refine ⟨hu_out, hdeg4, fun w hw => ?_⟩
  rcases Finset.mem_sdiff.mp hw with ⟨huw, hwH⟩
  have hadj_uw : G.Adj u w := (SimpleGraph.mem_neighborFinset G _ _).mp huw
  refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwH⟩, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  have hadj_wi : G.Adj w (e i).1 := (Finset.mem_filter.mp hi).2
  have hcases : (i ∈ attachSetG860 e u → ∃ j ∈ attachSetG860 e u, g860.Adj i j) ∧
      (i ∉ attachSetG860 e u → (g860.neighborFinset i ∩ attachSetG860 e u).card = 2) := by
    rcases hu_att with hA | hB
    · rw [hA]
      refine ⟨g860_quadA_each_has_adj i, fun hiNotA => ?_⟩
      have hiB : i ∈ g860QuadB :=
        (Finset.mem_union.mp (by rw [g860_quadA_union_quadB]; exact Finset.mem_univ i)).resolve_left hiNotA
      exact g860_quadB_two_in_quadA i hiB
    · rw [hB]
      refine ⟨g860_quadB_each_has_adj i, fun hiNotB => ?_⟩
      have hiA : i ∈ g860QuadA :=
        (Finset.mem_union.mp (by rw [g860_quadA_union_quadB]; exact Finset.mem_univ i)).resolve_right hiNotB
      exact g860_quadA_two_in_quadB i hiA
  by_cases hi_u : i ∈ attachSetG860 e u
  · obtain ⟨j, hj_u, hij⟩ := hcases.1 hi_u
    have hui : G.Adj u (e i).1 := (Finset.mem_filter.mp hi_u).2
    have huj : G.Adj u (e j).1 := (Finset.mem_filter.mp hj_u).2
    have heij : G.Adj (e i).1 (e j).1 := e.map_rel_iff.mpr hij
    have hw_ne_ej : w ≠ (e j).1 := fun h => hwH (h ▸ (e j).2)
    have hsub : ({w, (e j).1} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset (e i).1 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj_uw,
          (SimpleGraph.mem_neighborFinset G _ _).mpr hadj_wi.symm⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr huj,
          (SimpleGraph.mem_neighborFinset G _ _).mpr heij⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hw_ne_ej, hG.srg.adj_common hui] at hle
    omega
  · have hna_ui : ¬ G.Adj u (e i).1 := fun h => hi_u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hne_ui : u ≠ (e i).1 := fun h => hu_out (h ▸ (e i).2)
    let inH : Finset V := (g860.neighborFinset i ∩ attachSetG860 e u).image (fun j => (e j).1)
    have hinH_card : inH.card = 2 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => e.injective (Subtype.ext h)),
        hcases.2 hi_u]
    have hw_not_inH : w ∉ inH := fun hm => by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
      exact hwH (hj ▸ (e j).2)
    have hsub : insert w inH ⊆ G.neighborFinset u ∩ G.neighborFinset (e i).1 := by
      intro z hz; simp only [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj_uw,
          (SimpleGraph.mem_neighborFinset G _ _).mpr hadj_wi.symm⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
        rcases Finset.mem_inter.mp hj with ⟨hij, hju⟩
        exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hju).2,
           (SimpleGraph.mem_neighborFinset G _ _).mpr
             (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g860 _ _).mp hij))⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hw_not_inH, hinH_card, hG.srg.nonadj_common hne_ui hna_ui] at hle
    omega

private lemma g860_prof3_cls5_partition (hG : IsConway99 G) {H : Finset V}
    (e : g860 ≃g G.induce (H : Set V)) (hp3 : HasG860Profile3 G H e) :
    (∀ i j : Fin 5, i ≠ j → Disjoint (g860Cls5 H e i) (g860Cls5 H e j)) ∧
    (∀ v : V, ∃ i : Fin 5, v ∈ g860Cls5 H e i) ∧
    (∀ i : Fin 5, (g860Cls5 H e i).card = g860Cls5Size i) ∧
    (∀ v ∈ g860S64Set H e, v ∉ H ∧ (G.neighborFinset v ∩ H).card = 1) ∧
    (∀ v ∈ g860P8Set H e, v ∉ H ∧ (G.neighborFinset v ∩ H).card = 2) ∧
    (∀ v ∈ g860Q2Set H e, v ∉ H ∧ (G.neighborFinset v ∩ H).card = 4) ∧
    (∀ v ∈ g860W0Set H e, v ∉ H ∧ (G.neighborFinset v ∩ H).card = 0) := by
  have h19 := (conway99_g860_prof3_iff_exact_19cells hG e).2.2.2.2.mp hp3
  have hS_deg : ∀ v ∈ g860S64Set H e, v ∉ H ∧ (G.neighborFinset v ∩ H).card = 1 := by
    intro v hv
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    exact ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2,
      by rw [← g860_card_attachSet, (Finset.mem_filter.mp hi).2, Finset.card_singleton]⟩
  have hP_deg : ∀ v ∈ g860P8Set H e, v ∉ H ∧ (G.neighborFinset v ∩ H).card = 2 := by
    intro v hv
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hv
    exact ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hk).1).2,
      by rw [← g860_card_attachSet, (Finset.mem_filter.mp hk).2, g860_crossEdge8_spec.2.2.2.2 k]⟩
  have hQ_deg : ∀ v ∈ g860Q2Set H e, v ∉ H ∧ (G.neighborFinset v ∩ H).card = 4 := fun v hv =>
    let ⟨h1, h2, _⟩ := g860_q2_outer_neighbors_in_w0 hG e hv; ⟨h1, h2⟩
  have hW_deg : ∀ v ∈ g860W0Set H e, v ∉ H ∧ (G.neighborFinset v ∩ H).card = 0 := by
    intro v hv
    exact ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2,
      by rw [← g860_card_attachSet, (Finset.mem_filter.mp hv).2, Finset.card_empty]⟩
  let clsIdx : V → Fin 5 := fun v =>
    if v ∈ H then 0
    else if (G.neighborFinset v ∩ H).card = 1 then 1
    else if (G.neighborFinset v ∩ H).card = 2 then 2
    else if (G.neighborFinset v ∩ H).card = 4 then 3
    else 4
  have hidx : ∀ i : Fin 5, ∀ v ∈ g860Cls5 H e i, clsIdx v = i := by
    intro i v hv
    fin_cases i
    · change v ∈ H at hv; simp [clsIdx, hv]
    · change v ∈ g860S64Set H e at hv
      have h := hS_deg v hv; simp [clsIdx, h.1, h.2]
    · change v ∈ g860P8Set H e at hv
      have h := hP_deg v hv; simp [clsIdx, h.1, h.2]
    · change v ∈ g860Q2Set H e at hv
      have h := hQ_deg v hv; simp [clsIdx, h.1, h.2]
    · change v ∈ g860W0Set H e at hv
      have h := hW_deg v hv; simp [clsIdx, h.1, h.2]
  have hdisj : ∀ i j : Fin 5, i ≠ j → Disjoint (g860Cls5 H e i) (g860Cls5 H e j) := by
    intro i j hij
    rw [Finset.disjoint_left]; intro v hvi hvj
    exact hij ((hidx i v hvi).symm.trans (hidx j v hvj))
  have hcov : ∀ v : V, ∃ i : Fin 5, v ∈ g860Cls5 H e i := by
    intro v
    by_cases hvH : v ∈ H
    · exact ⟨0, hvH⟩
    · set S := attachSetG860 e v
      have hpos : 0 < (attachClassG860 H e S).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvH⟩, rfl⟩⟩
      rw [h19 S] at hpos
      by_cases h0 : S = ∅
      · exact ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvH⟩, h0⟩⟩
      · by_cases hc1 : S.card = 1
        · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
          exact ⟨1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvH⟩, hi⟩⟩⟩
        · by_cases hce : S ∈ Finset.univ.image g860CrossEdge8
          · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hce
            exact ⟨2, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvH⟩, hk.symm⟩⟩⟩
          · by_cases hq : S = g860QuadA ∨ S = g860QuadB
            · rcases hq with hA | hB
              · exact ⟨3, Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvH⟩, hA⟩)⟩
              · exact ⟨3, Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvH⟩, hB⟩)⟩
            · dsimp only [g860Prof3CellSize] at hpos
              simp [h0, hc1, hce, hq] at hpos
  have hcards : ∀ i : Fin 5, (g860Cls5 H e i).card = g860Cls5Size i := by
    intro i
    fin_cases i
    · exact g860_card_H e
    · dsimp only [g860Cls5, g860Cls5Size, g860S64Set]
      rw [Finset.card_biUnion]
      · have hpt : ∀ j : Fin 8, (attachClassG860 H e {j}).card = 8 := fun j => by
          rw [h19 {j}]; dsimp only [g860Prof3CellSize]
          have hne0 : ({j} : Finset (Fin 8)) ≠ ∅ := (Finset.singleton_nonempty j).ne_empty
          simp [hne0]
        simp [hpt]
      · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro w h1 h2
        exact hne (Finset.singleton_injective
          ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    · dsimp only [g860Cls5, g860Cls5Size, g860P8Set]
      rw [Finset.card_biUnion]
      · have hpt : ∀ k : Fin 8, (attachClassG860 H e (g860CrossEdge8 k)).card = 1 := fun k => by
          rw [h19 (g860CrossEdge8 k)]
          have hmem : g860CrossEdge8 k ∈ Finset.univ.image g860CrossEdge8 :=
            Finset.mem_image_of_mem _ (Finset.mem_univ k)
          have hc2 := g860_crossEdge8_spec.2.2.2.2 k
          have hne0 : g860CrossEdge8 k ≠ ∅ := fun h0 => by rw [h0] at hc2; simp at hc2
          have hne1 : (g860CrossEdge8 k).card ≠ 1 := by omega
          dsimp only [g860Prof3CellSize]; simp [hne0, hne1, hmem]
        simp [hpt]
      · intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro w h1 h2
        exact hne (g860_crossEdge8_spec.2.2.1
          ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    · dsimp only [g860Cls5, g860Cls5Size, g860Q2Set]
      rw [Finset.card_union_of_disjoint (g860_quadA_disjoint_attachClass_quadB e),
        h19 g860QuadA, h19 g860QuadB]
      decide
    · dsimp only [g860Cls5, g860Cls5Size, g860W0Set]
      rw [h19 ∅]; decide
  exact ⟨hdisj, hcov, hcards, hS_deg, hP_deg, hQ_deg, hW_deg⟩

/-- Universal `2`-path count from any outer vertex `w ∉ H` into `H` under `g8[860]` Profile 3:
`3 |N(w) ∩ H| + |N(w) ∩ S₆₄| + 2 |N(w) ∩ P₈| + 4 |N(w) ∩ Q₂| = 16 - |N(w) ∩ H|`. -/
private lemma g860_prof3_twoPath_to_H (hG : IsConway99 G) {H : Finset V}
    (e : g860 ≃g G.induce (H : Set V)) (hp3 : HasG860Profile3 G H e) {w : V} (hw : w ∉ H) :
    3 * (G.neighborFinset w ∩ H).card + (G.neighborFinset w ∩ g860S64Set H e).card +
      2 * (G.neighborFinset w ∩ g860P8Set H e).card +
      4 * (G.neighborFinset w ∩ g860Q2Set H e).card +
      (G.neighborFinset w ∩ H).card = 16 := by
  have hpart := g860_prof3_cls5_partition hG e hp3
  have hLHS : (∑ x ∈ H, (G.neighborFinset w ∩ G.neighborFinset x).card) +
      (G.neighborFinset w ∩ H).card = 16 := by
    have hpt : ∀ x ∈ H, (G.neighborFinset w ∩ G.neighborFinset x).card =
        if x ∈ G.neighborFinset w then 1 else 2 := by
      intro x hx
      have hne : w ≠ x := fun h => hw (h ▸ hx)
      by_cases hadj : G.Adj w x
      · simp only [SimpleGraph.mem_neighborFinset, hadj, ↓reduceIte, hG.srg.adj_common hadj]
      · simp only [SimpleGraph.mem_neighborFinset, hadj, ↓reduceIte, hG.srg.nonadj_common hne hadj]
    rw [Finset.sum_congr rfl hpt]
    have hsum_ite : (∑ x ∈ H, if x ∈ G.neighborFinset w then (1 : ℕ) else 2) +
        (G.neighborFinset w ∩ H).card = 2 * H.card := by
      have hsplit : ∀ x ∈ H,
          (if x ∈ G.neighborFinset w then (1 : ℕ) else 2) +
          (if x ∈ G.neighborFinset w then (1 : ℕ) else 0) = 2 := by
        intro x _; by_cases h : x ∈ G.neighborFinset w <;> simp [h]
      have hadd := Finset.sum_congr rfl hsplit
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm] at hadd
      have hcard_int : (∑ x ∈ H, if x ∈ G.neighborFinset w then (1 : ℕ) else 0) =
          (G.neighborFinset w ∩ H).card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext x; simp [and_comm]
      rw [hcard_int] at hadd
      exact hadd
    rw [hsum_ite, g860_card_H e]
  have hswap : (∑ x ∈ H, (G.neighborFinset w ∩ G.neighborFinset x).card) =
      ∑ z ∈ G.neighborFinset w, (G.neighborFinset z ∩ H).card := by
    have h1 : ∀ x ∈ H, (G.neighborFinset w ∩ G.neighborFinset x).card =
        ∑ z ∈ G.neighborFinset w, if G.Adj z x then 1 else 0 := fun x _ => by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext z; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext x; simp [SimpleGraph.mem_neighborFinset, and_comm]
  have hnb_part : G.neighborFinset w =
      Finset.univ.biUnion fun i : Fin 5 => G.neighborFinset w ∩ g860Cls5 H e i := by
    ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    exact ⟨fun hz => let ⟨i, hi⟩ := hpart.2.1 z; ⟨i, hz, hi⟩, fun ⟨_, hz, _⟩ => hz⟩
  have hnb_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5))
      (fun i => G.neighborFinset w ∩ g860Cls5 H e i) := fun i _ j _ hij =>
    (hpart.1 i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
  have hdegH_inH : ∀ z ∈ H, (G.neighborFinset z ∩ H).card = 3 := by
    intro z hz
    set u := e.symm ⟨z, hz⟩
    have hz_eq : z = (e u).1 := by simp [u]
    rw [hz_eq]
    have hbij : (G.neighborFinset (e u).1 ∩ H).card = (g860.neighborFinset u).card := by
      refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hux, hxH⟩
        have hadj : (G.induce (H : Set V)).Adj (e u) (e (e.symm ⟨x, hxH⟩)) := by
          simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hux
        exact (SimpleGraph.mem_neighborFinset g860 _ _).mpr (e.map_rel_iff.mp hadj)
      · intro x₁ hx₁ x₂ hx₂ h; simpa using congrArg (fun y => (e y).1) h
      · intro j hj
        exact ⟨(e j).1, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
            (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g860 _ _).mp hj)),
           (e j).2⟩, by simp⟩
    rw [hbij, g860_valid_ext_cards.1 u]
  rw [hswap] at hLHS
  have hsum_nb : ∑ z ∈ G.neighborFinset w, (G.neighborFinset z ∩ H).card =
      ∑ i : Fin 5, ∑ z ∈ G.neighborFinset w ∩ g860Cls5 H e i, (G.neighborFinset z ∩ H).card := by
    rw [← Finset.sum_biUnion hnb_disj, ← hnb_part]
  rw [hsum_nb, sum_fin5_g860] at hLHS
  have s0 : ∑ z ∈ G.neighborFinset w ∩ g860Cls5 H e 0, (G.neighborFinset z ∩ H).card =
      3 * (G.neighborFinset w ∩ H).card := by
    dsimp only [g860Cls5]
    rw [Finset.sum_congr rfl fun z hz => hdegH_inH z (Finset.mem_inter.mp hz).2,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have s1 : ∑ z ∈ G.neighborFinset w ∩ g860Cls5 H e 1, (G.neighborFinset z ∩ H).card =
      (G.neighborFinset w ∩ g860S64Set H e).card := by
    dsimp only [g860Cls5]
    rw [Finset.sum_congr rfl fun z hz => (hpart.2.2.2.1 z (Finset.mem_inter.mp hz).2).2,
      Finset.sum_const, smul_eq_mul, mul_one]
  have s2 : ∑ z ∈ G.neighborFinset w ∩ g860Cls5 H e 2, (G.neighborFinset z ∩ H).card =
      2 * (G.neighborFinset w ∩ g860P8Set H e).card := by
    dsimp only [g860Cls5]
    rw [Finset.sum_congr rfl fun z hz => (hpart.2.2.2.2.1 z (Finset.mem_inter.mp hz).2).2,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have s3 : ∑ z ∈ G.neighborFinset w ∩ g860Cls5 H e 3, (G.neighborFinset z ∩ H).card =
      4 * (G.neighborFinset w ∩ g860Q2Set H e).card := by
    dsimp only [g860Cls5]
    rw [Finset.sum_congr rfl fun z hz => (hpart.2.2.2.2.2.1 z (Finset.mem_inter.mp hz).2).2,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have s4 : ∑ z ∈ G.neighborFinset w ∩ g860Cls5 H e 4, (G.neighborFinset z ∩ H).card = 0 := by
    dsimp only [g860Cls5]
    rw [Finset.sum_congr rfl fun z hz => (hpart.2.2.2.2.2.2 z (Finset.mem_inter.mp hz).2).2,
      Finset.sum_const_zero]
  rw [s0, s1, s2, s3, s4] at hLHS
  omega

/-- **Exact `5 × 5` Coarse Directed Edge-Count Matrix Theorem (`E₅(t)`):**
For **ANY** Conway-99 graph `G` and **ANY** induced `H ≅ g8[860]` realizing Outer Profile 3
(using ONLY `H`-pair common-neighbor counts & degrees, NOT `cn(u_A, u_B) = 2`), every entry
`dirEdgeCount G (g860Cls5 H e i) (g860Cls5 H e j)` equals `g860EdgeMatrix5 t i j`, where
`t = inducedEdgeCard G (g860P8Set H e)`. -/
theorem conway99_g860_prof3_edgeMatrix5 (hG : IsConway99 G) {H : Finset V}
    (e : g860 ≃g G.induce (H : Set V)) (hp3 : HasG860Profile3 G H e) :
    let t : ℤ := (inducedEdgeCard G (g860P8Set H e) : ℤ)
    ∀ i j : Fin 5, (dirEdgeCount G (g860Cls5 H e i) (g860Cls5 H e j) : ℤ) = g860EdgeMatrix5 t i j := by
  intro t
  have hpart := g860_prof3_cls5_partition hG e hp3
  have hrow_sum : ∀ i : Fin 5,
      (∑ j : Fin 5, dirEdgeCount G (g860Cls5 H e i) (g860Cls5 H e j)) = 14 * g860Cls5Size i := by
    intro i
    have hnb_sum : ∀ v : V, (∑ j : Fin 5, (G.neighborFinset v ∩ g860Cls5 H e j).card) = 14 := by
      intro v
      have hnb_part : G.neighborFinset v =
          Finset.univ.biUnion fun j : Fin 5 => G.neighborFinset v ∩ g860Cls5 H e j := by
        ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        exact ⟨fun hz => let ⟨j, hj⟩ := hpart.2.1 z; ⟨j, hz, hj⟩, fun ⟨_, hz, _⟩ => hz⟩
      have hnb_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5))
          (fun j => G.neighborFinset v ∩ g860Cls5 H e j) := fun a _ b _ hab =>
        (hpart.1 a b hab).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_biUnion hnb_disj, ← hnb_part, hG.srg.deg v]
    unfold dirEdgeCount
    rw [Finset.sum_comm]
    simp_rw [hnb_sum, Finset.sum_const, smul_eq_mul, hpart.2.2.1 i, mul_comm]
  have h00 : dirEdgeCount G H H = 24 := by
    have hdegH : ∀ z ∈ H, (G.neighborFinset z ∩ H).card = 3 := by
      intro z hz; set u := e.symm ⟨z, hz⟩
      have hz_eq : z = (e u).1 := by simp [u]
      rw [hz_eq]
      have hbij : (G.neighborFinset (e u).1 ∩ H).card = (g860.neighborFinset u).card := by
        refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hux, hxH⟩
          exact (SimpleGraph.mem_neighborFinset g860 _ _).mpr (e.map_rel_iff.mp
            (by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hux))
        · intro x₁ hx₁ x₂ hx₂ h; simpa using congrArg (fun y => (e y).1) h
        · intro j hj
          exact ⟨(e j).1, Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
              (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g860 _ _).mp hj)), (e j).2⟩, by simp⟩
      rw [hbij, g860_valid_ext_cards.1 u]
    unfold dirEdgeCount
    rw [Finset.sum_congr rfl hdegH, Finset.sum_const, smul_eq_mul, g860_card_H e]
  have h10 : dirEdgeCount G (g860S64Set H e) H = 64 := by
    unfold dirEdgeCount
    rw [Finset.sum_congr rfl fun v hv => (hpart.2.2.2.1 v hv).2, Finset.sum_const, smul_eq_mul,
      mul_one]
    exact hpart.2.2.1 1
  have h20 : dirEdgeCount G (g860P8Set H e) H = 16 := by
    unfold dirEdgeCount
    rw [Finset.sum_congr rfl fun v hv => (hpart.2.2.2.2.1 v hv).2, Finset.sum_const, smul_eq_mul]
    have hc : (g860P8Set H e).card = 8 := hpart.2.2.1 2
    rw [hc]
  have h30 : dirEdgeCount G (g860Q2Set H e) H = 8 := by
    unfold dirEdgeCount
    rw [Finset.sum_congr rfl fun v hv => (hpart.2.2.2.2.2.1 v hv).2, Finset.sum_const, smul_eq_mul]
    have hc : (g860Q2Set H e).card = 2 := hpart.2.2.1 3
    rw [hc]
  have h40 : dirEdgeCount G (g860W0Set H e) H = 0 := by
    unfold dirEdgeCount
    rw [Finset.sum_congr rfl fun v hv => (hpart.2.2.2.2.2.2 v hv).2, Finset.sum_const_zero]
  have h31 : dirEdgeCount G (g860Q2Set H e) (g860S64Set H e) = 0 := by
    unfold dirEdgeCount
    refine Finset.sum_eq_zero fun u hu => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
    rcases Finset.mem_inter.mp hw with ⟨huw, hwS⟩
    have hwW : w ∈ g860W0Set H e := (g860_q2_outer_neighbors_in_w0 hG e hu).2.2
      (Finset.mem_sdiff.mpr ⟨huw, (hpart.2.2.2.1 w hwS).1⟩)
    exact Finset.disjoint_left.mp (hpart.1 1 4 (by decide)) hwS hwW
  have h32 : dirEdgeCount G (g860Q2Set H e) (g860P8Set H e) = 0 := by
    unfold dirEdgeCount
    refine Finset.sum_eq_zero fun u hu => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
    rcases Finset.mem_inter.mp hw with ⟨huw, hwP⟩
    have hwW : w ∈ g860W0Set H e := (g860_q2_outer_neighbors_in_w0 hG e hu).2.2
      (Finset.mem_sdiff.mpr ⟨huw, (hpart.2.2.2.2.1 w hwP).1⟩)
    exact Finset.disjoint_left.mp (hpart.1 2 4 (by decide)) hwP hwW
  have h33 : dirEdgeCount G (g860Q2Set H e) (g860Q2Set H e) = 0 := by
    unfold dirEdgeCount
    refine Finset.sum_eq_zero fun u hu => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
    rcases Finset.mem_inter.mp hw with ⟨huw, hwQ⟩
    have hwW : w ∈ g860W0Set H e := (g860_q2_outer_neighbors_in_w0 hG e hu).2.2
      (Finset.mem_sdiff.mpr ⟨huw, (hpart.2.2.2.2.2.1 w hwQ).1⟩)
    exact Finset.disjoint_left.mp (hpart.1 3 4 (by decide)) hwQ hwW
  have h34 : dirEdgeCount G (g860Q2Set H e) (g860W0Set H e) = 20 := by
    have hr := hrow_sum 3
    rw [sum_fin5_g860] at hr
    change dirEdgeCount G (g860Q2Set H e) H + dirEdgeCount G (g860Q2Set H e) (g860S64Set H e) +
      dirEdgeCount G (g860Q2Set H e) (g860P8Set H e) + dirEdgeCount G (g860Q2Set H e) (g860Q2Set H e) +
      dirEdgeCount G (g860Q2Set H e) (g860W0Set H e) = 14 * 2 at hr
    omega
  have h22_nat : dirEdgeCount G (g860P8Set H e) (g860P8Set H e) = 2 * inducedEdgeCard G (g860P8Set H e) :=
    (conway99_subset_rayleigh_bound hG (g860P8Set H e)).1
  have h21_eq : dirEdgeCount G (g860P8Set H e) (g860S64Set H e) +
      2 * dirEdgeCount G (g860P8Set H e) (g860P8Set H e) = 64 := by
    have hpt : ∀ p ∈ g860P8Set H e,
        (G.neighborFinset p ∩ g860S64Set H e).card +
        2 * (G.neighborFinset p ∩ g860P8Set H e).card = 8 := by
      intro p hp
      have hp0 := hpart.2.2.2.2.1 p hp
      have h2p := g860_prof3_twoPath_to_H hG e hp3 hp0.1
      have hq0 : (G.neighborFinset p ∩ g860Q2Set H e).card = 0 := by
        have hle : (G.neighborFinset p ∩ g860Q2Set H e).card ≤
            dirEdgeCount G (g860P8Set H e) (g860Q2Set H e) :=
          Finset.single_le_sum (f := fun x => (G.neighborFinset x ∩ g860Q2Set H e).card)
            (fun _ _ => Nat.zero_le _) hp
        rw [dirEdgeCount_comm_g860, h32] at hle; omega
      rw [hp0.2, hq0] at h2p; omega
    have hsum := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum
    have hc : (g860P8Set H e).card = 8 := hpart.2.2.1 2
    rw [hc] at hsum
    exact hsum
  have h23 : dirEdgeCount G (g860P8Set H e) (g860Q2Set H e) = 0 := by
    rw [dirEdgeCount_comm_g860]; exact h32
  have h24_eq : dirEdgeCount G (g860P8Set H e) (g860W0Set H e) =
      32 + 2 * inducedEdgeCard G (g860P8Set H e) := by
    have hr := hrow_sum 2
    rw [sum_fin5_g860] at hr
    change dirEdgeCount G (g860P8Set H e) H + dirEdgeCount G (g860P8Set H e) (g860S64Set H e) +
      dirEdgeCount G (g860P8Set H e) (g860P8Set H e) + dirEdgeCount G (g860P8Set H e) (g860Q2Set H e) +
      dirEdgeCount G (g860P8Set H e) (g860W0Set H e) = 14 * 8 at hr
    omega
  have h41_eq : dirEdgeCount G (g860W0Set H e) (g860S64Set H e) +
      4 * inducedEdgeCard G (g860P8Set H e) = 128 := by
    have hpt : ∀ w ∈ g860W0Set H e,
        (G.neighborFinset w ∩ g860S64Set H e).card +
        2 * (G.neighborFinset w ∩ g860P8Set H e).card +
        4 * (G.neighborFinset w ∩ g860Q2Set H e).card = 16 := by
      intro w hw
      have hw0 := hpart.2.2.2.2.2.2 w hw
      have h2p := g860_prof3_twoPath_to_H hG e hp3 hw0.1
      rw [hw0.2] at h2p; omega
    have hsum := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul] at hsum
    have hc : (g860W0Set H e).card = 17 := hpart.2.2.1 4
    rw [hc] at hsum
    have h42 : dirEdgeCount G (g860W0Set H e) (g860P8Set H e) =
        32 + 2 * inducedEdgeCard G (g860P8Set H e) := by
      rw [dirEdgeCount_comm_g860]; exact h24_eq
    have h43 : dirEdgeCount G (g860W0Set H e) (g860Q2Set H e) = 20 := by
      rw [dirEdgeCount_comm_g860]; exact h34
    change dirEdgeCount G (g860W0Set H e) (g860S64Set H e) +
      2 * dirEdgeCount G (g860W0Set H e) (g860P8Set H e) +
      4 * dirEdgeCount G (g860W0Set H e) (g860Q2Set H e) = 17 * 16 at hsum
    omega
  have h44_eq : dirEdgeCount G (g860W0Set H e) (g860W0Set H e) =
      58 + 2 * inducedEdgeCard G (g860P8Set H e) := by
    have hr := hrow_sum 4
    rw [sum_fin5_g860] at hr
    have h42 : dirEdgeCount G (g860W0Set H e) (g860P8Set H e) =
        32 + 2 * inducedEdgeCard G (g860P8Set H e) := by
      rw [dirEdgeCount_comm_g860]; exact h24_eq
    have h43 : dirEdgeCount G (g860W0Set H e) (g860Q2Set H e) = 20 := by
      rw [dirEdgeCount_comm_g860]; exact h34
    change dirEdgeCount G (g860W0Set H e) H + dirEdgeCount G (g860W0Set H e) (g860S64Set H e) +
      dirEdgeCount G (g860W0Set H e) (g860P8Set H e) + dirEdgeCount G (g860W0Set H e) (g860Q2Set H e) +
      dirEdgeCount G (g860W0Set H e) (g860W0Set H e) = 14 * 17 at hr
    omega
  have h11_eq : dirEdgeCount G (g860S64Set H e) (g860S64Set H e) =
      640 + 8 * inducedEdgeCard G (g860P8Set H e) := by
    have hr := hrow_sum 1
    rw [sum_fin5_g860] at hr
    have h12 : dirEdgeCount G (g860S64Set H e) (g860P8Set H e) =
        dirEdgeCount G (g860P8Set H e) (g860S64Set H e) := dirEdgeCount_comm_g860 _ _
    have h13 : dirEdgeCount G (g860S64Set H e) (g860Q2Set H e) = 0 := by
      rw [dirEdgeCount_comm_g860]; exact h31
    have h14 : dirEdgeCount G (g860S64Set H e) (g860W0Set H e) =
        dirEdgeCount G (g860W0Set H e) (g860S64Set H e) := dirEdgeCount_comm_g860 _ _
    change dirEdgeCount G (g860S64Set H e) H + dirEdgeCount G (g860S64Set H e) (g860S64Set H e) +
      dirEdgeCount G (g860S64Set H e) (g860P8Set H e) + dirEdgeCount G (g860S64Set H e) (g860Q2Set H e) +
      dirEdgeCount G (g860S64Set H e) (g860W0Set H e) = 14 * 64 at hr
    omega
  intro i j
  fin_cases i <;> fin_cases j <;>
    dsimp only [g860Cls5, g860EdgeMatrix5, t]
  · exact_mod_cast h00
  · rw [dirEdgeCount_comm_g860]; exact_mod_cast h10
  · rw [dirEdgeCount_comm_g860]; exact_mod_cast h20
  · rw [dirEdgeCount_comm_g860]; exact_mod_cast h30
  · rw [dirEdgeCount_comm_g860]; exact_mod_cast h40
  · exact_mod_cast h10
  · exact_mod_cast h11_eq
  · rw [dirEdgeCount_comm_g860]; omega
  · rw [dirEdgeCount_comm_g860]; exact_mod_cast h31
  · rw [dirEdgeCount_comm_g860]; omega
  · exact_mod_cast h20
  · omega
  · exact_mod_cast h22_nat
  · exact_mod_cast h23
  · exact_mod_cast h24_eq
  · exact_mod_cast h30
  · exact_mod_cast h31
  · exact_mod_cast h32
  · exact_mod_cast h33
  · exact_mod_cast h34
  · exact_mod_cast h40
  · omega
  · rw [dirEdgeCount_comm_g860]; exact_mod_cast h24_eq
  · rw [dirEdgeCount_comm_g860]; exact_mod_cast h34
  · exact_mod_cast h44_eq

/-- **Pure-`ℤ` `5`-Class Conway-99 `M₋` Spectral Inequality on `g8[860]` Profile 3:**
For **ANY** Conway-99 graph `G` and **ANY** induced `H ≅ g8[860]` realizing Outer Profile 3,
every `w : Fin 5 → ℤ` satisfies
`0 ≤ g860Prof3MMinus5 w t = g860Prof3MMinus5 w 0 - 18 t (2 w₁ - w₂ - w₄)² ≤ g860Prof3MMinus5 w 0`,
where `t = inducedEdgeCard G (g860P8Set H e) ≥ 0`. -/
theorem conway99_g860_prof3_mminus_5class (hG : IsConway99 G) {H : Finset V}
    (e : g860 ≃g G.induce (H : Set V)) (hp3 : HasG860Profile3 G H e) (w : Fin 5 → ℤ) :
    let t : ℤ := (inducedEdgeCard G (g860P8Set H e) : ℤ)
    0 ≤ g860Prof3MMinus5 w t ∧
    g860Prof3MMinus5 w t = g860Prof3MMinus5 w 0 - 18 * t * (2 * w 1 - w 2 - w 4) ^ 2 ∧
    0 ≤ g860Prof3MMinus5 w 0 := by
  intro t
  have hpart := g860_prof3_cls5_partition hG e hp3
  have hE5 := conway99_g860_prof3_edgeMatrix5 hG e hp3
  let f : V → ℤ := fun v =>
    if v ∈ g860Cls5 H e 0 then w 0
    else if v ∈ g860Cls5 H e 1 then w 1
    else if v ∈ g860Cls5 H e 2 then w 2
    else if v ∈ g860Cls5 H e 3 then w 3
    else w 4
  have hf_on : ∀ i : Fin 5, ∀ v ∈ g860Cls5 H e i, f v = w i := by
    intro i v hv
    dsimp only [f]
    fin_cases i
    · change v ∈ g860Cls5 H e 0 at hv; simp [hv]
    · change v ∈ g860Cls5 H e 1 at hv
      have h0 : v ∉ g860Cls5 H e 0 := fun h => Finset.disjoint_left.mp (hpart.1 0 1 (by decide)) h hv
      simp [h0, hv]
    · change v ∈ g860Cls5 H e 2 at hv
      have h0 : v ∉ g860Cls5 H e 0 := fun h => Finset.disjoint_left.mp (hpart.1 0 2 (by decide)) h hv
      have h1 : v ∉ g860Cls5 H e 1 := fun h => Finset.disjoint_left.mp (hpart.1 1 2 (by decide)) h hv
      simp [h0, h1, hv]
    · change v ∈ g860Cls5 H e 3 at hv
      have h0 : v ∉ g860Cls5 H e 0 := fun h => Finset.disjoint_left.mp (hpart.1 0 3 (by decide)) h hv
      have h1 : v ∉ g860Cls5 H e 1 := fun h => Finset.disjoint_left.mp (hpart.1 1 3 (by decide)) h hv
      have h2 : v ∉ g860Cls5 H e 2 := fun h => Finset.disjoint_left.mp (hpart.1 2 3 (by decide)) h hv
      simp [h0, h1, h2, hv]
    · change v ∈ g860Cls5 H e 4 at hv
      have h0 : v ∉ g860Cls5 H e 0 := fun h => Finset.disjoint_left.mp (hpart.1 0 4 (by decide)) h hv
      have h1 : v ∉ g860Cls5 H e 1 := fun h => Finset.disjoint_left.mp (hpart.1 1 4 (by decide)) h hv
      have h2 : v ∉ g860Cls5 H e 2 := fun h => Finset.disjoint_left.mp (hpart.1 2 4 (by decide)) h hv
      have h3 : v ∉ g860Cls5 H e 3 := fun h => Finset.disjoint_left.mp (hpart.1 3 4 (by decide)) h hv
      simp [h0, h1, h2, h3]
  have huniv : (Finset.univ : Finset V) = Finset.univ.biUnion (g860Cls5 H e) := by
    ext v; simp [hpart.2.1 v]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5)) (g860Cls5 H e) :=
    fun i _ j _ hij => hpart.1 i j hij
  have hf_sum : ∑ v : V, f v = ∑ i : Fin 5, (g860Cls5Size i : ℤ) * w i := by
    rw [huniv, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun v hv => hf_on i v hv, Finset.sum_const, nsmul_eq_mul,
      hpart.2.2.1 i]
  have hf_sq : ∑ v : V, f v * f v = ∑ i : Fin 5, (g860Cls5Size i : ℤ) * (w i * w i) := by
    rw [huniv, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun v hv => by rw [hf_on i v hv], Finset.sum_const, nsmul_eq_mul,
      hpart.2.2.1 i]
  have hf_adj : ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u =
      ∑ i : Fin 5, ∑ j : Fin 5, g860EdgeMatrix5 t i j * (w i * w j) := by
    rw [huniv, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : ∀ v ∈ g860Cls5 H e i,
        (∑ u ∈ G.neighborFinset v, f v * f u) =
        ∑ j : Fin 5, ((G.neighborFinset v ∩ g860Cls5 H e j).card : ℤ) * (w i * w j) := by
      intro v hv
      have hnb_part : G.neighborFinset v =
          Finset.univ.biUnion fun j : Fin 5 => G.neighborFinset v ∩ g860Cls5 H e j := by
        ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        exact ⟨fun hz => let ⟨j, hj⟩ := hpart.2.1 z; ⟨j, hz, hj⟩, fun ⟨_, hz, _⟩ => hz⟩
      have hnb_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5))
          (fun j => G.neighborFinset v ∩ g860Cls5 H e j) := fun a _ b _ hab =>
        (hpart.1 a b hab).mono Finset.inter_subset_right Finset.inter_subset_right
      have hnb_sum : ∑ u ∈ G.neighborFinset v, f v * f u =
          ∑ j : Fin 5, ∑ u ∈ G.neighborFinset v ∩ g860Cls5 H e j, f v * f u := by
        rw [← Finset.sum_biUnion hnb_disj, ← hnb_part]
      rw [hnb_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_congr rfl fun u hu => by
        rw [hf_on i v hv, hf_on j u (Finset.mem_inter.mp hu).2], Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    exact congrArg (· * (w i * w j)) (hE5 i j)
  have hpsd : 0 ≤ g860Prof3MMinus5 w t := by
    have h0 := (conway99_mminus_psd_and_kernel_lift_int hG f).1
    rw [hf_sum, hf_sq, hf_adj] at h0
    exact h0
  have hlin := g860Prof3MMinus5_t_linear w t
  have ht_nn : 0 ≤ t := Int.natCast_nonneg _
  have hsq_nn : 0 ≤ (2 * w 1 - w 2 - w 4) ^ 2 := sq_nonneg _
  have h0_nn : 0 ≤ g860Prof3MMinus5 w 0 := by nlinarith
  exact ⟨hpsd, hlin, h0_nn⟩

/-- Minimal `{-1, 0, +1}` spectral witness `w = [0, 1, 0, -1, 0]` (`f = 1_{S₆₄} - 1_{Q₂}`). -/
def g860WitMinimal : Fin 5 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => -1
  | 4 => 0

/-- Minimal zero-sum spectral witness `w = [-1, 1, -2, -3, -2]`. -/
def g860WitZeroSum : Fin 5 → ℤ
  | 0 => -1
  | 1 => 1
  | 2 => -2
  | 3 => -3
  | 4 => -2

/-- Exact `Aut(V₈)`-symmetrized Wave-35 cert witness `w = [269, 711, -297, -2000, -1454]`
(`(1/2) ∑_{σ ∈ orb(v_int)} σ · v_int` for `cert_w35_g860_prof3_refute.json`). -/
def g860WitWave35Sym : Fin 5 → ℤ
  | 0 => 269
  | 1 => 711
  | 2 => -297
  | 3 => -2000
  | 4 => -1454

/-- **Unconditional Pure-`ℤ` Spectral Refutation of `g8[860]` Outer Profile 3 (`p₃ = 0`):**
Certifies all `3` integer Rayleigh witnesses against `g860Prof3MMinus5`:
1. `g860WitMinimal = [0, 1, 0, -1, 0]` (`1_{S₆₄} - 1_{Q₂}`): `-134 - 72 t < 0`;
2. `g860WitZeroSum = [-1, 1, -2, -3, -2]` (`∑ d_i w_i = 0`): `-342 - 648 t < 0`;
3. `g860WitWave35Sym = [269, 711, -297, -2000, -1454]` (exact `Aut(V₈)`-symmetrization of Wave 35's
   `cert_w35_g860_prof3_refute.json` `v_int`): `-452,439,104 - 181,222,722 t < 0`;
unconditionally refuting `HasG860Profile3 G H e` for **ANY** Conway-99 graph `G`! -/
theorem conway99_g860_prof3_spectral_refutation (hG : IsConway99 G) {H : Finset V}
    (e : g860 ≃g G.induce (H : Set V)) :
    (∀ t : ℤ, g860Prof3MMinus5 g860WitMinimal t = -134 - 72 * t) ∧
    (∑ i : Fin 5, (g860Cls5Size i : ℤ) * g860WitZeroSum i = 0) ∧
    (∀ t : ℤ, g860Prof3MMinus5 g860WitZeroSum t = -342 - 648 * t) ∧
    (∀ t : ℤ, g860Prof3MMinus5 g860WitWave35Sym t = -452439104 - 181222722 * t) ∧
    ¬ HasG860Profile3 G H e := by
  have hw1 : ∀ t : ℤ, g860Prof3MMinus5 g860WitMinimal t = -134 - 72 * t := fun t => by
    rw [g860Prof3MMinus5_t_linear]
    have h0 : g860Prof3MMinus5 g860WitMinimal 0 = -134 := by decide
    have h1 : (2 * g860WitMinimal 1 - g860WitMinimal 2 - g860WitMinimal 4) ^ 2 = 4 := by decide
    rw [h0, h1]; ring
  have hw2_sum : ∑ i : Fin 5, (g860Cls5Size i : ℤ) * g860WitZeroSum i = 0 := by decide
  have hw2 : ∀ t : ℤ, g860Prof3MMinus5 g860WitZeroSum t = -342 - 648 * t := fun t => by
    rw [g860Prof3MMinus5_t_linear]
    have h0 : g860Prof3MMinus5 g860WitZeroSum 0 = -342 := by decide
    have h1 : (2 * g860WitZeroSum 1 - g860WitZeroSum 2 - g860WitZeroSum 4) ^ 2 = 36 := by decide
    rw [h0, h1]; ring
  have hw3 : ∀ t : ℤ, g860Prof3MMinus5 g860WitWave35Sym t = -452439104 - 181222722 * t := fun t => by
    rw [g860Prof3MMinus5_t_linear]
    have h0 : g860Prof3MMinus5 g860WitWave35Sym 0 = -452439104 := by decide
    have h1 : (2 * g860WitWave35Sym 1 - g860WitWave35Sym 2 - g860WitWave35Sym 4) ^ 2 = 10067929 := by
      decide
    rw [h0, h1]; ring
  refine ⟨hw1, hw2_sum, hw2, hw3, fun hp3 => ?_⟩
  have hnn := (conway99_g860_prof3_mminus_5class hG e hp3 g860WitMinimal).2.2
  have hneg : g860Prof3MMinus5 g860WitMinimal 0 = -134 := by decide
  linarith

end G860Spectral5

/-! ### Section 4: Independent `3`-Line Combinatorial `18 ≤ 17` Refutation & Corollaries -/

section G860CombinatorialAndCorollaries

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Independent `3`-Line Combinatorial `18 ≤ 17` Refutation of `g8[860]` Outer Profile 3:**
Without ANY spectral theory: `u_A ∈ attachClass Q_A` and `u_B ∈ attachClass Q_B` each have `10`
neighbors inside `W₀` (`|W₀| = 17`), satisfy `u_A ≁ u_B` and `Q_A ∩ Q_B = ∅`, so all `μ = 2`
common neighbors lie in `W₀`, giving `18 = 10 + 10 - 2 = |(N(u_A) ∩ W₀) ∪ (N(u_B) ∩ W₀)| ≤ 17`! -/
theorem conway99_g860_prof3_combinatorial_refutation (hG : IsConway99 G) {H : Finset V}
    (e : g860 ≃g G.induce (H : Set V)) :
    ¬ HasG860Profile3 G H e := by
  intro hp3
  obtain ⟨⟨uA, huA⟩, ⟨uB, huB⟩⟩ := hp3
  have h19 := (conway99_g860_prof3_iff_exact_19cells hG e).2.2.2.2.mp ⟨⟨uA, huA⟩, ⟨uB, huB⟩⟩
  have hW0_card : (g860W0Set H e).card = 17 := by
    dsimp only [g860W0Set]; rw [h19 ∅]; decide
  have huA_q2 : uA ∈ g860Q2Set H e := Finset.mem_union_left _ huA
  have huB_q2 : uB ∈ g860Q2Set H e := Finset.mem_union_right _ huB
  have hA_iso := g860_q2_outer_neighbors_in_w0 hG e huA_q2
  have hB_iso := g860_q2_outer_neighbors_in_w0 hG e huB_q2
  have hne_AB : uA ≠ uB := fun h =>
    Finset.disjoint_left.mp (g860_quadA_disjoint_attachClass_quadB e) huA (h ▸ huB)
  have hna_AB : ¬ G.Adj uA uB := fun hadj => by
    have hm : uB ∈ g860W0Set H e :=
      hA_iso.2.2 (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hB_iso.1⟩)
    have hc0 : (G.neighborFinset uB ∩ H).card = 0 := by
      rw [← g860_card_attachSet, (Finset.mem_filter.mp hm).2, Finset.card_empty]
    omega
  have hA_card : (G.neighborFinset uA \ H).card = 10 := by
    have h := Finset.card_sdiff_add_card_inter (G.neighborFinset uA) H
    rw [hG.srg.deg uA, hA_iso.2.1] at h; omega
  have hB_card : (G.neighborFinset uB \ H).card = 10 := by
    have h := Finset.card_sdiff_add_card_inter (G.neighborFinset uB) H
    rw [hG.srg.deg uB, hB_iso.2.1] at h; omega
  have hcn_in_H_empty : (G.neighborFinset uA ∩ G.neighborFinset uB) ∩ H = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hAB, hxH⟩
    rcases Finset.mem_inter.mp hAB with ⟨hAx, hBx⟩
    set i := e.symm ⟨x, hxH⟩
    have hiA : i ∈ g860QuadA := by
      rw [← (Finset.mem_filter.mp huA).2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [i] using (SimpleGraph.mem_neighborFinset G _ _).mp hAx⟩
    have hiB : i ∈ g860QuadB := by
      rw [← (Finset.mem_filter.mp huB).2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [i] using (SimpleGraph.mem_neighborFinset G _ _).mp hBx⟩
    exact Finset.disjoint_left.mp g860_quadA_disjoint_quadB hiA hiB
  have hAB_inter : ((G.neighborFinset uA \ H) ∩ (G.neighborFinset uB \ H)).card = 2 := by
    have heq : (G.neighborFinset uA \ H) ∩ (G.neighborFinset uB \ H) =
        G.neighborFinset uA ∩ G.neighborFinset uB := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => by
        have hxH : x ∉ H := fun hx => by
          have : x ∈ (G.neighborFinset uA ∩ G.neighborFinset uB) ∩ H :=
            Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1, h2⟩, hx⟩
          rw [hcn_in_H_empty] at this; exact Finset.notMem_empty _ this
        exact ⟨⟨h1, hxH⟩, ⟨h2, hxH⟩⟩⟩
    rw [heq, hG.srg.nonadj_common hne_AB hna_AB]
  have hunion_sub : (G.neighborFinset uA \ H) ∪ (G.neighborFinset uB \ H) ⊆ g860W0Set H e :=
    Finset.union_subset hA_iso.2.2 hB_iso.2.2
  have hle := Finset.card_le_card hunion_sub
  have hie := Finset.card_union_add_card_inter (G.neighborFinset uA \ H) (G.neighborFinset uB \ H)
  omega

/-- **Headline Unconditional Theorem for `g8[860]` (Wagner Graph `V₈`) in Conway-99:**
For **ANY** Conway-99 graph `G = srg(99, 14, 1, 2)` and **ANY** induced copy `H ≅ g8[860]`
(`e : g860 ≃g G.induce H`, zero symmetry assumption, zero `#L₂(3) = 0` assumption):
1. Outer Profile 3 is **impossible** (`¬ HasG860Profile3 G H e`, i.e., `p₃ = 0`);
2. The `19`-cell Profile-3 cardinality vector (`[17, 8⁸, 1⁸, 1²]`) is never realized;
3. Every outer vertex has `|N(w) ∩ H| ≤ 4`, and at most **`1`** outer vertex has `|N(w) ∩ H| = 4`;
4. `H` has **zero** `1`-vertex extensions to an induced `L₂(3)` (`∀ w ∉ H, ¬ IsInducedL23 G (insert w H)`). -/
theorem conway99_g860_no_prof3_and_deg4_le_one (hG : IsConway99 G) {H : Finset V}
    (e : g860 ≃g G.induce (H : Set V)) :
    ¬ HasG860Profile3 G H e ∧
    ¬ (∀ S : Finset (Fin 8), (attachClassG860 H e S).card = g860Prof3CellSize S) ∧
    (∀ w ∉ H, (G.neighborFinset w ∩ H).card ≤ 4) ∧
    ((Finset.univ \ H).filter fun w : V => (G.neighborFinset w ∩ H).card = 4).card ≤ 1 ∧
    (∀ w ∉ H, ¬ IsInducedL23 G (insert w H)) := by
  have hiff := conway99_g860_prof3_iff_exact_19cells hG e
  have hno3 : ¬ HasG860Profile3 G H e :=
    (conway99_g860_prof3_spectral_refutation hG e).2.2.2.2
  have hno19 : ¬ (∀ S : Finset (Fin 8), (attachClassG860 H e S).card = g860Prof3CellSize S) :=
    fun h => hno3 (hiff.2.2.2.2.mpr h)
  have hdeg_le4 : ∀ w ∉ H, (G.neighborFinset w ∩ H).card ≤ 4 := fun w hw => by
    rw [← g860_card_attachSet e w]
    exact g860_valid_ext_cards.2.2.2.2.2.2.2.2.1 _ (g860_attachSet_isValidExt hG e hw)
  have hdeg4_le1 : ((Finset.univ \ H).filter fun w : V => (G.neighborFinset w ∩ H).card = 4).card ≤ 1 := by
    have hle2 := hiff.2.2.1
    have hne2 : ((Finset.univ \ H).filter fun w : V => (G.neighborFinset w ∩ H).card = 4).card ≠ 2 :=
      fun h2 => hno3 (hiff.2.2.2.1.mpr h2)
    omega
  have hno_l23 : ∀ w ∉ H, ¬ IsInducedL23 G (insert w H) := by
    intro w hw hL23
    have hdeg_all : ∀ i : Fin 8, G.Adj w (e i).1 := by
      intro i
      have hdeg_i := hL23.deg (e i).1 (Finset.mem_insert_of_mem (e i).2)
      have hinH : (G.neighborFinset (e i).1 ∩ H).card = 3 := by
        have hbij : (G.neighborFinset (e i).1 ∩ H).card = (g860.neighborFinset i).card := by
          refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
          · intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hix, hxH⟩
            exact (SimpleGraph.mem_neighborFinset g860 _ _).mpr (e.map_rel_iff.mp
              (by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hix))
          · intro x₁ hx₁ x₂ hx₂ h; simpa using congrArg (fun y => (e y).1) h
          · intro j hj
            exact ⟨(e j).1, Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
                (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g860 _ _).mp hj)), (e j).2⟩, by simp⟩
        rw [hbij, g860_valid_ext_cards.1 i]
      by_contra hna
      have heq : G.neighborFinset (e i).1 ∩ insert w H = G.neighborFinset (e i).1 ∩ H := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left fun h => hna (h ▸ h1.symm)⟩,
          fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
      rw [heq, hinH] at hdeg_i; omega
    have hall : attachSetG860 e w = Finset.univ := by
      ext i; simp [attachSetG860, hdeg_all i]
    have h8 : (G.neighborFinset w ∩ H).card = 8 := by
      rw [← g860_card_attachSet e w, hall, Finset.card_univ, Fintype.card_fin]
    have hle4 := hdeg_le4 w hw
    omega
  exact ⟨hno3, hno19, hdeg_le4, hdeg4_le1, hno_l23⟩

end G860CombinatorialAndCorollaries

end Graphs.Conway99
