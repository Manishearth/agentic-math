import Graphs.Conway99.Basic

/-!
# Exact Conway-Family Subgraph Identities `#g8[912] = 2·#g8[910] = 4·#g8[911] = 4·#g7[206]`

Formalizes Wave 34's exact global affine subgraph-count identities
(`moore57/conway99/asym/wave34/verify_wave34.py`) as an **unconditional, purely combinatorial
double-counting theorem valid in EVERY Conway-family graph `IsConwayFamily G k` (`srg(v, k, 1, 2)`
for all `k ∈ {4, 14, 22, 112, 994}`)** — **zero flag algebras, zero `57`-coordinate linear
combinations, zero spectral theory, zero symmetry, zero floating point, and zero `native_decide`**:

1. **Common `7`-Vertex Core `g7[206]` & Exact `15` Valid Extensions (`g7206_valid_ext_cards`,
   `conwayFamily_g7206_outer_deg_le_two`):**
   Every induced copy `T ≅ g7[206]` (`7` vertices, `11` edges, `degs = [3⁶, 4]`, `Aut ≅ V₄`) in
   any `srg(v, k, 1, 2)` admits only **`15`** Conway-local `1`-vertex attachment sets: `1` empty,
   `7` singletons, and `7` pairs (`0` subsets of size `≥ 3`, since the pair-valid graph `P₇` is
   triangle-free), forcing `|N(w) ∩ T| ≤ 2` for every external vertex `w ∉ T`.
2. **Canonical `7 → 14` Forced Closure (`conwayFamily_g7206_forced_pairs`):**
   Each of the `7` pair extensions is uniquely forced by `λ = 1` (`5` edges `{4,5}, {0,5}, {1,5},
   {2,4}, {3,4}` with `0` internal common neighbors) or `μ = 2` (`2` non-edges `{0,2}, {1,3}` with
   `1` internal common neighbor `6`), yielding `7` pairwise distinct external vertices `P₇(T)` split
   into the three `Aut(g7[206])`-orbits:
   - `1` orbit `{{4, 5}}` → `T ∪ {w} ≅ g8[911]` (`|Aut| = 4`),
   - `2` orbit `{{0, 2}, {1, 3}}` → `T ∪ {w} ≅ g8[910]` (`|Aut| = 2`),
   - `4` orbit `{{0, 5}, {1, 5}, {2, 4}, {3, 4}}` → `T ∪ {w} ≅ g8[912]` (`|Aut| = 1`).
3. **Exact Global Subgraph-Count Identities (`conwayFamily_g8_912_910_911_identities`,
   `conwayFamily_g8_912_910_911_atlas_identities`):**
   In all three `8`-vertex graphs, the added vertex is the **unique** vertex of degree `2`, so
   removing it gives a canonical core map `core7` onto induced copies of `g7[206]` with exact
   constant fiber sizes `1`, `2`, `4`, proving in every `IsConwayFamily G k`:
   `#g8[911] = #g7[206]`, `#g8[910] = 2 · #g7[206]`, `#g8[912] = 4 · #g7[206]`, and hence
   **`#g8[912] = 2 · #g8[910] = 4 · #g8[911]`** (for both canonical and literal atlas labelings).
4. **Immediate Corollaries (`conway99_g7206_unique_outer_profile`,
   `conway99_g8_912_bound_implies_910_911_7206`, `l23_no_g7206_g8911_g8910_g8912`):**
   - In Conway-99, every copy of `g7[206]` has the exact unique outer profile
     **`[23 W₀, 62 S₆₂, 7 P₇]`** (`|S₆| = 10`, `|S₀..₃| = 9`, `|S₄,₅| = 8`).
   - Any upper bound `#g8[912] ≤ 4 B` (e.g., Wave 34's `7,276 = 4 · 1,819`) immediately implies
     `#g8[910] ≤ 2 B` (`3,638`) and `#g8[911] = #g7[206] ≤ B` (`1,819`).
   - Every `srg(v, k, 1, 2)` with `v < 14` (in particular `L₂(3)` at `v = 9, k = 4`) contains
     `0` induced copies of `g7[206]`, `g8[911]`, `g8[910]`, and `g8[912]`.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Graph Definitions, Atlas Isomorphisms, and Pairwise Non-Isomorphism -/

section GraphDefs

/-- Helper building a decidable simple graph on `Fin n` from an undirected edge list. -/
private def mkEdgeGraph {n : ℕ} (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance {n : ℕ} (edges : List (Fin n × Fin n)) : DecidableRel (mkEdgeGraph edges).Adj :=
  fun u v => by unfold mkEdgeGraph; infer_instance

/-- The `7`-vertex, `11`-edge core graph `g7[206]` (`degs = [3, 3, 3, 3, 3, 3, 4]`, `Aut ≅ V₄`),
matching `masks[7][206]` verbatim. -/
def g7206Graph : SimpleGraph (Fin 7) :=
  mkEdgeGraph [(0, 3), (0, 5), (0, 6), (1, 2), (1, 5), (1, 6),
               (2, 4), (2, 6), (3, 4), (3, 6), (4, 5)]

instance : DecidableRel g7206Graph.Adj := by unfold g7206Graph; infer_instance

/-- One-vertex extension of `g7[206]` obtained by adjoining vertex `7 : Fin 8` with neighborhood
`A : Finset (Fin 7)` inside `0..6`. -/
def g7206ExtGraph (A : Finset (Fin 7)) : SimpleGraph (Fin 8) where
  Adj u v :=
    if hu : u.val < 7 then
      if hv : v.val < 7 then g7206Graph.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else ⟨u.val, hu⟩ ∈ A
    else
      if hv : v.val < 7 then ⟨v.val, hv⟩ ∈ A
      else False
  symm := ⟨fun u v h => by
    by_cases hu : u.val < 7 <;> by_cases hv : v.val < 7 <;>
      simp only [hu, hv, ↓reduceDIte] at h ⊢
    · exact g7206Graph.adj_symm h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h => by
    by_cases hu : u.val < 7 <;> simp only [hu, ↓reduceDIte] at h
    · exact g7206Graph.loopless.irrefl _ h⟩

instance (A : Finset (Fin 7)) : DecidableRel (g7206ExtGraph A).Adj := fun u v => by
  unfold g7206ExtGraph; infer_instance

/-- Canonical `g8[911]` = `g7[206]` + degree-`2` vertex `7` attached to edge `{4, 5}`. -/
def g8911Graph : SimpleGraph (Fin 8) := g7206ExtGraph {4, 5}

/-- Canonical `g8[910]` = `g7[206]` + degree-`2` vertex `7` attached to non-edge `{0, 2}`. -/
def g8910Graph : SimpleGraph (Fin 8) := g7206ExtGraph {0, 2}

/-- Canonical `g8[912]` = `g7[206]` + degree-`2` vertex `7` attached to edge `{0, 5}`. -/
def g8912Graph : SimpleGraph (Fin 8) := g7206ExtGraph {0, 5}

instance : DecidableRel g8911Graph.Adj := inferInstanceAs (DecidableRel (g7206ExtGraph _).Adj)
instance : DecidableRel g8910Graph.Adj := inferInstanceAs (DecidableRel (g7206ExtGraph _).Adj)
instance : DecidableRel g8912Graph.Adj := inferInstanceAs (DecidableRel (g7206ExtGraph _).Adj)

/-- Literal atlas `g8[911]` (`masks[8][911]`, `13` edges). -/
def g8911Atlas : SimpleGraph (Fin 8) :=
  mkEdgeGraph [(0, 6), (0, 7), (1, 4), (1, 5), (1, 7), (2, 3), (2, 5),
               (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (6, 7)]

/-- Literal atlas `g8[910]` (`masks[8][910]`, `13` edges). -/
def g8910Atlas : SimpleGraph (Fin 8) :=
  mkEdgeGraph [(0, 6), (0, 7), (1, 4), (1, 5), (1, 7), (2, 3), (2, 5),
               (2, 6), (3, 4), (3, 7), (4, 6), (5, 6), (5, 7)]

/-- Literal atlas `g8[912]` (`masks[8][912]`, `13` edges). -/
def g8912Atlas : SimpleGraph (Fin 8) :=
  mkEdgeGraph [(0, 6), (0, 7), (1, 4), (1, 5), (1, 7), (2, 3), (2, 5),
               (2, 6), (3, 4), (3, 7), (4, 5), (5, 6), (6, 7)]

instance : DecidableRel g8911Atlas.Adj := by unfold g8911Atlas; infer_instance
instance : DecidableRel g8910Atlas.Adj := by unfold g8910Atlas; infer_instance
instance : DecidableRel g8912Atlas.Adj := by unfold g8912Atlas; infer_instance

private lemma iso_card_neighbor_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {G₁ : SimpleGraph α} {G₂ : SimpleGraph β} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (x : α) :
    (G₂.neighborFinset (e x)).card = (G₁.neighborFinset x).card := by
  refine Finset.card_bij (fun y _ => e.symm y) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    have := e.symm.map_rel_iff.mpr hy
    simpa using this
  · intro y₁ _ y₂ _ h; exact e.symm.injective h
  · intro z hz
    refine ⟨e z, (SimpleGraph.mem_neighborFinset G₂ _ _).mpr
      (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset G₁ _ _).mp hz)), by simp⟩

/-- Helper turning an explicit bijection `(f, g)` on `Fin n` into a graph isomorphism. -/
private def mkFinIso {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (f g : Fin n → Fin n)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ x, f (g x) = x)
    (hrel : ∀ u v, G₂.Adj (f u) (f v) ↔ G₁.Adj u v) : G₁ ≃g G₂ where
  toFun := f
  invFun := g
  left_inv := hfg
  right_inv := hgf
  map_rel_iff' := hrel _ _

/-- **Atlas Isomorphisms & Pairwise Non-Isomorphism of `g8[911]`, `g8[910]`, `g8[912]`:**
1. The canonical `g7[206]`-extension models `g8911Graph`, `g8910Graph`, `g8912Graph` are
   graph-isomorphic to the literal atlas graphs `g8911Atlas`, `g8910Atlas`, `g8912Atlas`;
2. `g8[911]`, `g8[910]`, and `g8[912]` are pairwise non-isomorphic. -/
theorem g8911_g8910_g8912_atlas_iso_and_noniso :
    Nonempty (g8911Graph ≃g g8911Atlas) ∧
    Nonempty (g8910Graph ≃g g8910Atlas) ∧
    Nonempty (g8912Graph ≃g g8912Atlas) ∧
    IsEmpty (g8911Graph ≃g g8910Graph) ∧
    IsEmpty (g8911Graph ≃g g8912Graph) ∧
    IsEmpty (g8910Graph ≃g g8912Graph) := by
  let f911 : Fin 8 → Fin 8 := ![1, 2, 3, 4, 6, 7, 5, 0]
  let g911 : Fin 8 → Fin 8 := ![7, 0, 1, 2, 3, 6, 4, 5]
  let f910 : Fin 8 → Fin 8 := ![6, 1, 7, 2, 3, 4, 5, 0]
  let g910 : Fin 8 → Fin 8 := ![7, 1, 3, 4, 5, 6, 0, 2]
  let f912 : Fin 8 → Fin 8 := ![6, 1, 4, 2, 3, 7, 5, 0]
  let g912 : Fin 8 → Fin 8 := ![7, 1, 3, 4, 2, 6, 0, 5]
  have hiso911 : Nonempty (g8911Graph ≃g g8911Atlas) :=
    ⟨mkFinIso f911 g911 (by decide) (by decide) (by decide)⟩
  have hiso910 : Nonempty (g8910Graph ≃g g8910Atlas) :=
    ⟨mkFinIso f910 g910 (by decide) (by decide) (by decide)⟩
  have hiso912 : Nonempty (g8912Graph ≃g g8912Atlas) :=
    ⟨mkFinIso f912 g912 (by decide) (by decide) (by decide)⟩
  have hdeg2_911 : ∀ x : Fin 8, (g8911Graph.neighborFinset x).card = 2 ↔ x = 7 := by decide
  have hdeg2_910 : ∀ x : Fin 8, (g8910Graph.neighborFinset x).card = 2 ↔ x = 7 := by decide
  have hdeg2_912 : ∀ x : Fin 8, (g8912Graph.neighborFinset x).card = 2 ↔ x = 7 := by decide
  have hno_911_910 : IsEmpty (g8911Graph ≃g g8910Graph) := ⟨fun e => by
    have he7 : e 7 = 7 :=
      (hdeg2_910 (e 7)).mp (by rw [iso_card_neighbor_eq e 7]; exact (hdeg2_911 7).mpr rfl)
    have h4 : g8910Graph.Adj 7 (e 4) := by rw [← he7]; exact e.map_rel_iff.mpr (by decide)
    have h5 : g8910Graph.Adj 7 (e 5) := by rw [← he7]; exact e.map_rel_iff.mpr (by decide)
    have h45 : g8910Graph.Adj (e 4) (e 5) := e.map_rel_iff.mpr (by decide)
    have hnb : ∀ x y : Fin 8, g8910Graph.Adj 7 x → g8910Graph.Adj 7 y → ¬ g8910Graph.Adj x y := by decide
    exact hnb (e 4) (e 5) h4 h5 h45⟩
  have hno_910_912 : IsEmpty (g8910Graph ≃g g8912Graph) := ⟨fun e => by
    have he7 : e.symm 7 = 7 :=
      (hdeg2_910 (e.symm 7)).mp (by rw [iso_card_neighbor_eq e.symm 7]; exact (hdeg2_912 7).mpr rfl)
    have h0 : g8910Graph.Adj 7 (e.symm 0) := by rw [← he7]; exact e.symm.map_rel_iff.mpr (by decide)
    have h5 : g8910Graph.Adj 7 (e.symm 5) := by rw [← he7]; exact e.symm.map_rel_iff.mpr (by decide)
    have h05 : g8910Graph.Adj (e.symm 0) (e.symm 5) := e.symm.map_rel_iff.mpr (by decide)
    have hnb : ∀ x y : Fin 8, g8910Graph.Adj 7 x → g8910Graph.Adj 7 y → ¬ g8910Graph.Adj x y := by decide
    exact hnb (e.symm 0) (e.symm 5) h0 h5 h05⟩
  have hno_911_912 : IsEmpty (g8911Graph ≃g g8912Graph) := ⟨fun e => by
    have h6_deg : (g8912Graph.neighborFinset (e 6)).card = 4 := by
      rw [iso_card_neighbor_eq e 6]; decide
    have h12_ex : ∀ x : Fin 8, (g8912Graph.neighborFinset x).card = 4 →
        ∃ y : Fin 8, (g8912Graph.neighborFinset y).card = 4 ∧ g8912Graph.Adj x y := by decide
    obtain ⟨y, hy_deg, hxy⟩ := h12_ex (e 6) h6_deg
    have hpre_deg : (g8911Graph.neighborFinset (e.symm y)).card = 4 := by
      rw [iso_card_neighbor_eq e.symm y, hy_deg]
    have hpre_adj : g8911Graph.Adj 6 (e.symm y) := by
      have := e.symm.map_rel_iff.mpr hxy; simpa using this
    have h6_nadj : ∀ z : Fin 8, (g8911Graph.neighborFinset z).card = 4 → ¬ g8911Graph.Adj 6 z := by decide
    exact h6_nadj (e.symm y) hpre_deg hpre_adj⟩
  exact ⟨hiso911, hiso910, hiso912, hno_911_910, hno_911_912, hno_910_912⟩

end GraphDefs

/-! ### Section 2: `g7[206]` Valid Conway-Local Extensions (`15` Total) and `7` Forced Pairs -/

section G7206LocalExt

/-- Pairwise Conway-local codegree condition on `g7[206]`: distinct vertices `u ≠ v` admit an
external common neighbor iff their internal common-neighbor count is `< 1` (if `u ~ v`) or `< 2`
(if `u ≁ v`). -/
def g7206PairValid (u v : Fin 7) : Bool :=
  decide (u ≠ v ∧ (g7206Graph.neighborFinset u ∩ g7206Graph.neighborFinset v).card <
    if g7206Graph.Adj u v then 1 else 2)

/-- A subset `S ⊆ Fin 7` is a Conway-local `1`-vertex extension of `g7[206]` iff every pair of
distinct vertices `u ≠ v` in `S` satisfies `g7206PairValid u v = true`. -/
def IsG7206ValidExt (S : Finset (Fin 7)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → g7206PairValid u v = true

/-- The `7` forced pair extensions `P₇` of `g7[206]`:
`{4, 5}` (`g8[911]`), `{0, 2}, {1, 3}` (`g8[910]`), and `{0, 5}, {1, 5}, {2, 4}, {3, 4}` (`g8[912]`). -/
def g7206ForcedPairs : Finset (Finset (Fin 7)) :=
  {{4, 5}, {0, 2}, {1, 3}, {0, 5}, {1, 5}, {2, 4}, {3, 4}}

/-- The exact `15`-element family of Conway-local `1`-vertex attachment sets on `g7[206]`:
`{∅}` (`1`) `∪` singletons (`7`) `∪` `g7206ForcedPairs` (`7`). -/
def g7206ValidExts : Finset (Finset (Fin 7)) :=
  ({∅} : Finset (Finset (Fin 7))) ∪
    ((Finset.univ : Finset (Fin 7)).image fun i => ({i} : Finset (Fin 7))) ∪
    g7206ForcedPairs

private lemma g7206PairValid_iff_mem_forced (u v : Fin 7) :
    g7206PairValid u v = true ↔ u ≠ v ∧ ({u, v} : Finset (Fin 7)) ∈ g7206ForcedPairs := by
  have hmem : ∀ a b : Fin 7,
      g7206PairValid a b = true ↔
        (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) ∨
        (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
        (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨
        (a = 0 ∧ b = 5) ∨ (a = 5 ∧ b = 0) ∨
        (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) ∨
        (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨
        (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by
    decide
  rw [hmem u v]
  constructor
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals refine ⟨by decide, ?_⟩
    all_goals simp [g7206ForcedPairs, Finset.pair_comm]
  · rintro ⟨huv, hP⟩
    simp only [g7206ForcedPairs, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with h | h | h | h | h | h | h
    all_goals
      have hu : u ∈ ({u, v} : Finset (Fin 7)) := by simp
      have hv : v ∈ ({u, v} : Finset (Fin 7)) := by simp
      rw [h] at hu hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      all_goals first | exact (huv rfl).elim | simp

private lemma g7206_no_valid_triple (a b c : Fin 7) :
    ¬ (g7206PairValid a b = true ∧ g7206PairValid a c = true ∧ g7206PairValid b c = true) := by
  revert a b c; decide

private lemma g7206ForcedPairs_card_two {P : Finset (Fin 7)} (hP : P ∈ g7206ForcedPairs) :
    P.card = 2 := by
  simp only [g7206ForcedPairs, Finset.mem_insert, Finset.mem_singleton] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma pair_ne_of_not_mem {a b c d : Fin 7} (ha : a ≠ c) (hb : a ≠ d) :
    ({a, b} : Finset (Fin 7)) ≠ {c, d} := by
  intro h
  have hmem : a ∈ ({c, d} : Finset (Fin 7)) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact ha rfl
  · exact hb rfl

private lemma pair_ne_of_not_mem_snd {a b c d : Fin 7} (ha : b ≠ c) (hb : b ≠ d) :
    ({a, b} : Finset (Fin 7)) ≠ {c, d} := by
  intro h
  have hmem : b ∈ ({c, d} : Finset (Fin 7)) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact ha rfl
  · exact hb rfl

private lemma g7206ForcedPairs_card : g7206ForcedPairs.card = 7 := by
  dsimp only [g7206ForcedPairs]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
  · simp [pair_ne_of_not_mem (by decide : (2 : Fin 7) ≠ 3) (by decide : (2 : Fin 7) ≠ 4)]
  · simp [pair_ne_of_not_mem (by decide : (1 : Fin 7) ≠ 2) (by decide : (1 : Fin 7) ≠ 4),
          pair_ne_of_not_mem (by decide : (1 : Fin 7) ≠ 3) (by decide : (1 : Fin 7) ≠ 4)]
  · simp [pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 1) (by decide : (0 : Fin 7) ≠ 5),
          pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 2) (by decide : (0 : Fin 7) ≠ 4),
          pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 3) (by decide : (0 : Fin 7) ≠ 4)]
  · simp [pair_ne_of_not_mem (by decide : (1 : Fin 7) ≠ 0) (by decide : (1 : Fin 7) ≠ 5),
          pair_ne_of_not_mem_snd (by decide : (3 : Fin 7) ≠ 1) (by decide : (3 : Fin 7) ≠ 5),
          pair_ne_of_not_mem (by decide : (1 : Fin 7) ≠ 2) (by decide : (1 : Fin 7) ≠ 4),
          pair_ne_of_not_mem (by decide : (1 : Fin 7) ≠ 3) (by decide : (1 : Fin 7) ≠ 4)]
  · simp [pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 1) (by decide : (0 : Fin 7) ≠ 3),
          pair_ne_of_not_mem_snd (by decide : (2 : Fin 7) ≠ 0) (by decide : (2 : Fin 7) ≠ 5),
          pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 1) (by decide : (0 : Fin 7) ≠ 5),
          pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 2) (by decide : (0 : Fin 7) ≠ 4),
          pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 3) (by decide : (0 : Fin 7) ≠ 4)]
  · simp [pair_ne_of_not_mem (by decide : (4 : Fin 7) ≠ 0) (by decide : (4 : Fin 7) ≠ 2),
          pair_ne_of_not_mem (by decide : (4 : Fin 7) ≠ 1) (by decide : (4 : Fin 7) ≠ 3),
          pair_ne_of_not_mem (by decide : (4 : Fin 7) ≠ 0) (by decide : (4 : Fin 7) ≠ 5),
          pair_ne_of_not_mem (by decide : (4 : Fin 7) ≠ 1) (by decide : (4 : Fin 7) ≠ 5),
          pair_ne_of_not_mem_snd (by decide : (5 : Fin 7) ≠ 2) (by decide : (5 : Fin 7) ≠ 4),
          pair_ne_of_not_mem_snd (by decide : (5 : Fin 7) ≠ 3) (by decide : (5 : Fin 7) ≠ 4)]

private lemma isG7206ValidExt_iff_mem (S : Finset (Fin 7)) :
    IsG7206ValidExt S ↔ S ∈ g7206ValidExts := by
  constructor
  · intro hS
    have hle2 : S.card ≤ 2 := by
      by_contra hgt
      have hge3 : 2 < S.card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have h2 : 1 < (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
      obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp h2
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      have hca : c ≠ a := (Finset.mem_erase.mp hc).1
      have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
      have hcS : c ∈ S := (Finset.mem_erase.mp hc).2
      exact g7206_no_valid_triple a b c ⟨hS a ha b hbS hba.symm, hS a ha c hcS hca.symm,
        hS b hbS c hcS hbc⟩
    by_cases h0 : S.card = 0
    · rw [Finset.card_eq_zero.mp h0]; simp [g7206ValidExts]
    · by_cases h1 : S.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        simp [g7206ValidExts]
      · have h2 : S.card = 2 := by omega
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
        have hP : ({u, v} : Finset (Fin 7)) ∈ g7206ForcedPairs :=
          ((g7206PairValid_iff_mem_forced u v).mp (hS u (by simp) v (by simp) huv)).2
        exact Finset.mem_union_right _ hP
  · intro hS u hu v hv huv
    simp only [g7206ValidExts, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hS
    rcases hS with (rfl | ⟨i, rfl⟩) | hP
    · exact (Finset.notMem_empty u hu).elim
    · rw [Finset.mem_singleton] at hu hv; exact (huv (hu.trans hv.symm)).elim
    · have hEq : ({u, v} : Finset (Fin 7)) = S := by
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [g7206ForcedPairs_card_two hP, Finset.card_pair huv])
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact (g7206PairValid_iff_mem_forced u v).mpr ⟨huv, hEq.symm ▸ hP⟩

/-- **Exact Valid Extension Classification of `g7[206]` (`15 = 1 + 7 + 7`, Zero Triples):**
In any Conway-family graph `srg(v, k, 1, 2)`, `g7[206]` has exactly `15` Conway-local attachment
sets: `1` empty, `7` singletons, `7` pairs (identically `g7206ForcedPairs`), and `0` subsets of
size `≥ 3`. -/
theorem g7206_valid_ext_cards :
    g7206ValidExts.card = 15 ∧
    (g7206ValidExts.filter fun S => S.card = 0).card = 1 ∧
    (g7206ValidExts.filter fun S => S.card = 1).card = 7 ∧
    (g7206ValidExts.filter fun S => S.card = 2) = g7206ForcedPairs ∧
    g7206ForcedPairs.card = 7 ∧
    (g7206ValidExts.filter fun S => 3 ≤ S.card).card = 0 := by
  let S0 : Finset (Finset (Fin 7)) := {∅}
  let S1 : Finset (Finset (Fin 7)) := (Finset.univ : Finset (Fin 7)).image fun i => {i}
  have hS0 : S0.card = 1 := Finset.card_singleton _
  have hS1 : S1.card = 7 := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ, Fintype.card_fin]
  have hS2 : g7206ForcedPairs.card = 7 := g7206ForcedPairs_card
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro S h0 h1
    rw [Finset.mem_singleton] at h0; subst h0
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
    exact (Finset.singleton_nonempty i).ne_empty hi
  have hd01_2 : Disjoint (S0 ∪ S1) g7206ForcedPairs := by
    rw [Finset.disjoint_left]; intro S h01 h2
    have hcard2 := g7206ForcedPairs_card_two h2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · rw [Finset.mem_singleton] at h0; subst h0; simp at hcard2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; simp at hcard2
  have hcard15 : g7206ValidExts.card = 15 := by
    change ((S0 ∪ S1) ∪ g7206ForcedPairs).card = 15
    rw [Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01, hS0, hS1, hS2]
  have hf0 : g7206ValidExts.filter (fun S => S.card = 0) = S0 := by
    ext S; simp only [g7206ValidExts, S0, Finset.mem_filter, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨(rfl | ⟨i, rfl⟩) | hP, hc⟩
      · rfl
      · simp at hc
      · have := g7206ForcedPairs_card_two hP; omega
    · rintro rfl; exact ⟨Or.inl (Or.inl rfl), by simp⟩
  have hf1 : g7206ValidExts.filter (fun S => S.card = 1) = S1 := by
    ext S; simp only [g7206ValidExts, S1, Finset.mem_filter, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨(rfl | ⟨i, rfl⟩) | hP, hc⟩
      · simp at hc
      · exact ⟨i, rfl⟩
      · have := g7206ForcedPairs_card_two hP; omega
    · rintro ⟨i, rfl⟩; exact ⟨Or.inl (Or.inr ⟨i, rfl⟩), by simp⟩
  have hf2 : g7206ValidExts.filter (fun S => S.card = 2) = g7206ForcedPairs := by
    ext S; simp only [g7206ValidExts, Finset.mem_filter, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨(rfl | ⟨i, rfl⟩) | hP, hc⟩
      · simp at hc
      · simp at hc
      · exact hP
    · intro hP; exact ⟨Or.inr hP, g7206ForcedPairs_card_two hP⟩
  have hf3 : g7206ValidExts.filter (fun S => 3 ≤ S.card) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hmem, hge3⟩
    simp only [g7206ValidExts, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hmem
    rcases hmem with (rfl | ⟨i, rfl⟩) | hP
    · simp at hge3
    · simp at hge3
    · have := g7206ForcedPairs_card_two hP; omega
  exact ⟨hcard15, by rw [hf0, hS0], by rw [hf1, hS1], hf2, hS2, by rw [hf3, Finset.card_empty]⟩

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Attachment set `N(w) ∩ T` pulled back to `Fin 7` via an isomorphism `e : g7206Graph ≃g G[T]`. -/
def g7206Attach (G : SimpleGraph V) [DecidableRel G.Adj] {T : Finset V}
    (e : g7206Graph ≃g G.induce (T : Set V)) (w : V) : Finset (Fin 7) :=
  Finset.univ.filter fun i : Fin 7 => G.Adj w (e i).1

lemma g7206Attach_card_eq {T : Finset V} (e : g7206Graph ≃g G.induce (T : Set V)) (w : V) :
    (g7206Attach G e w).card = (G.neighborFinset w ∩ T).card := by
  refine Finset.card_bij (fun i _ => (e i).1) ?_ ?_ ?_
  · intro i hi
    have hadj : G.Adj w (e i).1 := (Finset.mem_filter.mp hi).2
    exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, (e i).2⟩
  · intro i _ j _ h; exact e.injective (Subtype.ext h)
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hadj, hxT⟩
    refine ⟨e.symm ⟨x, hxT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hadj

/-- **Unconditional `g7[206]` Outer-Degree Bound (`|N(w) ∩ T| ≤ 2`) in ANY `srg(v, k, 1, 2)`:**
For any induced copy `T ≅ g7[206]` in any Conway-family graph `IsConwayFamily G k`, every external
vertex `w ∉ T` has attachment set `g7206Attach G e w ∈ g7206ValidExts` and degree `≤ 2` into `T`. -/
theorem conwayFamily_g7206_outer_deg_le_two {k : ℕ} (hG : IsConwayFamily G k)
    {T : Finset V} (e : g7206Graph ≃g G.induce (T : Set V)) {w : V} (hw : w ∉ T) :
    g7206Attach G e w ∈ g7206ValidExts ∧ (G.neighborFinset w ∩ T).card ≤ 2 := by
  have hvalid : IsG7206ValidExt (g7206Attach G e w) := by
    intro u hu v hv hne
    have hwu : G.Adj w (e u).1 := (Finset.mem_filter.mp hu).2
    have hwv : G.Adj w (e v).1 := (Finset.mem_filter.mp hv).2
    let f : Fin 7 → V := fun z => (e z).1
    have hsub : (g7206Graph.neighborFinset u ∩ g7206Graph.neighborFinset v).image f ⊆
        (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1).erase w := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_inter.mp hz with ⟨huz, hvz⟩
      have huz' : G.Adj (e u).1 (e z).1 :=
        e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g7206Graph _ _).mp huz)
      have hvz' : G.Adj (e v).1 (e z).1 :=
        e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g7206Graph _ _).mp hvz)
      refine Finset.mem_erase.mpr ⟨fun h => hw (h ▸ (e z).2), Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr huz',
         (SimpleGraph.mem_neighborFinset G _ _).mpr hvz'⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h => e.injective (Subtype.ext h))] at hle
    have hw_mem : w ∈ G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1 :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwu.symm,
        (SimpleGraph.mem_neighborFinset G _ _).mpr hwv.symm⟩
    have her := Finset.card_erase_add_one hw_mem
    dsimp only [g7206PairValid]
    rw [decide_eq_true_eq]
    refine ⟨hne, ?_⟩
    by_cases hadj : g7206Graph.Adj u v
    · simp only [hadj, ↓reduceIte]
      have h1 : (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1).card = 1 :=
        hG.adj_common (e.map_rel_iff.mpr hadj)
      omega
    · simp only [hadj, ↓reduceIte]
      have hne_e : (e u).1 ≠ (e v).1 := fun h => hne (e.injective (Subtype.ext h))
      have hnadj_e : ¬ G.Adj (e u).1 (e v).1 := fun h => hadj (e.map_rel_iff.mp h)
      have h2 : (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1).card = 2 :=
        hG.nonadj_common hne_e hnadj_e
      omega
  have hmem : g7206Attach G e w ∈ g7206ValidExts := (isG7206ValidExt_iff_mem _).mp hvalid
  have hle2 : (g7206Attach G e w).card ≤ 2 := by
    by_contra hgt
    have h3 : g7206Attach G e w ∈ g7206ValidExts.filter (fun S => 3 ≤ S.card) :=
      Finset.mem_filter.mpr ⟨hmem, by omega⟩
    have h0 := g7206_valid_ext_cards.2.2.2.2.2
    rw [Finset.card_eq_zero.mp h0] at h3
    exact Finset.notMem_empty _ h3
  exact ⟨hmem, by rw [← g7206Attach_card_eq e w]; exact hle2⟩

/-- **Canonical `7 → 14` Forced Closure of `g7[206]` in ANY `srg(v, k, 1, 2)`:**
For any induced copy `T ≅ g7[206]` in any Conway-family graph `IsConwayFamily G k`:
1. Every forced pair `P ∈ g7206ForcedPairs` (`7` pairs) has a **UNIQUE** external vertex `w ∉ T`
   with `g7206Attach G e w = P`;
2. The `7` forced external vertices `P₇(T) = {w ∉ T | |N(w) ∩ T| = 2}` satisfy `|P₇(T)| = 7`
   and `Disjoint T P₇(T)`, hence `14 ≤ Fintype.card V`. -/
theorem conwayFamily_g7206_forced_pairs {k : ℕ} (hG : IsConwayFamily G k)
    {T : Finset V} (e : g7206Graph ≃g G.induce (T : Set V)) :
    (∀ P ∈ g7206ForcedPairs, ∃! w : V, w ∉ T ∧ g7206Attach G e w = P) ∧
    ((Finset.univ.filter fun w : V => w ∉ T ∧ (G.neighborFinset w ∩ T).card = 2).card = 7) ∧
    14 ≤ Fintype.card V := by
  have hpair_uniq : ∀ P ∈ g7206ForcedPairs, ∃! w : V, w ∉ T ∧ g7206Attach G e w = P := by
    intro P hP
    have hmax : ∀ {i j : Fin 7} {w : V}, w ∉ T → G.Adj w (e i).1 → G.Adj w (e j).1 →
        i ≠ j → g7206Attach G e w = {i, j} := by
      intro i j w hw hwi hwj hij
      have hle2 := (conwayFamily_g7206_outer_deg_le_two hG e hw).2
      rw [← g7206Attach_card_eq e w] at hle2
      have hsub : ({i, j} : Finset (Fin 7)) ⊆ g7206Attach G e w := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hij]; exact hle2)).symm
    have hadj_case : ∀ i j : Fin 7, g7206Graph.Adj i j →
        (g7206Graph.neighborFinset i ∩ g7206Graph.neighborFinset j = ∅) →
        ∃! w : V, w ∉ T ∧ g7206Attach G e w = {i, j} := by
      intro i j hij hcn0
      have hij_ne : i ≠ j := g7206Graph.ne_of_adj hij
      have h1 : (G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1).card = 1 :=
        hG.adj_common (e.map_rel_iff.mpr hij)
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
      have hw_mem : w ∈ G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1 := by rw [hw_eq]; simp
      rcases Finset.mem_inter.mp hw_mem with ⟨hiw, hjw⟩
      rw [SimpleGraph.mem_neighborFinset] at hiw hjw
      have hw_notT : w ∉ T := by
        intro hwT
        let z := e.symm ⟨w, hwT⟩
        have hz_eq : (e z).1 = w := by simp [z]
        have hiz : g7206Graph.Adj i z :=
          e.map_rel_iff.mp (show G.Adj (e i).1 (e z).1 from by rw [hz_eq]; exact hiw)
        have hjz : g7206Graph.Adj j z :=
          e.map_rel_iff.mp (show G.Adj (e j).1 (e z).1 from by rw [hz_eq]; exact hjw)
        have hmem_z : z ∈ g7206Graph.neighborFinset i ∩ g7206Graph.neighborFinset j :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset g7206Graph _ _).mpr hiz,
            (SimpleGraph.mem_neighborFinset g7206Graph _ _).mpr hjz⟩
        rw [hcn0] at hmem_z; exact Finset.notMem_empty z hmem_z
      refine ⟨w, ⟨hw_notT, hmax hw_notT hiw.symm hjw.symm hij_ne⟩, ?_⟩
      rintro w' ⟨_, hEq⟩
      have hiw' : G.Adj (e i).1 w' :=
        ((Finset.mem_filter.mp (by rw [hEq]; simp : i ∈ g7206Attach G e w')).2).symm
      have hjw' : G.Adj (e j).1 w' :=
        ((Finset.mem_filter.mp (by rw [hEq]; simp : j ∈ g7206Attach G e w')).2).symm
      have hw'_mem : w' ∈ G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1 :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hiw',
          (SimpleGraph.mem_neighborFinset G _ _).mpr hjw'⟩
      rw [hw_eq] at hw'_mem
      exact Finset.mem_singleton.mp hw'_mem
    have hnonadj_case : ∀ i j : Fin 7, i ≠ j → ¬ g7206Graph.Adj i j →
        (g7206Graph.neighborFinset i ∩ g7206Graph.neighborFinset j = {6}) →
        ∃! w : V, w ∉ T ∧ g7206Attach G e w = {i, j} := by
      intro i j hij hnadj hcn6
      have h6_mem : (6 : Fin 7) ∈ g7206Graph.neighborFinset i ∩ g7206Graph.neighborFinset j := by
        rw [hcn6]; simp
      rcases Finset.mem_inter.mp h6_mem with ⟨hi6, hj6⟩
      have hi6' : G.Adj (e i).1 (e 6).1 :=
        e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g7206Graph _ _).mp hi6)
      have hj6' : G.Adj (e j).1 (e 6).1 :=
        e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset g7206Graph _ _).mp hj6)
      have he_ne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
      have he_nadj : ¬ G.Adj (e i).1 (e j).1 := fun h => hnadj (e.map_rel_iff.mp h)
      have h2 : (G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1).card = 2 :=
        hG.nonadj_common he_ne he_nadj
      have he6_in : (e 6).1 ∈ G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1 :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hi6',
          (SimpleGraph.mem_neighborFinset G _ _).mpr hj6'⟩
      have her1 : ((G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1).erase (e 6).1).card = 1 := by
        have := Finset.card_erase_add_one he6_in; omega
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp her1
      have hw_mem : w ∈ (G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1).erase (e 6).1 := by
        rw [hw_eq]; simp
      rcases Finset.mem_erase.mp hw_mem with ⟨hw6, hw_inter⟩
      rcases Finset.mem_inter.mp hw_inter with ⟨hiw, hjw⟩
      rw [SimpleGraph.mem_neighborFinset] at hiw hjw
      have hw_notT : w ∉ T := by
        intro hwT
        let z := e.symm ⟨w, hwT⟩
        have hz_eq : (e z).1 = w := by simp [z]
        have hiz : g7206Graph.Adj i z :=
          e.map_rel_iff.mp (show G.Adj (e i).1 (e z).1 from by rw [hz_eq]; exact hiw)
        have hjz : g7206Graph.Adj j z :=
          e.map_rel_iff.mp (show G.Adj (e j).1 (e z).1 from by rw [hz_eq]; exact hjw)
        have hmem_z : z ∈ g7206Graph.neighborFinset i ∩ g7206Graph.neighborFinset j :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset g7206Graph _ _).mpr hiz,
            (SimpleGraph.mem_neighborFinset g7206Graph _ _).mpr hjz⟩
        rw [hcn6, Finset.mem_singleton] at hmem_z
        exact hw6 (by rw [← hz_eq, hmem_z])
      refine ⟨w, ⟨hw_notT, hmax hw_notT hiw.symm hjw.symm hij⟩, ?_⟩
      rintro w' ⟨hw'_notT, hEq⟩
      have hiw' : G.Adj (e i).1 w' :=
        ((Finset.mem_filter.mp (by rw [hEq]; simp : i ∈ g7206Attach G e w')).2).symm
      have hjw' : G.Adj (e j).1 w' :=
        ((Finset.mem_filter.mp (by rw [hEq]; simp : j ∈ g7206Attach G e w')).2).symm
      have hw'_mem : w' ∈ (G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1).erase (e 6).1 :=
        Finset.mem_erase.mpr ⟨fun h => hw'_notT (h ▸ (e 6).2), Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hiw',
           (SimpleGraph.mem_neighborFinset G _ _).mpr hjw'⟩⟩
      rw [hw_eq] at hw'_mem
      exact Finset.mem_singleton.mp hw'_mem
    simp only [g7206ForcedPairs, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hadj_case 4 5 (by decide) (by decide)
    · exact hnonadj_case 0 2 (by decide) (by decide) (by decide)
    · exact hnonadj_case 1 3 (by decide) (by decide) (by decide)
    · exact hadj_case 0 5 (by decide) (by decide)
    · exact hadj_case 1 5 (by decide) (by decide)
    · exact hadj_case 2 4 (by decide) (by decide)
    · exact hadj_case 3 4 (by decide) (by decide)
  let P7set : Finset V :=
    Finset.univ.filter fun w : V => w ∉ T ∧ (G.neighborFinset w ∩ T).card = 2
  have hP7_card : P7set.card = 7 := by
    have hbij : P7set.card = g7206ForcedPairs.card := by
      refine Finset.card_bij (fun w _ => g7206Attach G e w) ?_ ?_ ?_
      · intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨hw_notT, hdeg2⟩
        have hmem := (conwayFamily_g7206_outer_deg_le_two hG e hw_notT).1
        rw [← g7206_valid_ext_cards.2.2.2.1]
        exact Finset.mem_filter.mpr ⟨hmem, by rw [g7206Attach_card_eq e w, hdeg2]⟩
      · intro w₁ hw₁ w₂ hw₂ hEq
        rcases (Finset.mem_filter.mp hw₁).2 with ⟨hw₁_notT, hdeg₁⟩
        rcases (Finset.mem_filter.mp hw₂).2 with ⟨hw₂_notT, _⟩
        have hP : g7206Attach G e w₁ ∈ g7206ForcedPairs := by
          rw [← g7206_valid_ext_cards.2.2.2.1]
          exact Finset.mem_filter.mpr
            ⟨(conwayFamily_g7206_outer_deg_le_two hG e hw₁_notT).1,
             by rw [g7206Attach_card_eq e w₁, hdeg₁]⟩
        obtain ⟨w₀, _, hw₀_uniq⟩ := hpair_uniq _ hP
        exact (hw₀_uniq w₁ ⟨hw₁_notT, rfl⟩).trans (hw₀_uniq w₂ ⟨hw₂_notT, hEq.symm⟩).symm
      · intro P hP
        obtain ⟨w, ⟨hw_notT, hEq⟩, _⟩ := hpair_uniq P hP
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_notT, ?_⟩, hEq⟩
        rw [← g7206Attach_card_eq e w, hEq, g7206ForcedPairs_card_two hP]
    rw [hbij, g7206ForcedPairs_card]
  have hT_card : T.card = 7 := by
    have := Fintype.card_congr e.toEquiv
    simp [Fintype.card_coe] at this; exact this.symm
  have hdisj : Disjoint T P7set := by
    rw [Finset.disjoint_left]
    intro x hxT hxP
    exact (Finset.mem_filter.mp hxP).2.1 hxT
  have h14 : 14 ≤ Fintype.card V := by
    have hle := Finset.card_le_univ (T ∪ P7set)
    rw [Finset.card_union_of_disjoint hdisj, hT_card, hP7_card] at hle
    exact hle
  exact ⟨hpair_uniq, hP7_card, h14⟩

end G7206LocalExt

/-! ### Section 3: Exact Global Identities `#g8[912] = 2·#g8[910] = 4·#g8[911] = 4·#g7[206]` -/

section GlobalIdentities

open Classical in
/-- Exact number of unlabeled induced subgraphs `S : Finset V` of `G` isomorphic to `H`. -/
noncomputable def inducedSubgraphCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (H : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter fun S : Finset V => Nonempty (H ≃g G.induce (S : Set V))).card

lemma inducedSubgraphCount_congr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} {H₁ H₂ : SimpleGraph (Fin n)} (e : H₁ ≃g H₂) :
    inducedSubgraphCount G H₁ = inducedSubgraphCount G H₂ := by
  classical
  unfold inducedSubgraphCount
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨φ⟩ => ⟨e.symm.trans φ⟩, fun ⟨φ⟩ => ⟨e.trans φ⟩⟩

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Canonical `7`-vertex core of an `8`-vertex subset `S`, deleting all vertices of internal
degree `2` inside `G[S]`. -/
def core7 (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S.filter fun w => (G.neighborFinset w ∩ S).card ≠ 2

private lemma card_neighbor_inter_induce_eq {n : ℕ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] {S : Finset V} (e : H ≃g G.induce (S : Set V)) (i : Fin n) :
    (G.neighborFinset (e i).1 ∩ S).card = (H.neighborFinset i).card := by
  refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hadj, hxS⟩
    rw [SimpleGraph.mem_neighborFinset] at hadj ⊢
    have := e.symm.map_rel_iff.mpr (show (G.induce (S : Set V)).Adj (e i) ⟨x, hxS⟩ from hadj)
    simpa using this
  · intro x₁ hx₁ x₂ hx₂ h
    have := congrArg (fun j => (e j).1) h
    simpa using this
  · intro j hj
    have hadj : (G.induce (S : Set V)).Adj (e i) (e j) :=
      e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset H _ _).mp hj)
    refine ⟨(e j).1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, (e j).2⟩,
      by simp⟩

/-- Canonical extension isomorphism `g7206ExtGraph (attach w) ≃g G.induce (insert w T)`. -/
private noncomputable def g7206ExtIso {T : Finset V} (e : g7206Graph ≃g G.induce (T : Set V))
    {w : V} (hw : w ∉ T) :
    g7206ExtGraph (g7206Attach G e w) ≃g G.induce ((insert w T : Finset V) : Set V) := by
  let f : Fin 8 → {x : V // x ∈ ((insert w T : Finset V) : Set V)} := fun i =>
    if hi : i.val < 7 then ⟨(e ⟨i.val, hi⟩).1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (e ⟨i.val, hi⟩).2)⟩
    else ⟨w, Finset.mem_coe.mpr (Finset.mem_insert_self w T)⟩
  have hf_inj : Function.Injective f := by
    intro i j h
    have hv := congrArg (Subtype.val : {x : V // x ∈ ((insert w T : Finset V) : Set V)} → V) h
    by_cases hi : i.val < 7 <;> by_cases hj : j.val < 7
    · simp only [f, hi, hj, ↓reduceDIte] at hv
      have := congrArg Fin.val (e.injective (Subtype.ext hv))
      exact Fin.ext this
    · simp only [f, hi, hj, ↓reduceDIte] at hv
      exact (hw (hv ▸ (e ⟨i.val, hi⟩).2)).elim
    · simp only [f, hi, hj, ↓reduceDIte] at hv
      exact (hw (hv.symm ▸ (e ⟨j.val, hj⟩).2)).elim
    · exact Fin.ext (by omega)
  have hT_card : T.card = 7 := by
    have := Fintype.card_congr e.toEquiv; simp [Fintype.card_coe] at this; exact this.symm
  have hf_bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, ?_⟩
    have hcard : Fintype.card { x : V // x ∈ (↑(insert w T) : Set V) } = (insert w T).card := by
      let eqv : { x : V // x ∈ (↑(insert w T) : Set V) } ≃ ↥(insert w T) :=
        { toFun := fun x => ⟨x.1, Finset.mem_coe.mp x.2⟩
          invFun := fun x => ⟨x.1, Finset.mem_coe.mpr x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eqv, Fintype.card_coe]
    rw [Fintype.card_fin, hcard, Finset.card_insert_of_notMem hw, hT_card]
  exact
    { Equiv.ofBijective f hf_bij with
      map_rel_iff' := fun {i j} => by
        change G.Adj (f i).1 (f j).1 ↔ (g7206ExtGraph (g7206Attach G e w)).Adj i j
        by_cases hi : i.val < 7 <;> by_cases hj : j.val < 7
        · simp only [f, g7206ExtGraph, hi, hj, ↓reduceDIte]
          exact e.map_rel_iff
        · simp only [f, g7206ExtGraph, hi, hj, ↓reduceDIte, g7206Attach, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨fun h => h.symm, fun h => h.symm⟩
        · simp only [f, g7206ExtGraph, hi, hj, ↓reduceDIte, g7206Attach, Finset.mem_filter,
            Finset.mem_univ, true_and]
        · simp only [f, g7206ExtGraph, hi, hj, ↓reduceDIte]
          exact ⟨fun h => G.loopless.irrefl w h, False.elim⟩ }

/-- Explicit Klein four-group automorphisms of `g7[206]` realizing all `7` pair orbits. -/
private lemma g7206ExtGraph_iso_orbit (P : Finset (Fin 7)) :
    (P = {4, 5} → Nonempty (g8911Graph ≃g g7206ExtGraph P)) ∧
    ((P = {0, 2} ∨ P = {1, 3}) → Nonempty (g8910Graph ≃g g7206ExtGraph P)) ∧
    ((P = {0, 5} ∨ P = {1, 5} ∨ P = {2, 4} ∨ P = {3, 4}) → Nonempty (g8912Graph ≃g g7206ExtGraph P)) := by
  let s1 : Fin 8 → Fin 8 := ![1, 0, 3, 2, 4, 5, 6, 7]
  let s2 : Fin 8 → Fin 8 := ![2, 3, 0, 1, 5, 4, 6, 7]
  let s3 : Fin 8 → Fin 8 := ![3, 2, 1, 0, 5, 4, 6, 7]
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; exact ⟨Iso.refl⟩
  · rintro (rfl | rfl)
    · exact ⟨Iso.refl⟩
    · exact ⟨mkFinIso s1 s1 (by decide) (by decide) (by decide)⟩
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Iso.refl⟩
    · exact ⟨mkFinIso s1 s1 (by decide) (by decide) (by decide)⟩
    · exact ⟨mkFinIso s2 s2 (by decide) (by decide) (by decide)⟩
    · exact ⟨mkFinIso s3 s3 (by decide) (by decide) (by decide)⟩

/-- Unified fiber-counting lemma for any `H₈ ∈ {g8911Graph, g8910Graph, g8912Graph}` with
corresponding forced-pair orbit `Orb ⊆ g7206ForcedPairs`. -/
private lemma inducedSubgraphCount_ext_eq_mul {k : ℕ} (hG : IsConwayFamily G k)
    (A₀ : Finset (Fin 7)) (Orb : Finset (Finset (Fin 7)))
    (hOrb_sub : Orb ⊆ g7206ForcedPairs)
    (hA₀_deg2 : ∀ i : Fin 8, ((g7206ExtGraph A₀).neighborFinset i).card = 2 ↔ i = 7)
    (hOrb_iff : ∀ P ∈ g7206ForcedPairs,
      Nonempty (g7206ExtGraph A₀ ≃g g7206ExtGraph P) ↔ P ∈ Orb) :
    inducedSubgraphCount G (g7206ExtGraph A₀) =
      Orb.card * inducedSubgraphCount G g7206Graph := by
  classical
  let H₈ := g7206ExtGraph A₀
  let C₈ : Finset (Finset V) :=
    Finset.univ.filter fun S : Finset V => Nonempty (H₈ ≃g G.induce (S : Set V))
  let C₇ : Finset (Finset V) :=
    Finset.univ.filter fun T : Finset V => Nonempty (g7206Graph ≃g G.induce (T : Set V))
  -- 1. `core7 G` maps `C₈` into `C₇`
  have hmaps : ∀ S ∈ C₈, core7 G S ∈ C₇ := by
    intro S hS
    obtain ⟨e⟩ := (Finset.mem_filter.mp hS).2
    have hcore_eq : core7 G S = S.erase (e 7).1 := by
      ext x
      simp only [core7, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxS, hdeg⟩
        refine ⟨fun h => hdeg ?_, hxS⟩
        rw [h, card_neighbor_inter_induce_eq e 7, (hA₀_deg2 7).mpr rfl]
      · rintro ⟨hx7, hxS⟩
        refine ⟨hxS, fun h2 => hx7 ?_⟩
        let i := e.symm ⟨x, hxS⟩
        have hxi : (e i).1 = x := by simp [i]
        have hi2 : (H₈.neighborFinset i).card = 2 := by
          rw [← card_neighbor_inter_induce_eq e i, hxi, h2]
        have hi7 : i = 7 := (hA₀_deg2 i).mp hi2
        rw [← hxi, hi7]
    let f : Fin 7 → {x : V // x ∈ (core7 G S : Set V)} := fun i =>
      ⟨(e i.castSucc).1, by
        rw [Finset.mem_coe, hcore_eq]
        refine Finset.mem_erase.mpr ⟨fun h => ?_, (e i.castSucc).2⟩
        have := e.injective (Subtype.ext h)
        have hlt : i.castSucc.val < 7 := i.isLt
        rw [this] at hlt; simp at hlt⟩
    have hf_inj : Function.Injective f := fun i j h => by
      have hv := congrArg (Subtype.val : {x : V // x ∈ (core7 G S : Set V)} → V) h
      have := e.injective (Subtype.ext hv)
      exact Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) this)
    have hS_card : S.card = 8 := by
      have := Fintype.card_congr e.toEquiv; simp [Fintype.card_coe] at this; exact this.symm
    have hcore_card : (core7 G S).card = 7 := by
      rw [hcore_eq, Finset.card_erase_of_mem (e 7).2, hS_card]
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [Fintype.card_coe, hcore_card]⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨{ Equiv.ofBijective f hf_bij with
      map_rel_iff' := fun {i j} => by
        change G.Adj (e i.castSucc).1 (e j.castSucc).1 ↔ g7206Graph.Adj i j
        have h1 : G.Adj (e i.castSucc).1 (e j.castSucc).1 ↔ H₈.Adj i.castSucc j.castSucc :=
          e.map_rel_iff
        rw [h1]
        dsimp only [H₈, g7206ExtGraph]
        simp [i.isLt, j.isLt] }⟩⟩
  -- 2. Every fiber over `T ∈ C₇` has exact cardinality `Orb.card`
  have hfib : ∀ T ∈ C₇, (C₈.filter fun S => core7 G S = T).card = Orb.card := by
    intro T hT
    obtain ⟨e⟩ := (Finset.mem_filter.mp hT).2
    have hforced := (conwayFamily_g7206_forced_pairs hG e).1
    have hdeg3 : ∀ i : Fin 7, 3 ≤ (g7206Graph.neighborFinset i).card := by decide
    have hcore_ins : ∀ {w : V}, w ∉ T → (G.neighborFinset w ∩ T).card = 2 →
        core7 G (insert w T) = T := by
      intro w hw hdeg2
      ext x
      simp only [core7, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hxw | hxT, hne2⟩
        · exfalso; rw [hxw] at hne2; apply hne2
          have hEq : G.neighborFinset w ∩ insert w T = G.neighborFinset w ∩ T := by
            ext y; simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left (fun h => G.loopless.irrefl w (h ▸ h1))⟩,
              fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
          rw [hEq, hdeg2]
        · exact hxT
      · intro hxT
        refine ⟨Or.inr hxT, fun h2 => ?_⟩
        have hge3 : 3 ≤ (G.neighborFinset x ∩ T).card := by
          let i := e.symm ⟨x, hxT⟩
          have hxi : (e i).1 = x := by simp [i]
          rw [← hxi, card_neighbor_inter_induce_eq e i]
          exact hdeg3 i
        have hle := Finset.card_le_card
          (Finset.inter_subset_inter (Finset.Subset.refl (G.neighborFinset x)) (Finset.subset_insert w T))
        omega
    symm
    refine Finset.card_bij
      (fun P hP => insert (hforced P (hOrb_sub hP)).choose T) ?_ ?_ ?_
    · intro P hP
      have hspec := (hforced P (hOrb_sub hP)).choose_spec.1
      set w := (hforced P (hOrb_sub hP)).choose
      have hdeg2 : (G.neighborFinset w ∩ T).card = 2 := by
        rw [← g7206Attach_card_eq e w, hspec.2, g7206ForcedPairs_card_two (hOrb_sub hP)]
      obtain ⟨φ⟩ := (hOrb_iff P (hOrb_sub hP)).mpr hP
      have hiso : Nonempty (H₈ ≃g G.induce ((insert w T : Finset V) : Set V)) := by
        have h2 := g7206ExtIso e hspec.1
        rw [hspec.2] at h2
        exact ⟨φ.trans h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiso⟩,
        hcore_ins hspec.1 hdeg2⟩
    · intro P₁ hP₁ P₂ hP₂ hEq
      have h1 := (hforced P₁ (hOrb_sub hP₁)).choose_spec.1
      have h2 := (hforced P₂ (hOrb_sub hP₂)).choose_spec.1
      set w₁ := (hforced P₁ (hOrb_sub hP₁)).choose
      set w₂ := (hforced P₂ (hOrb_sub hP₂)).choose
      have hw₁_mem : w₁ ∈ insert w₂ T := by rw [← hEq]; exact Finset.mem_insert_self w₁ T
      rcases Finset.mem_insert.mp hw₁_mem with hw12 | hw₁T
      · exact h1.2.symm.trans (hw12 ▸ h2.2)
      · exact (h1.1 hw₁T).elim
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSC₈, hcoreT⟩
      obtain ⟨eS⟩ := (Finset.mem_filter.mp hSC₈).2
      set w := (eS 7).1
      have hw_notT : w ∉ T := by
        intro hwT
        rw [← hcoreT] at hwT
        have hne2 := (Finset.mem_filter.mp hwT).2
        exact hne2 (by rw [card_neighbor_inter_induce_eq eS 7, (hA₀_deg2 7).mpr rfl])
      have hS_eq : S = insert w T := by
        ext x
        rw [← hcoreT]
        simp only [core7, Finset.mem_insert, Finset.mem_filter]
        constructor
        · intro hxS
          by_cases hxw : x = w
          · exact Or.inl hxw
          · right; refine ⟨hxS, fun h2 => hxw ?_⟩
            let i := eS.symm ⟨x, hxS⟩
            have hxi : (eS i).1 = x := by simp [i]
            have hi7 : i = 7 := (hA₀_deg2 i).mp (by rw [← card_neighbor_inter_induce_eq eS i, hxi, h2])
            rw [← hxi, hi7]
        · rintro (rfl | ⟨hxS, _⟩)
          · exact (eS 7).2
          · exact hxS
      have hdeg2 : (G.neighborFinset w ∩ T).card = 2 := by
        have h1 : (G.neighborFinset w ∩ S).card = 2 := by
          rw [card_neighbor_inter_induce_eq eS 7, (hA₀_deg2 7).mpr rfl]
        have hEq : G.neighborFinset w ∩ S = G.neighborFinset w ∩ T := by
          rw [hS_eq]; ext y
          simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left (fun h => G.loopless.irrefl w (h ▸ h1))⟩,
            fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
        rw [← hEq, h1]
      let P := g7206Attach G e w
      have hP_forced : P ∈ g7206ForcedPairs := by
        rw [← g7206_valid_ext_cards.2.2.2.1]
        exact Finset.mem_filter.mpr ⟨(conwayFamily_g7206_outer_deg_le_two hG e hw_notT).1,
          by rw [g7206Attach_card_eq e w, hdeg2]⟩
      have hP_orb : P ∈ Orb := by
        rw [← hOrb_iff P hP_forced]
        have h2 := g7206ExtIso e hw_notT
        rw [← hS_eq] at h2
        exact ⟨eS.trans h2.symm⟩
      have hw_eq : (hforced P hP_forced).choose = w :=
        ((hforced P hP_forced).choose_spec.2 w ⟨hw_notT, rfl⟩).symm
      exact ⟨P, hP_orb, by rw [hw_eq, hS_eq]⟩
  change C₈.card = Orb.card * C₇.card
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
      Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Main Exact Conway-Family Subgraph Identities (`#g8[912] = 2·#g8[910] = 4·#g8[911] = 4·#g7[206]`):**
In **EVERY** Conway-family graph `IsConwayFamily G k` (`srg(v, k, 1, 2)` for any `k`), unconditionally
(zero `#L₂(3) = 0` assumption, zero symmetry assumption, zero spectral theory):
1. `#g8[911] = #g7[206]`;
2. `#g8[910] = 2 · #g7[206]`;
3. `#g8[912] = 4 · #g7[206]`;
4. `#g8[912] = 2 · #g8[910]` and `#g8[912] = 4 · #g8[911]`. -/
theorem conwayFamily_g8_912_910_911_identities {k : ℕ} (hG : IsConwayFamily G k) :
    inducedSubgraphCount G g8911Graph = inducedSubgraphCount G g7206Graph ∧
    inducedSubgraphCount G g8910Graph = 2 * inducedSubgraphCount G g7206Graph ∧
    inducedSubgraphCount G g8912Graph = 4 * inducedSubgraphCount G g7206Graph ∧
    inducedSubgraphCount G g8912Graph = 2 * inducedSubgraphCount G g8910Graph ∧
    inducedSubgraphCount G g8912Graph = 4 * inducedSubgraphCount G g8911Graph := by
  obtain ⟨_, _, _, hno_11_10, hno_11_12, hno_10_12⟩ := g8911_g8910_g8912_atlas_iso_and_noniso
  have hP_split : ∀ P ∈ g7206ForcedPairs,
      P = {4, 5} ∨ (P = {0, 2} ∨ P = {1, 3}) ∨
      (P = {0, 5} ∨ P = {1, 5} ∨ P = {2, 4} ∨ P = {3, 4}) := by
    intro P hP
    simp only [g7206ForcedPairs, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have h911 : inducedSubgraphCount G g8911Graph = 1 * inducedSubgraphCount G g7206Graph := by
    have hsub : ({{4, 5}} : Finset (Finset (Fin 7))) ⊆ g7206ForcedPairs := by
      intro P hP; simp only [Finset.mem_singleton] at hP; subst hP; simp [g7206ForcedPairs]
    have h := inducedSubgraphCount_ext_eq_mul hG {4, 5} {{4, 5}} hsub (by decide) (by
      intro P hP
      constructor
      · intro ⟨e⟩
        rcases hP_split P hP with rfl | h10 | h12
        · simp
        · obtain ⟨φ⟩ := (g7206ExtGraph_iso_orbit P).2.1 h10
          exact (hno_11_10.false (e.trans φ.symm)).elim
        · obtain ⟨φ⟩ := (g7206ExtGraph_iso_orbit P).2.2 h12
          exact (hno_11_12.false (e.trans φ.symm)).elim
      · intro hmem
        exact (g7206ExtGraph_iso_orbit P).1 (Finset.mem_singleton.mp hmem))
    simpa [g8911Graph] using h
  have h910 : inducedSubgraphCount G g8910Graph = 2 * inducedSubgraphCount G g7206Graph := by
    have hsub : ({{0, 2}, {1, 3}} : Finset (Finset (Fin 7))) ⊆ g7206ForcedPairs := by
      intro P hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl <;> simp [g7206ForcedPairs]
    have hcard : ({{0, 2}, {1, 3}} : Finset (Finset (Fin 7))).card = 2 :=
      Finset.card_pair (pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 1) (by decide : (0 : Fin 7) ≠ 3))
    have h := inducedSubgraphCount_ext_eq_mul hG {0, 2} {{0, 2}, {1, 3}} hsub (by decide) (by
      intro P hP
      constructor
      · intro ⟨e⟩
        rcases hP_split P hP with h11 | (rfl | rfl) | h12
        · obtain ⟨φ⟩ := (g7206ExtGraph_iso_orbit P).1 h11
          exact (hno_11_10.false (φ.trans e.symm)).elim
        · simp
        · simp
        · obtain ⟨φ⟩ := (g7206ExtGraph_iso_orbit P).2.2 h12
          exact (hno_10_12.false (e.trans φ.symm)).elim
      · intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact (g7206ExtGraph_iso_orbit P).2.1 hmem)
    rw [hcard] at h; exact h
  have h912 : inducedSubgraphCount G g8912Graph = 4 * inducedSubgraphCount G g7206Graph := by
    let Orb12 : Finset (Finset (Fin 7)) := {{0, 5}, {1, 5}, {2, 4}, {3, 4}}
    have hsub : Orb12 ⊆ g7206ForcedPairs := by
      intro P hP; simp only [Orb12, Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl | rfl | rfl <;> simp [g7206ForcedPairs]
    have hcard : Orb12.card = 4 := by
      dsimp only [Orb12]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
      · simp [pair_ne_of_not_mem (by decide : (2 : Fin 7) ≠ 3) (by decide : (2 : Fin 7) ≠ 4)]
      · simp [pair_ne_of_not_mem (by decide : (1 : Fin 7) ≠ 2) (by decide : (1 : Fin 7) ≠ 4),
              pair_ne_of_not_mem (by decide : (1 : Fin 7) ≠ 3) (by decide : (1 : Fin 7) ≠ 4)]
      · simp [pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 1) (by decide : (0 : Fin 7) ≠ 5),
              pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 2) (by decide : (0 : Fin 7) ≠ 4),
              pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 3) (by decide : (0 : Fin 7) ≠ 4)]
    have h := inducedSubgraphCount_ext_eq_mul hG {0, 5} Orb12 hsub (by decide) (by
      intro P hP
      constructor
      · intro ⟨e⟩
        rcases hP_split P hP with h11 | h10 | h12
        · obtain ⟨φ⟩ := (g7206ExtGraph_iso_orbit P).1 h11
          exact (hno_11_12.false (φ.trans e.symm)).elim
        · obtain ⟨φ⟩ := (g7206ExtGraph_iso_orbit P).2.1 h10
          exact (hno_10_12.false (φ.trans e.symm)).elim
        · simp only [Orb12, Finset.mem_insert, Finset.mem_singleton]; exact h12
      · intro hmem
        simp only [Orb12, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact (g7206ExtGraph_iso_orbit P).2.2 hmem)
    rw [hcard] at h; exact h
  rw [one_mul] at h911
  refine ⟨h911, h910, h912, by omega, by omega⟩

/-- **Literal Atlas Version (`g8[911]`, `g8[910]`, `g8[912]` from `masks[8][911, 910, 912]`):**
Exact identities transported to `g8911Atlas`, `g8910Atlas`, `g8912Atlas` in every `srg(v, k, 1, 2)`. -/
theorem conwayFamily_g8_912_910_911_atlas_identities {k : ℕ} (hG : IsConwayFamily G k) :
    inducedSubgraphCount G g8911Atlas = inducedSubgraphCount G g7206Graph ∧
    inducedSubgraphCount G g8910Atlas = 2 * inducedSubgraphCount G g7206Graph ∧
    inducedSubgraphCount G g8912Atlas = 4 * inducedSubgraphCount G g7206Graph ∧
    inducedSubgraphCount G g8912Atlas = 2 * inducedSubgraphCount G g8910Atlas ∧
    inducedSubgraphCount G g8912Atlas = 4 * inducedSubgraphCount G g8911Atlas := by
  obtain ⟨⟨e11⟩, ⟨e10⟩, ⟨e12⟩, _, _, _⟩ := g8911_g8910_g8912_atlas_iso_and_noniso
  rw [← inducedSubgraphCount_congr G e11, ← inducedSubgraphCount_congr G e10,
      ← inducedSubgraphCount_congr G e12]
  exact conwayFamily_g8_912_910_911_identities hG

/-! ### Section 4: Corollaries (Conway-99 `[23, 62, 7]` Profile, Wave-34 Bounds, `L₂(3)` Vanishing) -/

private lemma g7206_deg_add_forced_card (i : Fin 7) :
    (g7206Graph.neighborFinset i).card +
      (g7206ForcedPairs.filter fun P => i ∈ P).card =
      if i = 6 then 4 else if i = 4 ∨ i = 5 then 6 else 5 := by
  have h1 : (g7206Graph.neighborFinset i).card = if i = 6 then 4 else 3 := by
    revert i; decide
  have h2 : (g7206ForcedPairs.filter fun P => i ∈ P).card =
      if i = 6 then 0 else if i = 4 ∨ i = 5 then 3 else 2 := by
    have hflt : (g7206ForcedPairs.filter fun P => i ∈ P).card =
        (if i ∈ ({4, 5} : Finset (Fin 7)) then 1 else 0) +
        (if i ∈ ({0, 2} : Finset (Fin 7)) then 1 else 0) +
        (if i ∈ ({1, 3} : Finset (Fin 7)) then 1 else 0) +
        (if i ∈ ({0, 5} : Finset (Fin 7)) then 1 else 0) +
        (if i ∈ ({1, 5} : Finset (Fin 7)) then 1 else 0) +
        (if i ∈ ({2, 4} : Finset (Fin 7)) then 1 else 0) +
        (if i ∈ ({3, 4} : Finset (Fin 7)) then 1 else 0) := by
      rw [Finset.card_filter]
      dsimp only [g7206ForcedPairs]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
          Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · omega
      · simp [pair_ne_of_not_mem (by decide : (2 : Fin 7) ≠ 3) (by decide : (2 : Fin 7) ≠ 4)]
      · simp [pair_ne_of_not_mem (by decide : (1 : Fin 7) ≠ 2) (by decide : (1 : Fin 7) ≠ 4),
              pair_ne_of_not_mem (by decide : (1 : Fin 7) ≠ 3) (by decide : (1 : Fin 7) ≠ 4)]
      · simp [pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 1) (by decide : (0 : Fin 7) ≠ 5),
              pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 2) (by decide : (0 : Fin 7) ≠ 4),
              pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 3) (by decide : (0 : Fin 7) ≠ 4)]
      · simp [pair_ne_of_not_mem (by decide : (1 : Fin 7) ≠ 0) (by decide : (1 : Fin 7) ≠ 5),
              pair_ne_of_not_mem_snd (by decide : (3 : Fin 7) ≠ 1) (by decide : (3 : Fin 7) ≠ 5),
              pair_ne_of_not_mem (by decide : (1 : Fin 7) ≠ 2) (by decide : (1 : Fin 7) ≠ 4),
              pair_ne_of_not_mem (by decide : (1 : Fin 7) ≠ 3) (by decide : (1 : Fin 7) ≠ 4)]
      · simp [pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 1) (by decide : (0 : Fin 7) ≠ 3),
              pair_ne_of_not_mem_snd (by decide : (2 : Fin 7) ≠ 0) (by decide : (2 : Fin 7) ≠ 5),
              pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 1) (by decide : (0 : Fin 7) ≠ 5),
              pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 2) (by decide : (0 : Fin 7) ≠ 4),
              pair_ne_of_not_mem (by decide : (0 : Fin 7) ≠ 3) (by decide : (0 : Fin 7) ≠ 4)]
      · simp [pair_ne_of_not_mem (by decide : (4 : Fin 7) ≠ 0) (by decide : (4 : Fin 7) ≠ 2),
              pair_ne_of_not_mem (by decide : (4 : Fin 7) ≠ 1) (by decide : (4 : Fin 7) ≠ 3),
              pair_ne_of_not_mem (by decide : (4 : Fin 7) ≠ 0) (by decide : (4 : Fin 7) ≠ 5),
              pair_ne_of_not_mem (by decide : (4 : Fin 7) ≠ 1) (by decide : (4 : Fin 7) ≠ 5),
              pair_ne_of_not_mem_snd (by decide : (5 : Fin 7) ≠ 2) (by decide : (5 : Fin 7) ≠ 4),
              pair_ne_of_not_mem_snd (by decide : (5 : Fin 7) ≠ 3) (by decide : (5 : Fin 7) ≠ 4)]
    rw [hflt]
    revert i; decide
  rw [h1, h2]
  revert i; decide

/-- **Unconditional Conway-99 `g7[206]` Unique Outer Profile (`[23 W₀, 62 S₆₂, 7 P₇]`):**
In any Conway-99 graph, every induced copy `T ≅ g7[206]` partitions the `92` outer vertices into
exact `23` degree-`0` vertices `W₀`, `62` degree-`1` singletons (`|S₆| = 10`, `|S₀..₃| = 9`,
`|S₄,₅| = 8`), and `7` degree-`2` forced-pair vertices `P₇`. -/
theorem conway99_g7206_unique_outer_profile (hG : IsConway99 G)
    {T : Finset V} (e : g7206Graph ≃g G.induce (T : Set V)) :
    let W0 := Finset.univ.filter fun w : V => w ∉ T ∧ (G.neighborFinset w ∩ T).card = 0
    let S1 := Finset.univ.filter fun w : V => w ∉ T ∧ (G.neighborFinset w ∩ T).card = 1
    let P7 := Finset.univ.filter fun w : V => w ∉ T ∧ (G.neighborFinset w ∩ T).card = 2
    W0.card = 23 ∧ S1.card = 62 ∧ P7.card = 7 ∧
    ∀ i : Fin 7,
      (Finset.univ.filter fun w : V => w ∉ T ∧ g7206Attach G e w = {i}).card =
        if i = 6 then 10 else if i = 4 ∨ i = 5 then 8 else 9 := by
  intro W0 S1 P7
  obtain ⟨hforced, hP7_card, _⟩ := conwayFamily_g7206_forced_pairs hG.srg e
  have hT_card : T.card = 7 := by
    have := Fintype.card_congr e.toEquiv; simp [Fintype.card_coe] at this; exact this.symm
  have hsing : ∀ i : Fin 7,
      (Finset.univ.filter fun w : V => w ∉ T ∧ g7206Attach G e w = {i}).card =
        if i = 6 then 10 else if i = 4 ∨ i = 5 then 8 else 9 := by
    intro i
    let Si := Finset.univ.filter fun w : V => w ∉ T ∧ g7206Attach G e w = {i}
    let Pi := Finset.univ.filter fun w : V =>
      w ∉ T ∧ (G.neighborFinset w ∩ T).card = 2 ∧ G.Adj w (e i).1
    have hPi_card : Pi.card = (g7206ForcedPairs.filter fun P => i ∈ P).card := by
      refine Finset.card_bij (fun w _ => g7206Attach G e w) ?_ ?_ ?_
      · intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨hw_notT, hdeg2, hwi⟩
        have hP : g7206Attach G e w ∈ g7206ForcedPairs := by
          rw [← g7206_valid_ext_cards.2.2.2.1]
          exact Finset.mem_filter.mpr
            ⟨(conwayFamily_g7206_outer_deg_le_two hG.srg e hw_notT).1,
             by rw [g7206Attach_card_eq e w, hdeg2]⟩
        exact Finset.mem_filter.mpr ⟨hP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩⟩
      · intro w₁ hw₁ w₂ hw₂ hEq
        rcases (Finset.mem_filter.mp hw₁).2 with ⟨hw₁_notT, hdeg₁, _⟩
        rcases (Finset.mem_filter.mp hw₂).2 with ⟨hw₂_notT, _, _⟩
        have hP : g7206Attach G e w₁ ∈ g7206ForcedPairs := by
          rw [← g7206_valid_ext_cards.2.2.2.1]
          exact Finset.mem_filter.mpr
            ⟨(conwayFamily_g7206_outer_deg_le_two hG.srg e hw₁_notT).1,
             by rw [g7206Attach_card_eq e w₁, hdeg₁]⟩
        obtain ⟨w₀, _, hw₀_uniq⟩ := hforced _ hP
        exact (hw₀_uniq w₁ ⟨hw₁_notT, rfl⟩).trans (hw₀_uniq w₂ ⟨hw₂_notT, hEq.symm⟩).symm
      · intro P hP
        rcases Finset.mem_filter.mp hP with ⟨hPf, hiP⟩
        obtain ⟨w, ⟨hw_notT, hEq⟩, _⟩ := hforced P hPf
        have hi_att : i ∈ g7206Attach G e w := hEq.symm ▸ hiP
        have hwi : G.Adj w (e i).1 := (Finset.mem_filter.mp hi_att).2
        exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_notT,
          by rw [← g7206Attach_card_eq e w, hEq, g7206ForcedPairs_card_two hPf], hwi⟩, hEq⟩
    have hsplit : G.neighborFinset (e i).1 \ T = Si ∪ Pi := by
      ext w
      simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_union, Si, Pi,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hiw, hw_notT⟩
        have hle2 := (conwayFamily_g7206_outer_deg_le_two hG.srg e hw_notT).2
        have hi_in : i ∈ g7206Attach G e w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiw.symm⟩
        have hpos : 1 ≤ (G.neighborFinset w ∩ T).card := by
          rw [← g7206Attach_card_eq e w]; exact Finset.card_pos.mpr ⟨i, hi_in⟩
        by_cases h2 : (G.neighborFinset w ∩ T).card = 2
        · exact Or.inr ⟨hw_notT, h2, hiw.symm⟩
        · left; refine ⟨hw_notT, ?_⟩
          have h1 : (g7206Attach G e w).card = 1 := by rw [g7206Attach_card_eq e w]; omega
          exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi_in)
            (by rw [Finset.card_singleton, h1])).symm
      · rintro (⟨hw_notT, hEq⟩ | ⟨hw_notT, _, hwi⟩)
        · have hi_in : i ∈ g7206Attach G e w := by rw [hEq]; simp
          exact ⟨(Finset.mem_filter.mp hi_in).2.symm, hw_notT⟩
        · exact ⟨hwi.symm, hw_notT⟩
    have hdisj : Disjoint Si Pi := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      have hEq := (Finset.mem_filter.mp h1).2.2
      have hdeg2 := (Finset.mem_filter.mp h2).2.2.1
      have h1' : (G.neighborFinset w ∩ T).card = 1 := by
        rw [← g7206Attach_card_eq e w, hEq, Finset.card_singleton]
      omega
    have htot : (G.neighborFinset (e i).1 \ T).card + (g7206Graph.neighborFinset i).card = 14 := by
      have h1 := Finset.card_sdiff_add_card_inter (G.neighborFinset (e i).1) T
      rw [hG.srg.deg (e i).1, card_neighbor_inter_induce_eq e i] at h1
      exact h1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hPi_card] at htot
    have hnum := g7206_deg_add_forced_card i
    change Si.card = if i = 6 then 10 else if i = 4 ∨ i = 5 then 8 else 9
    split_ifs at hnum ⊢ <;> omega
  have hS1_eq : S1 = (Finset.univ : Finset (Fin 7)).biUnion
      (fun i => Finset.univ.filter fun w : V => w ∉ T ∧ g7206Attach G e w = {i}) := by
    ext w
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hw_notT, hdeg1⟩
      rw [← g7206Attach_card_eq e w] at hdeg1
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hdeg1
      exact ⟨i, hw_notT, hi⟩
    · rintro ⟨i, hw_notT, hEq⟩
      exact ⟨hw_notT, by rw [← g7206Attach_card_eq e w, hEq, Finset.card_singleton]⟩
  have hS1_disj : ((Finset.univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint
      (fun i => Finset.univ.filter fun w : V => w ∉ T ∧ g7206Attach G e w = {i}) := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w h1 h2
    have hEq : ({i} : Finset (Fin 7)) = {j} :=
      (Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2
    exact hij (Finset.singleton_injective hEq)
  have hS1_card : S1.card = 62 := by
    rw [hS1_eq, Finset.card_biUnion hS1_disj, Finset.sum_congr rfl (fun i _ => hsing i)]
    decide
  have hpart : Finset.univ \ T = W0 ∪ (S1 ∪ P7) := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, W0, S1, P7,
      Finset.mem_filter]
    constructor
    · intro hw_notT
      have hle2 := (conwayFamily_g7206_outer_deg_le_two hG.srg e hw_notT).2
      by_cases h0 : (G.neighborFinset w ∩ T).card = 0
      · exact Or.inl ⟨hw_notT, h0⟩
      · by_cases h1 : (G.neighborFinset w ∩ T).card = 1
        · exact Or.inr (Or.inl ⟨hw_notT, h1⟩)
        · exact Or.inr (Or.inr ⟨hw_notT, by omega⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint S1 P7 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
  have hd0 : Disjoint W0 (S1 ∪ P7) := by
    rw [Finset.disjoint_left]; intro w h0 h12
    have := (Finset.mem_filter.mp h0).2.2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have := (Finset.mem_filter.mp h1).2.2; omega
    · have := (Finset.mem_filter.mp h2).2.2; omega
  have houter : (Finset.univ \ T).card = 92 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    rw [Finset.card_univ, hG.card_eq, hT_card] at h; omega
  rw [hpart, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd1,
      hS1_card, hP7_card] at houter
  exact ⟨by omega, hS1_card, hP7_card, hsing⟩

/-- **Wave-34 Bound Propagation Corollary (`#g8[912] ≤ 4 B ⇒ #g8[910] ≤ 2 B ∧ #g8[911] = #g7[206] ≤ B`):**
In particular, Wave 34's certified `#g8[912] ≤ 7,276 = 4 · 1,819` immediately enforces
`#g8[910] ≤ 3,638` and `#g8[911] = #g7[206] ≤ 1,819` in every Conway-99 graph. -/
theorem conway99_g8_912_bound_implies_910_911_7206 {k : ℕ} (hG : IsConwayFamily G k) (B : ℕ)
    (hB : inducedSubgraphCount G g8912Atlas ≤ 4 * B) :
    inducedSubgraphCount G g8910Atlas ≤ 2 * B ∧
    inducedSubgraphCount G g8911Atlas ≤ B ∧
    inducedSubgraphCount G g7206Graph ≤ B := by
  obtain ⟨h11, h10, h12, _, _⟩ := conwayFamily_g8_912_910_911_atlas_identities hG
  omega

/-- **`L₂(3)` / Small-Order Vanishing Corollary (`|V| < 14 ⇒ #g7[206] = #g8[911] = #g8[910] = #g8[912] = 0`):**
Because every copy of `g7[206]` forces `14` distinct vertices `T ∪ P₇(T)`, no Conway-family graph
with `< 14` vertices (in particular `L₂(3) = srg(9, 4, 1, 2)`) contains an induced `g7[206]`,
`g8[911]`, `g8[910]`, or `g8[912]`. -/
theorem l23_no_g7206_g8911_g8910_g8912 {k : ℕ} (hG : IsConwayFamily G k)
    (hlt : Fintype.card V < 14) :
    inducedSubgraphCount G g7206Graph = 0 ∧
    inducedSubgraphCount G g8911Atlas = 0 ∧
    inducedSubgraphCount G g8910Atlas = 0 ∧
    inducedSubgraphCount G g8912Atlas = 0 := by
  classical
  have h0 : inducedSubgraphCount G g7206Graph = 0 := by
    unfold inducedSubgraphCount
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro T hT
    obtain ⟨e⟩ := (Finset.mem_filter.mp hT).2
    have h14 := (conwayFamily_g7206_forced_pairs hG e).2.2
    omega
  obtain ⟨h11, h10, h12, _, _⟩ := conwayFamily_g8_912_910_911_atlas_identities hG
  omega

end GlobalIdentities

end Graphs.Conway99
