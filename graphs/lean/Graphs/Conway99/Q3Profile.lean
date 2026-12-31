import Graphs.Conway99.G8915Profile1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Unconditional `Q₃ = g8[859]` Unique Outer-Vertex Profile `[23, 48, 12, 8]` & Pure-`ℤ` Rayleigh Bound

This module formalizes the Wave-30 / `IDEAS.md` v3 (`[V3-4]`) zero-computer, zero-floating-point,
zero-symmetry theorem for induced `3`-cubes `Q₃ = {0, 1}³` (`g8[859]`) inside **ANY** Conway-99
graph `G = srg(99, 14, 1, 2)` — requiring **NO `#L₂(3) = 0` assumption** and **NO automorphism-group
assumption**:

1. **Exact `25` valid Conway-local extensions (`q3_valid_ext_cards`, `conway99_q3_outer_deg_le_two`):**
   `Q₃` is bipartite (`parity 0` vs `parity 1`), and any two distinct vertices of the same parity
   have Hamming distance `2` and `cn_{Q₃}(u, v) = 2 = μ`. By pigeonhole, every `3`-subset of `Q₃`
   contains a Hamming-distance-`2` pair, forcing `|N(w) ∩ H| ≤ 2` for every outer vertex `w ∉ H`
   and restricting `attachSetQ3 e w` to exact `25` subsets:
   `1` empty (`∅`), `8` singletons (`{u}`), `12` cube edges (`E₁₂`), and `4` antipodal pairs (`A₈`).
2. **Unique unconditional outer-vertex profile (`conway99_q3_unique_outer_profile`):**
   Every induced `H ≅ Q₃` in ANY Conway-99 graph has exact outer partition
   **`[23 W₀, 48 S₄₈, 12 E₁₂, 8 A₈]`** (`23 + 48 + 12 + 8 = 91`):
   - `1` vertex per cube edge (`|E₁₂| = 12`),
   - `2` vertices per antipodal pair (`|A₈| = 8`, `|P₂₀| = |E₁₂ ∪ A₈| = 20`),
   - `6` singletons per cube vertex (`|S_u| = 6` for every `u ∈ Q₃`, `|S₄₈| = 48`), and
   - `23` non-neighbors (`|W₀| = 23`).
3. **Exact singleton inner edges (`conway99_q3_singleton_inner_edges`):**
   For EVERY `u ∈ Q₃`, **`e(S_u, S_u) = 2`** (`dirEdgeCount G S_u S_u = 4`), proved directly from
   `N(e u) ≅ 7 K₂`: the `3` `Q₃`-neighbors pair with `E₁₂ ∩ N(e u)`, the `2` non-adjacent
   `A₈`-neighbors pair with `2` vertices of `S_u`, leaving `2 K₂` inside `S_u`.
4. **Exact pointwise & global `W₀`/`P₂₀` identities (`conway99_q3_pointwise_w0_p20_degrees`,
   `conway99_q3_w0_p20_edge_identities_and_rayleigh`):**
   - `d_{P₂₀}(w) = 2 + d_{W₀}(w)` for every `w ∈ W₀`,
   - `d_{W₀}(p) = 4 + d_{P₂₀}(p)` for every `p ∈ P₂₀`,
   - `E[P₂₀, W₀] = 80 + 2 |E(P₂₀)|`, and
   - **`e(W₀, W₀) = 17 + |E(P₂₀)|`** (`dirEdgeCount G W₀ W₀ = 34 + dirEdgeCount G P₂₀ P₂₀`).
5. **Universal pure-`ℤ` subset Rayleigh bound (`conway99_subset_rayleigh_bound`) & `Q₃` ceiling
   (`conway99_q3_w0_p20_edge_identities_and_rayleigh`):**
   Applying `conway99_rayleigh_le_three_int` to the zero-sum integer vector
   `f v = (if v ∈ S then 99 else 0) - |S|` yields `99 · dirEdgeCount G S S ≤ 297 |S| + 11 |S|²`
   for any `S ⊆ V`. At `S = W₀` (`|W₀| = 23`), `99 · 2 e(W₀, W₀) ≤ 12650` gives
   **`2 e(W₀, W₀) ≤ 127`**, **`e(W₀, W₀) ≤ 63`**, and **`|E(P₂₀)| ≤ 46`**!
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

/-! ### Section 1: Pure `Fin 8` Combinatorics of `Q₃ = g8[859]` and its `25` Valid Extensions -/

section Q3Defs

/-- The `3`-dimensional hypercube `Q₃ = {0, 1}³` (`g8[859]`): `8` vertices, `12` edges, `3`-regular
bipartite graph on `Fin 8` where two vertices are adjacent iff their bitmasks differ in one bit. -/
def q3 : SimpleGraph (Fin 8) where
  Adj i j := i.val ^^^ j.val = 1 ∨ i.val ^^^ j.val = 2 ∨ i.val ^^^ j.val = 4
  symm := ⟨fun _ _ h => by simpa only [Nat.xor_comm] using h⟩
  loopless := ⟨fun i h => by simp only [Nat.xor_self] at h; omega⟩

instance : DecidableRel q3.Adj := fun i j => by
  unfold q3; infer_instance

/-- Antipodal vertex `7 - u` (`u ^^^ 7`) in `Q₃`. -/
def q3Antipode (u : Fin 8) : Fin 8 :=
  ⟨7 - u.val, by omega⟩

/-- Bipartition parity of `u ∈ Q₃` (`0` for `{0, 3, 5, 6}`, `1` for `{1, 2, 4, 7}`). -/
private def q3Parity (u : Fin 8) : Bool :=
  match u.val with
  | 0 | 3 | 5 | 6 => false
  | _ => true

/-- Indexed `12` edge pairs of `Q₃`. -/
def q3Edge12 (k : Fin 12) : Finset (Fin 8) :=
  match k.val with
  | 0  => {0, 1}
  | 1  => {0, 2}
  | 2  => {0, 4}
  | 3  => {1, 3}
  | 4  => {1, 5}
  | 5  => {2, 3}
  | 6  => {2, 6}
  | 7  => {3, 7}
  | 8  => {4, 5}
  | 9  => {4, 6}
  | 10 => {5, 7}
  | _  => {6, 7}

/-- Explicit endpoints of the `12` edges of `Q₃`. -/
private def q3Edge12Pair (k : Fin 12) : Fin 8 × Fin 8 :=
  match k.val with
  | 0  => (0, 1)
  | 1  => (0, 2)
  | 2  => (0, 4)
  | 3  => (1, 3)
  | 4  => (1, 5)
  | 5  => (2, 3)
  | 6  => (2, 6)
  | 7  => (3, 7)
  | 8  => (4, 5)
  | 9  => (4, 6)
  | 10 => (5, 7)
  | _  => (6, 7)

/-- Indexed `4` antipodal pairs of `Q₃`: `{0, 7}, {1, 6}, {2, 5}, {3, 4}`. -/
def q3Antipode4 (k : Fin 4) : Finset (Fin 8) :=
  match k.val with
  | 0 => {0, 7}
  | 1 => {1, 6}
  | 2 => {2, 5}
  | _ => {3, 4}

/-- Explicit endpoints of the `4` antipodal pairs of `Q₃`. -/
private def q3Antipode4Pair (k : Fin 4) : Fin 8 × Fin 8 :=
  match k.val with
  | 0 => (0, 7)
  | 1 => (1, 6)
  | 2 => (2, 5)
  | _ => (3, 4)

/-- Pairwise Conway-local `1`-vertex extension validity for `S ⊆ Fin 8` on `Q₃`:
every distinct pair `{u, v} ⊆ S` leaves room for an outer common neighbor (`cn_{Q₃} + 1 ≤ λ/μ`). -/
def IsValidQ3Ext (S : Finset (Fin 8)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
    (q3.neighborFinset u ∩ q3.neighborFinset v).card + 1 ≤
      if q3.Adj u v then 1 else 2

instance (S : Finset (Fin 8)) : Decidable (IsValidQ3Ext S) := by
  unfold IsValidQ3Ext; infer_instance

/-- All Conway-local `1`-vertex extensions of `Q₃` (`25` subsets of `Fin 8`). -/
def validQ3Ext25 : Finset (Finset (Fin 8)) :=
  Finset.univ.filter IsValidQ3Ext

/-- Any two distinct vertices of `Q₃` with the same parity have Hamming distance `2` and
exact `2` common neighbors inside `Q₃` (violating `cn + 1 ≤ 2`). -/
private lemma q3_same_parity_cn_eq_two (u v : Fin 8) (huv : u ≠ v)
    (hp : q3Parity u = q3Parity v) :
    ¬ ((q3.neighborFinset u ∩ q3.neighborFinset v).card + 1 ≤ if q3.Adj u v then 1 else 2) := by
  revert u v huv hp; decide

private lemma q3_pair_valid_iff (u v : Fin 8) (huv : u ≠ v) :
    ((q3.neighborFinset u ∩ q3.neighborFinset v).card + 1 ≤ if q3.Adj u v then 1 else 2) ↔
    (∃ k : Fin 12, ({u, v} : Finset (Fin 8)) = q3Edge12 k) ∨
    (∃ k : Fin 4, ({u, v} : Finset (Fin 8)) = q3Antipode4 k) := by
  revert u v huv; decide

private lemma q3_isValid_iff (S : Finset (Fin 8)) :
    IsValidQ3Ext S ↔
      S = ∅ ∨ (∃ u : Fin 8, S = {u}) ∨
      (∃ k : Fin 12, S = q3Edge12 k) ∨ (∃ k : Fin 4, S = q3Antipode4 k) := by
  constructor
  · intro hvalid
    by_cases h0 : S.card = 0
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    by_cases h1 : S.card = 1
    · exact Or.inr (Or.inl (Finset.card_eq_one.mp h1))
    by_cases h2 : S.card = 2
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
      rcases (q3_pair_valid_iff u v huv).mp (hvalid u (by simp) v (by simp) huv) with he | ha
      · exact Or.inr (Or.inr (Or.inl he))
      · exact Or.inr (Or.inr (Or.inr ha))
    · exfalso
      -- Pigeonhole on `q3Parity : Fin 8 → Bool`: `|S| ≥ 3 > 2 = |Bool|` gives a same-parity pair!
      have hgt2 : 2 < S.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hcard_er : 0 < ((S.erase a).erase b).card := by
        have h1' : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
        have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
        have h2' : ((S.erase a).erase b).card = (S.erase a).card - 1 := Finset.card_erase_of_mem hb'
        omega
      obtain ⟨c, hc_er⟩ := Finset.card_pos.mp hcard_er
      have hcb : c ≠ b := (Finset.mem_erase.mp hc_er).1
      have hc_er1 : c ∈ S.erase a := (Finset.mem_erase.mp hc_er).2
      have hca : c ≠ a := (Finset.mem_erase.mp hc_er1).1
      have hc : c ∈ S := (Finset.mem_erase.mp hc_er1).2
      have hbool : q3Parity a = q3Parity b ∨ q3Parity a = q3Parity c ∨ q3Parity b = q3Parity c := by
        cases hpa : q3Parity a <;> cases hpb : q3Parity b <;> cases hpc : q3Parity c <;> simp
      rcases hbool with hp | hp | hp
      · exact q3_same_parity_cn_eq_two a b hab hp (hvalid a ha b hb hab)
      · exact q3_same_parity_cn_eq_two a c hca.symm hp (hvalid a ha c hc hca.symm)
      · exact q3_same_parity_cn_eq_two b c hcb.symm hp (hvalid b hb c hc hcb.symm)
  · rintro (rfl | ⟨u, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact fun _ h => (Finset.notMem_empty _ h).elim
    · intro a ha b hb hab
      exfalso; exact hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)
    · exact (by decide : ∀ j : Fin 12, IsValidQ3Ext (q3Edge12 j)) k
    · exact (by decide : ∀ j : Fin 4, IsValidQ3Ext (q3Antipode4 j)) k

/-- **Exact `25` Conway-Local `1`-Vertex Extensions of `Q₃ = g8[859]`:**
`1` empty + `8` singletons + `12` edges (`E₁₂`) + `4` antipodal pairs (`A₈`), and `0` extensions
of cardinality `≥ 3`. -/
theorem q3_valid_ext_cards :
    validQ3Ext25.card = 25 ∧
    ∀ S ∈ validQ3Ext25, S.card ≤ 2 := by
  have heq : validQ3Ext25 =
      {∅} ∪ (Finset.univ.image fun u : Fin 8 => ({u} : Finset (Fin 8))) ∪
      (Finset.univ.image q3Edge12) ∪ (Finset.univ.image q3Antipode4) := by
    ext S
    simp only [validQ3Ext25, Finset.mem_filter, Finset.mem_univ, true_and,
      q3_isValid_iff, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
    tauto
  have hcard_e : ∀ k : Fin 12, (q3Edge12 k).card = 2 := by decide
  have hcard_a : ∀ k : Fin 4, (q3Antipode4 k).card = 2 := by decide
  have hinj_e : Function.Injective q3Edge12 := by intro a b h; revert a b h; decide
  have hinj_a : Function.Injective q3Antipode4 := by intro a b h; revert a b h; decide
  have hdisj_ea : ∀ (i : Fin 12) (j : Fin 4), q3Edge12 i ≠ q3Antipode4 j := by decide
  have hd1 : Disjoint ({∅} : Finset (Finset (Fin 8)))
      (Finset.univ.image fun u : Fin 8 => ({u} : Finset (Fin 8))) := by
    refine Finset.disjoint_left.mpr fun S h1 h2 => ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
    exact (Finset.singleton_nonempty u).ne_empty (Finset.mem_singleton.mp h1)
  have hd2 : Disjoint ({∅} ∪ Finset.univ.image (fun u : Fin 8 => ({u} : Finset (Fin 8))))
      (Finset.univ.image q3Edge12) := by
    refine Finset.disjoint_left.mpr fun S h1 h2 => ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
    have hc := hcard_e k
    rcases Finset.mem_union.mp h1 with h0 | h1'
    · rw [Finset.mem_singleton.mp h0] at hc; simp at hc
    · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h1'
      rw [← hu, Finset.card_singleton] at hc; omega
  have hd3 : Disjoint ({∅} ∪ Finset.univ.image (fun u : Fin 8 => ({u} : Finset (Fin 8))) ∪
      Finset.univ.image q3Edge12) (Finset.univ.image q3Antipode4) := by
    refine Finset.disjoint_left.mpr fun S h1 h2 => ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
    have hc := hcard_a k
    rcases Finset.mem_union.mp h1 with h01 | he
    · rcases Finset.mem_union.mp h01 with h0 | h1'
      · rw [Finset.mem_singleton.mp h0] at hc; simp at hc
      · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h1'
        rw [← hu, Finset.card_singleton] at hc; omega
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      exact hdisj_ea i k hi
  refine ⟨?_, ?_⟩
  · rw [heq, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, Finset.card_singleton,
      Finset.card_image_of_injective _ Finset.singleton_injective,
      Finset.card_image_of_injective _ hinj_e, Finset.card_image_of_injective _ hinj_a,
      Finset.card_univ, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  · intro S hS
    rcases (q3_isValid_iff S).mp (Finset.mem_filter.mp hS).2 with
      rfl | ⟨u, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp
    · simp
    · rw [hcard_e k]
    · rw [hcard_a k]

private lemma q3_edge12_inj : Function.Injective q3Edge12 := by
  intro a b h; revert a b h; decide

private lemma q3_antipode4_inj : Function.Injective q3Antipode4 := by
  intro a b h; revert a b h; decide

private lemma q3_edge12_ne_antipode4 (i : Fin 12) (j : Fin 4) : q3Edge12 i ≠ q3Antipode4 j := by
  revert i j; decide

private lemma q3_edge12_card2 (k : Fin 12) : (q3Edge12 k).card = 2 := by
  revert k; decide

private lemma q3_antipode4_card2 (k : Fin 4) : (q3Antipode4 k).card = 2 := by
  revert k; decide

end Q3Defs

/-! ### Section 2: Universal Pure-`ℤ` Conway-99 Subset Rayleigh Bound -/

section SubsetRayleigh

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Undirected edge count `e(A, A)` of the induced subgraph `G[A]` (`|(G.induce A).edgeFinset|`). -/
def inducedEdgeCard (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℕ :=
  (G.induce (A : Set V)).edgeFinset.card

/-- **Universal Pure-`ℤ` Conway-99 Subset Rayleigh Bound (`conway99_subset_rayleigh_bound`):**
In ANY Conway-99 graph `G = srg(99, 14, 1, 2)`, every vertex subset `S : Finset V` satisfies:
1. `dirEdgeCount G S S = 2 * inducedEdgeCard G S` (handshaking on `G[S]`), and
2. `99 * dirEdgeCount G S S ≤ 297 * |S| + 11 * |S|²` (pure-`ℤ` `λ_max(A | 1⊥) ≤ 3` on
   `f v = (if v ∈ S then 99 else 0) - |S|`). -/
theorem conway99_subset_rayleigh_bound (hG : IsConway99 G) (S : Finset V) :
    dirEdgeCount G S S = 2 * inducedEdgeCard G S ∧
    99 * dirEdgeCount G S S ≤ 297 * S.card + 11 * S.card * S.card := by
  -- 1. Handshaking on `G.induce (S : Set V)`
  have hshake : dirEdgeCount G S S = 2 * inducedEdgeCard G S := by
    unfold dirEdgeCount inducedEdgeCard
    rw [← (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges]
    symm
    refine Finset.sum_bij (fun (v : ↥(S : Set V)) _ => v.1) (fun v _ => v.2)
      (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩) ?_
    intro v _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro u hu
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
          ((SimpleGraph.mem_neighborFinset (G.induce (S : Set V)) _ _).mp hu), u.2⟩
    · intro y hy
      obtain ⟨hadj, hyS⟩ := Finset.mem_inter.mp hy
      exact ⟨⟨y, hyS⟩, (SimpleGraph.mem_neighborFinset (G.induce (S : Set V)) _ _).mpr
        ((SimpleGraph.mem_neighborFinset G _ _).mp hadj), rfl⟩
  -- 2. Pure-`ℤ` Rayleigh inequality on `f v = g v - s` where `g v = if v ∈ S then 99 else 0`
  let s : ℤ := (S.card : ℤ)
  let g : V → ℤ := fun v => if v ∈ S then 99 else 0
  let f : V → ℤ := fun v => g v - s
  have hg_sum : ∑ v : V, g v = 99 * s := by
    dsimp only [g, s]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hflt : Finset.univ.filter (fun v : V => v ∈ S) = S := by ext v; simp
    rw [hflt]; ring
  have hg_sq : ∑ v : V, g v * g v = 99 * 99 * s := by
    have hpt : ∀ v : V, g v * g v = if v ∈ S then (99 * 99 : ℤ) else 0 := fun v => by
      dsimp only [g]; split_ifs <;> norm_num
    simp_rw [hpt]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hflt : Finset.univ.filter (fun v : V => v ∈ S) = S := by ext v; simp
    rw [hflt]; dsimp only [s]; ring
  have hf_sum : ∑ v : V, f v = 0 := by
    dsimp only [f]
    rw [Finset.sum_sub_distrib, hg_sum, Finset.sum_const, Finset.card_univ, hG.card_eq,
      nsmul_eq_mul]
    norm_num
  have hf_sq : ∑ v : V, f v * f v = 99 * s * (99 - s) := by
    have hpt : ∀ v : V, f v * f v = g v * g v - 2 * s * g v + s * s := fun v => by
      dsimp only [f]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hg_sq, hg_sum, Finset.sum_const, Finset.card_univ, hG.card_eq, nsmul_eq_mul]
    norm_num; ring
  have hg_quad : ∑ v : V, ∑ u ∈ G.neighborFinset v, g v * g u =
      99 * 99 * (dirEdgeCount G S S : ℤ) := by
    have hv : ∀ v : V, ∑ u ∈ G.neighborFinset v, g v * g u =
        if v ∈ S then 99 * 99 * ((G.neighborFinset v ∩ S).card : ℤ) else 0 := fun v => by
      by_cases hvS : v ∈ S
      · simp only [hvS, ↓reduceIte]
        have hu : ∀ u ∈ G.neighborFinset v, g v * g u =
            if u ∈ S then (99 * 99 : ℤ) else 0 := fun u _ => by
          dsimp only [g]; simp only [hvS, ↓reduceIte]; split_ifs <;> norm_num
        rw [Finset.sum_congr rfl hu, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hflt : (G.neighborFinset v).filter (fun u => u ∈ S) = G.neighborFinset v ∩ S := by
          ext u; simp
        rw [hflt]; ring
      · simp only [hvS, ↓reduceIte]
        refine Finset.sum_eq_zero fun u _ => ?_
        dsimp only [g]; simp [hvS]
    simp_rw [hv]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hflt : Finset.univ.filter (fun v : V => v ∈ S) = S := by ext v; simp
    rw [hflt]; unfold dirEdgeCount; push_cast; rfl
  have hg_lin1 : ∑ v : V, ∑ _u ∈ G.neighborFinset v, g v = 14 * 99 * s := by
    have hv : ∀ v : V, ∑ _u ∈ G.neighborFinset v, g v = 14 * g v := fun v => by
      rw [Finset.sum_const, hG.srg.deg v, nsmul_eq_mul]; norm_num
    simp_rw [hv, ← Finset.mul_sum, hg_sum]; ring
  have hg_lin2 : ∑ v : V, ∑ u ∈ G.neighborFinset v, g u = 14 * 99 * s := by
    have h1 : ∀ v : V, ∑ u ∈ G.neighborFinset v, g u =
        ∑ u : V, if G.Adj v u then g u else 0 := fun v => by
      symm; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hu : ∀ u : V, ∑ v : V, (if G.Adj v u then g u else 0) = 14 * g u := fun u => by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hflt : Finset.univ.filter (fun v : V => G.Adj v u) = G.neighborFinset u := by
        ext v; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      rw [hflt, hG.srg.deg u]; norm_num
    simp_rw [hu, ← Finset.mul_sum, hg_sum]; ring
  have hconst : ∑ v : V, ∑ _u ∈ G.neighborFinset v, (s * s : ℤ) = 99 * 14 * (s * s) := by
    have hv : ∀ v : V, ∑ _u ∈ G.neighborFinset v, (s * s : ℤ) = 14 * (s * s) := fun v => by
      rw [Finset.sum_const, hG.srg.deg v, nsmul_eq_mul]; norm_num
    simp_rw [hv, Finset.sum_const, Finset.card_univ, hG.card_eq, nsmul_eq_mul]
    norm_num; ring
  have hf_quad : ∑ v : V, ∑ u ∈ G.neighborFinset v, f v * f u =
      99 * 99 * (dirEdgeCount G S S : ℤ) - 99 * 14 * (s * s) := by
    have hpt : ∀ v u : V, f v * f u = g v * g u - s * g v - s * g u + s * s := fun v u => by
      dsimp only [f]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hl1 : ∑ v : V, ∑ u ∈ G.neighborFinset v, s * g v =
        s * ∑ v : V, ∑ _u ∈ G.neighborFinset v, g v := by simp_rw [← Finset.mul_sum]
    have hl2 : ∑ v : V, ∑ u ∈ G.neighborFinset v, s * g u =
        s * ∑ v : V, ∑ u ∈ G.neighborFinset v, g u := by simp_rw [← Finset.mul_sum]
    rw [hl1, hl2, hg_quad, hg_lin1, hg_lin2, hconst]
    ring
  have hray := conway99_rayleigh_le_three_int hG f hf_sum
  rw [hf_sq, hf_quad] at hray
  have hZ : (99 : ℤ) * (dirEdgeCount G S S : ℤ) ≤ 297 * s + 11 * s * s := by nlinarith
  have hN : 99 * dirEdgeCount G S S ≤ 297 * S.card + 11 * S.card * S.card := by
    zify; exact hZ
  exact ⟨hshake, hN⟩

end SubsetRayleigh

/-! ### Section 3: Unconditional `Q₃ = g8[859]` Outer Profile `[23, 48, 12, 8]` & Identities -/

section Q3Theory

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An `8`-vertex subset `H` of `V` induces `Q₃ = g8[859]` in `G`. -/
def IsInducedQ3 (G : SimpleGraph V) (H : Finset V) : Prop :=
  Nonempty (q3 ≃g G.induce (H : Set V))

/-- Pullback attachment subset `S(w) ⊆ Fin 8` of an outer vertex `w` onto `H ≅ Q₃`. -/
def attachSetQ3 {H : Finset V} (e : q3 ≃g G.induce (H : Set V)) (w : V) : Finset (Fin 8) :=
  Finset.univ.filter fun i : Fin 8 => G.Adj w (e i).1

/-- Outer vertices `w ∈ V \ H` with exact attachment subset `S ⊆ Fin 8` onto `H ≅ Q₃`. -/
def attachClassQ3 (H : Finset V) (e : q3 ≃g G.induce (H : Set V))
    (S : Finset (Fin 8)) : Finset V :=
  (Finset.univ \ H).filter fun w => attachSetQ3 e w = S

/-- The `12`-vertex edge-attachment set `E₁₂ = ⋃_{k : Fin 12} attachClassQ3 H e (q3Edge12 k)`. -/
def q3E12Set (H : Finset V) (e : q3 ≃g G.induce (H : Set V)) : Finset V :=
  Finset.univ.biUnion fun k : Fin 12 => attachClassQ3 H e (q3Edge12 k)

/-- The `8`-vertex antipodal-attachment set `A₈ = ⋃_{k : Fin 4} attachClassQ3 H e (q3Antipode4 k)`. -/
def q3A8Set (H : Finset V) (e : q3 ≃g G.induce (H : Set V)) : Finset V :=
  Finset.univ.biUnion fun k : Fin 4 => attachClassQ3 H e (q3Antipode4 k)

/-- The `20`-vertex pair-attachment set `P₂₀ = {w ∈ V \ H : |attachSetQ3 e w| = 2}`. -/
def q3P20Set (H : Finset V) (e : q3 ≃g G.induce (H : Set V)) : Finset V :=
  (Finset.univ \ H).filter fun w => (attachSetQ3 e w).card = 2

/-- The `48`-vertex singleton-attachment set `S₄₈ = {w ∈ V \ H : |attachSetQ3 e w| = 1}`. -/
def q3S48Set (H : Finset V) (e : q3 ≃g G.induce (H : Set V)) : Finset V :=
  (Finset.univ \ H).filter fun w => (attachSetQ3 e w).card = 1

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma q3_card_H {H : Finset V} (e : q3 ≃g G.induce (H : Set V)) :
    H.card = 8 := by
  have h := Fintype.card_congr e.toEquiv
  rw [Fintype.card_fin] at h
  change 8 = Fintype.card H at h
  rw [Fintype.card_coe] at h
  exact h.symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma q3_val_inj {H : Finset V} (e : q3 ≃g G.induce (H : Set V)) :
    Function.Injective (fun i : Fin 8 => (e i).1) := fun _ _ h =>
  e.injective (Subtype.ext h)

private lemma q3_card_attachSet {H : Finset V} (e : q3 ≃g G.induce (H : Set V)) (w : V) :
    (attachSetQ3 e w).card = (G.neighborFinset w ∩ H).card := by
  refine Finset.card_bij (fun i _ => (e i).1) ?_ (fun _ _ _ _ h => q3_val_inj e h) ?_
  · intro i hi
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hi).2, (e i).2⟩
  · intro x hx
    obtain ⟨hadj, hxH⟩ := Finset.mem_inter.mp hx
    exact ⟨e.symm ⟨x, hxH⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hadj⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨x, hxH⟩)⟩

private lemma q3_card_H_nbhd {H : Finset V} (e : q3 ≃g G.induce (H : Set V)) (i : Fin 8) :
    (G.neighborFinset (e i).1 ∩ H).card = 3 := by
  have hbij : (G.neighborFinset (e i).1 ∩ H).card = (q3.neighborFinset i).card := by
    refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_
      (fun _ _ _ _ h => congrArg Subtype.val (e.symm.injective h)) ?_
    · intro x hx
      obtain ⟨hadj, hxH⟩ := Finset.mem_inter.mp hx
      have h' : G.Adj (e i).1 (e (e.symm ⟨x, hxH⟩)).1 := by
        simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hadj
      exact (SimpleGraph.mem_neighborFinset q3 _ _).mpr (e.map_rel_iff.mp h')
    · intro j hj
      have hadj : G.Adj (e i).1 (e j).1 :=
        e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset q3 _ _).mp hj)
      exact ⟨(e j).1, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, (e j).2⟩, e.symm_apply_apply j⟩
  rw [hbij]
  exact (by decide : ∀ u : Fin 8, (q3.neighborFinset u).card = 3) i

private lemma q3_card_H_cn {H : Finset V} (e : q3 ≃g G.induce (H : Set V)) (i j : Fin 8) :
    (G.neighborFinset (e i).1 ∩ G.neighborFinset (e j).1 ∩ H).card =
      (q3.neighborFinset i ∩ q3.neighborFinset j).card := by
  refine Finset.card_bij (fun x hx => e.symm ⟨x, (Finset.mem_inter.mp hx).2⟩) ?_
    (fun _ _ _ _ h => congrArg Subtype.val (e.symm.injective h)) ?_
  · intro x hx
    obtain ⟨h12, hxH⟩ := Finset.mem_inter.mp hx
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h12
    have h1' : G.Adj (e i).1 (e (e.symm ⟨x, hxH⟩)).1 := by
      simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h1
    have h2' : G.Adj (e j).1 (e (e.symm ⟨x, hxH⟩)).1 := by
      simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h2
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset q3 _ _).mpr (e.map_rel_iff.mp h1'),
       (SimpleGraph.mem_neighborFinset q3 _ _).mpr (e.map_rel_iff.mp h2')⟩
  · intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hk
    have h1' : G.Adj (e i).1 (e k).1 :=
      e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset q3 _ _).mp h1)
    have h2' : G.Adj (e j).1 (e k).1 :=
      e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset q3 _ _).mp h2)
    exact ⟨(e k).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h1',
       (SimpleGraph.mem_neighborFinset G _ _).mpr h2'⟩, (e k).2⟩, e.symm_apply_apply k⟩

/-- **Unconditional Outer Degree Bound on `Q₃` (`conway99_q3_outer_deg_le_two`):**
In ANY Conway-99 graph (NO `#L₂(3) = 0`, NO symmetry assumption), every outer vertex `w ∉ H` of
an induced `H ≅ Q₃` has `attachSetQ3 e w ∈ validQ3Ext25` and `|N(w) ∩ H| ≤ 2`. -/
theorem conway99_q3_outer_deg_le_two (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) {w : V} (hw : w ∉ H) :
    attachSetQ3 e w ∈ validQ3Ext25 ∧ (G.neighborFinset w ∩ H).card ≤ 2 := by
  have hmem : attachSetQ3 e w ∈ validQ3Ext25 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu v hv huv => ?_⟩
    have hwu : G.Adj w (e u).1 := (Finset.mem_filter.mp hu).2
    have hwv : G.Adj w (e v).1 := (Finset.mem_filter.mp hv).2
    have hne : (e u).1 ≠ (e v).1 := (q3_val_inj e).ne huv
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
    rw [Finset.card_insert_of_notMem hw_not, q3_card_H_cn e u v] at hle
    by_cases hadj : q3.Adj u v
    · simp only [hadj, ↓reduceIte]
      have hadjG : G.Adj (e u).1 (e v).1 := e.map_rel_iff.mpr hadj
      have h1 := hG.srg.adj_common hadjG
      omega
    · simp only [hadj, ↓reduceIte]
      have h2 := hG.srg.nonadj_common hne (mt e.map_rel_iff.mp hadj)
      omega
  refine ⟨hmem, ?_⟩
  rw [← q3_card_attachSet e w]
  exact q3_valid_ext_cards.2 _ hmem

private lemma q3_p20_eq_e12_union_a8 (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) :
    q3P20Set H e = q3E12Set H e ∪ q3A8Set H e := by
  ext w
  simp only [q3P20Set, q3E12Set, q3A8Set, attachClassQ3, Finset.mem_filter, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hwOut, hc2⟩
    have h25 := (conway99_q3_outer_deg_le_two hG e (Finset.mem_sdiff.mp hwOut).2).1
    rcases (q3_isValid_iff _).mp (Finset.mem_filter.mp h25).2 with
      h0 | ⟨u, hu⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [h0] at hc2; simp at hc2
    · rw [hu] at hc2; simp at hc2
    · exact Or.inl ⟨k, hwOut, hk⟩
    · exact Or.inr ⟨k, hwOut, hk⟩
  · rintro (⟨k, hwOut, hk⟩ | ⟨k, hwOut, hk⟩)
    · exact ⟨hwOut, hk ▸ q3_edge12_card2 k⟩
    · exact ⟨hwOut, hk ▸ q3_antipode4_card2 k⟩

private lemma q3_e12_disjoint_a8 {H : Finset V} (e : q3 ≃g G.induce (H : Set V)) :
    Disjoint (q3E12Set H e) (q3A8Set H e) := by
  refine Finset.disjoint_left.mpr fun w h1 h2 => ?_
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
  exact q3_edge12_ne_antipode4 i j ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

/-- **Unconditional Unique Outer-Vertex Profile `[23 W₀, 48 S₄₈, 12 E₁₂, 8 A₈]` of `Q₃ = g8[859]`:**
In ANY Conway-99 graph (NO `#L₂(3) = 0`, NO symmetry assumption), every induced `H ≅ Q₃` has:
- `|W₀| = 23`,
- `|S_u| = 6` for every `u ∈ Q₃` (`|S₄₈| = 48`),
- `|attachClass H e {u, v}| = 1` for every edge `{u, v}` of `Q₃` (`|E₁₂| = 12`),
- `|attachClass H e {u, 7-u}| = 2` for every antipodal pair (`|A₈| = 8`), and `|P₂₀| = 20`. -/
theorem conway99_q3_unique_outer_profile (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) :
    (attachClassQ3 H e ∅).card = 23 ∧
    (∀ u : Fin 8, (attachClassQ3 H e {u}).card = 6) ∧
    (q3S48Set H e).card = 48 ∧
    (∀ k : Fin 12, (attachClassQ3 H e (q3Edge12 k)).card = 1) ∧
    (q3E12Set H e).card = 12 ∧
    (∀ k : Fin 4, (attachClassQ3 H e (q3Antipode4 k)).card = 2) ∧
    (q3A8Set H e).card = 8 ∧
    (q3P20Set H e).card = 20 := by
  -- 1. Every cube edge `{u, v}` has exact `1` outer common neighbor (`|E₁₂| = 12`)
  have he_card1 : ∀ k : Fin 12, (attachClassQ3 H e (q3Edge12 k)).card = 1 := by
    intro k
    let u := (q3Edge12Pair k).1
    let v := (q3Edge12Pair k).2
    have hpair_eq : ({u, v} : Finset (Fin 8)) = q3Edge12 k :=
      (by decide : ∀ j : Fin 12, ({(q3Edge12Pair j).1, (q3Edge12Pair j).2} : Finset (Fin 8)) = q3Edge12 j) k
    have hadj : q3.Adj u v :=
      (by decide : ∀ j : Fin 12, q3.Adj (q3Edge12Pair j).1 (q3Edge12Pair j).2) k
    have hcn0 : (q3.neighborFinset u ∩ q3.neighborFinset v).card = 0 :=
      (by decide : ∀ j : Fin 12,
        (q3.neighborFinset (q3Edge12Pair j).1 ∩ q3.neighborFinset (q3Edge12Pair j).2).card = 0) k
    have hset_eq : attachClassQ3 H e (q3Edge12 k) =
        (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) \ H := by
      ext w
      simp only [attachClassQ3, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm]
      constructor
      · rintro ⟨hwH, hS⟩
        have hu : u ∈ attachSetQ3 e w := by rw [hS, ← hpair_eq]; simp
        have hv : v ∈ attachSetQ3 e w := by rw [hS, ← hpair_eq]; simp
        exact ⟨⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩, hwH⟩
      · rintro ⟨⟨hwu, hwv⟩, hwH⟩
        refine ⟨hwH, ?_⟩
        have hle2 : (attachSetQ3 e w).card ≤ 2 := by
          rw [q3_card_attachSet e w]; exact (conway99_q3_outer_deg_le_two hG e hwH).2
        have hsub : q3Edge12 k ⊆ attachSetQ3 e w := by
          rw [← hpair_eq]; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩
        have hc2 := q3_edge12_card2 k
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    rw [hset_eq]
    have hsplit := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left : G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1 ∩ H ⊆
        G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1)
    have hsdiff : (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) \
        (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1 ∩ H) =
        (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) \ H := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hadjG : G.Adj (e u).1 (e v).1 := e.map_rel_iff.mpr hadj
    rw [hsdiff, q3_card_H_cn e u v, hcn0, hG.srg.adj_common hadjG] at hsplit
    omega
  have hE12_card : (q3E12Set H e).card = 12 := by
    unfold q3E12Set
    rw [Finset.card_biUnion]
    · simp [he_card1]
    · intro i _ j _ hne
      refine Finset.disjoint_left.mpr fun w h1 h2 => hne ?_
      exact q3_edge12_inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- 2. Every antipodal pair `{u, 7-u}` has exact `2` outer common neighbors (`|A₈| = 8`)
  have ha_card2 : ∀ k : Fin 4, (attachClassQ3 H e (q3Antipode4 k)).card = 2 := by
    intro k
    let u := (q3Antipode4Pair k).1
    let v := (q3Antipode4Pair k).2
    have hpair_eq : ({u, v} : Finset (Fin 8)) = q3Antipode4 k :=
      (by decide : ∀ j : Fin 4, ({(q3Antipode4Pair j).1, (q3Antipode4Pair j).2} : Finset (Fin 8)) = q3Antipode4 j) k
    have huv : u ≠ v :=
      (by decide : ∀ j : Fin 4, (q3Antipode4Pair j).1 ≠ (q3Antipode4Pair j).2) k
    have hnadj : ¬ q3.Adj u v :=
      (by decide : ∀ j : Fin 4, ¬ q3.Adj (q3Antipode4Pair j).1 (q3Antipode4Pair j).2) k
    have hcn0 : (q3.neighborFinset u ∩ q3.neighborFinset v).card = 0 :=
      (by decide : ∀ j : Fin 4,
        (q3.neighborFinset (q3Antipode4Pair j).1 ∩ q3.neighborFinset (q3Antipode4Pair j).2).card = 0) k
    have hset_eq : attachClassQ3 H e (q3Antipode4 k) =
        (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) \ H := by
      ext w
      simp only [attachClassQ3, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm]
      constructor
      · rintro ⟨hwH, hS⟩
        have hu : u ∈ attachSetQ3 e w := by rw [hS, ← hpair_eq]; simp
        have hv : v ∈ attachSetQ3 e w := by rw [hS, ← hpair_eq]; simp
        exact ⟨⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩, hwH⟩
      · rintro ⟨⟨hwu, hwv⟩, hwH⟩
        refine ⟨hwH, ?_⟩
        have hle2 : (attachSetQ3 e w).card ≤ 2 := by
          rw [q3_card_attachSet e w]; exact (conway99_q3_outer_deg_le_two hG e hwH).2
        have hsub : q3Antipode4 k ⊆ attachSetQ3 e w := by
          rw [← hpair_eq]; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩
        have hc2 := q3_antipode4_card2 k
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    rw [hset_eq]
    have hsplit := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_left : G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1 ∩ H ⊆
        G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1)
    have hsdiff : (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) \
        (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1 ∩ H) =
        (G.neighborFinset (e u).1 ∩ G.neighborFinset (e v).1) \ H := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hsdiff, q3_card_H_cn e u v, hcn0,
      hG.srg.nonadj_common ((q3_val_inj e).ne huv) (mt e.map_rel_iff.mp hnadj)] at hsplit
    omega
  have hA8_card : (q3A8Set H e).card = 8 := by
    unfold q3A8Set
    rw [Finset.card_biUnion]
    · simp [ha_card2]
    · intro i _ j _ hne
      refine Finset.disjoint_left.mpr fun w h1 h2 => hne ?_
      exact q3_antipode4_inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hP20_card : (q3P20Set H e).card = 20 := by
    rw [q3_p20_eq_e12_union_a8 hG e, Finset.card_union_of_disjoint (q3_e12_disjoint_a8 e),
      hE12_card, hA8_card]
  -- 3. Every `u ∈ Q₃` has exact `6` singletons (`|S_u| = 6`, `|S₄₈| = 48`)
  have hSu_card6 : ∀ u : Fin 8, (attachClassQ3 H e {u}).card = 6 := by
    intro u
    have hnbhd11 : (G.neighborFinset (e u).1 \ H).card = 11 := by
      have h := Finset.card_sdiff_add_card_eq_card
        (Finset.inter_subset_left : G.neighborFinset (e u).1 ∩ H ⊆ G.neighborFinset (e u).1)
      have hs : G.neighborFinset (e u).1 \ (G.neighborFinset (e u).1 ∩ H) =
          G.neighborFinset (e u).1 \ H := by ext x; simp
      rw [hs, q3_card_H_nbhd e u, hG.srg.deg (e u).1] at h; omega
    let E_u := (Finset.univ.filter fun k : Fin 12 => u ∈ q3Edge12 k).biUnion
      fun k => attachClassQ3 H e (q3Edge12 k)
    let A_u := (Finset.univ.filter fun k : Fin 4 => u ∈ q3Antipode4 k).biUnion
      fun k => attachClassQ3 H e (q3Antipode4 k)
    have hpart : G.neighborFinset (e u).1 \ H = attachClassQ3 H e {u} ∪ E_u ∪ A_u := by
      ext w
      simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_union,
        attachClassQ3, E_u, A_u, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, G.adj_comm]
      constructor
      · rintro ⟨hwu, hwH⟩
        have hu_mem : u ∈ attachSetQ3 e w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩
        have h25 := (conway99_q3_outer_deg_le_two hG e hwH).1
        rcases (q3_isValid_iff _).mp (Finset.mem_filter.mp h25).2 with
          h0 | ⟨x, hx⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [h0] at hu_mem; exact (Finset.notMem_empty _ hu_mem).elim
        · rw [hx, Finset.mem_singleton] at hu_mem; subst hu_mem
          exact Or.inl (Or.inl ⟨hwH, hx⟩)
        · rw [hk] at hu_mem; exact Or.inl (Or.inr ⟨k, hu_mem, hwH, hk⟩)
        · rw [hk] at hu_mem; exact Or.inr ⟨k, hu_mem, hwH, hk⟩
      · rintro ((⟨hwH, hS⟩ | ⟨k, hu_k, hwH, hS⟩) | ⟨k, hu_k, hwH, hS⟩)
        · exact ⟨(Finset.mem_filter.mp (by rw [hS]; simp : u ∈ attachSetQ3 e w)).2, hwH⟩
        · exact ⟨(Finset.mem_filter.mp (by rw [hS]; exact hu_k : u ∈ attachSetQ3 e w)).2, hwH⟩
        · exact ⟨(Finset.mem_filter.mp (by rw [hS]; exact hu_k : u ∈ attachSetQ3 e w)).2, hwH⟩
    have hd_SE : Disjoint (attachClassQ3 H e {u}) E_u := by
      refine Finset.disjoint_left.mpr fun w h1 h2 => ?_
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h2
      have h12 : ({u} : Finset (Fin 8)) = q3Edge12 k :=
        (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp hk).2
      have hc := congrArg Finset.card h12
      rw [Finset.card_singleton, q3_edge12_card2 k] at hc; omega
    have hd_SA : Disjoint (attachClassQ3 H e {u}) A_u := by
      refine Finset.disjoint_left.mpr fun w h1 h2 => ?_
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h2
      have h12 : ({u} : Finset (Fin 8)) = q3Antipode4 k :=
        (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp hk).2
      have hc := congrArg Finset.card h12
      rw [Finset.card_singleton, q3_antipode4_card2 k] at hc; omega
    have hd_EA : Disjoint E_u A_u := by
      refine Finset.disjoint_left.mpr fun w h1 h2 => ?_
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
      exact q3_edge12_ne_antipode4 i j ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
    have hEu_card : E_u.card = 3 := by
      rw [Finset.card_biUnion]
      · simp only [he_card1, Finset.sum_const, smul_eq_mul, mul_one]
        exact (by decide : ∀ x : Fin 8, (Finset.univ.filter fun k : Fin 12 => x ∈ q3Edge12 k).card = 3) u
      · intro i _ j _ hne
        refine Finset.disjoint_left.mpr fun w h1 h2 => hne ?_
        exact q3_edge12_inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hAu_card : A_u.card = 2 := by
      rw [Finset.card_biUnion]
      · simp only [ha_card2, Finset.sum_const, smul_eq_mul]
        have h1 : (Finset.univ.filter fun k : Fin 4 => u ∈ q3Antipode4 k).card = 1 :=
          (by decide : ∀ x : Fin 8, (Finset.univ.filter fun k : Fin 4 => x ∈ q3Antipode4 k).card = 1) u
        rw [h1]
      · intro i _ j _ hne
        refine Finset.disjoint_left.mpr fun w h1 h2 => hne ?_
        exact q3_antipode4_inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcard := congrArg Finset.card hpart
    rw [hnbhd11, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_SA, hd_EA⟩),
      Finset.card_union_of_disjoint hd_SE, hEu_card, hAu_card] at hcard
    omega
  have hS48_card : (q3S48Set H e).card = 48 := by
    have hunion : q3S48Set H e = Finset.univ.biUnion fun u : Fin 8 => attachClassQ3 H e {u} := by
      ext w
      simp only [q3S48Set, attachClassQ3, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hwOut, hc1⟩
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
        exact ⟨u, hwOut, hu⟩
      · rintro ⟨u, hwOut, hu⟩
        exact ⟨hwOut, by rw [hu, Finset.card_singleton]⟩
    rw [hunion, Finset.card_biUnion]
    · simp [hSu_card6]
    · intro u _ v _ hne
      refine Finset.disjoint_left.mpr fun w h1 h2 => hne ?_
      exact Finset.singleton_injective
        ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- 4. Outer partition `91 = |W₀| + 48 + 20 ⇒ |W₀| = 23`
  have hW0_card : (attachClassQ3 H e ∅).card = 23 := by
    have hout91 : (Finset.univ \ H).card = 91 := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
      rw [Finset.card_univ, hG.card_eq, q3_card_H e] at h; omega
    have hcov : Finset.univ \ H = attachClassQ3 H e ∅ ∪ q3S48Set H e ∪ q3P20Set H e := by
      ext w
      simp only [Finset.mem_union, attachClassQ3, q3S48Set, q3P20Set, Finset.mem_filter,
        Finset.mem_sdiff, Finset.mem_univ, true_and, ← Finset.card_eq_zero]
      constructor
      · intro hwH
        have hle2 : (attachSetQ3 e w).card ≤ 2 := by
          rw [q3_card_attachSet e w]; exact (conway99_q3_outer_deg_le_two hG e hwH).2
        interval_cases (attachSetQ3 e w).card
        · exact Or.inl (Or.inl ⟨hwH, rfl⟩)
        · exact Or.inl (Or.inr ⟨hwH, rfl⟩)
        · exact Or.inr ⟨hwH, rfl⟩
      · rintro ((⟨hwH, _⟩ | ⟨hwH, _⟩) | ⟨hwH, _⟩) <;> exact hwH
    have hd_WS : Disjoint (attachClassQ3 H e ∅) (q3S48Set H e) :=
      Finset.disjoint_left.mpr fun w h1 h2 => by
        have h0 := (Finset.mem_filter.mp h1).2
        have h1' := (Finset.mem_filter.mp h2).2
        rw [h0] at h1'; simp at h1'
    have hd_WP : Disjoint (attachClassQ3 H e ∅) (q3P20Set H e) :=
      Finset.disjoint_left.mpr fun w h1 h2 => by
        have h0 := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        rw [h0] at h2'; simp at h2'
    have hd_SP : Disjoint (q3S48Set H e) (q3P20Set H e) :=
      Finset.disjoint_left.mpr fun w h1 h2 => by
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        omega
    have hc := congrArg Finset.card hcov
    rw [hout91, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_WP, hd_SP⟩),
      Finset.card_union_of_disjoint hd_WS, hS48_card, hP20_card] at hc
    omega
  exact ⟨hW0_card, hSu_card6, hS48_card, he_card1, hE12_card, ha_card2, hA8_card, hP20_card⟩

/-- Symmetry helper `dirEdgeCount G A B = dirEdgeCount G B A`. -/
private lemma dirEdgeCount_comm (A B : Finset V) :
    dirEdgeCount G A B = dirEdgeCount G B A := by
  have hr : ∀ X Y : Finset V,
      dirEdgeCount G X Y = ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then 1 else 0 := fun X Y => by
    unfold dirEdgeCount
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter]; congr 1; ext y
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]; exact and_comm
  rw [hr A B, hr B A, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by simp only [G.adj_comm x y]

/-- **Exact Singleton Inner-Edge Theorem (`conway99_q3_singleton_inner_edges`, `e(S_u, S_u) = 2`):**
In ANY Conway-99 graph, for EVERY induced `H ≅ Q₃` and EVERY `u ∈ Q₃`, the `6`-vertex singleton
class `S_u = attachClassQ3 H e {u}` has exact **`dirEdgeCount G S_u S_u = 4`** and
**`inducedEdgeCard G S_u = 2`** (`e(S_u, S_u) = 2`). -/
theorem conway99_q3_singleton_inner_edges (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) (u : Fin 8) :
    dirEdgeCount G (attachClassQ3 H e {u}) (attachClassQ3 H e {u}) = 4 ∧
    inducedEdgeCard G (attachClassQ3 H e {u}) = 2 := by
  obtain ⟨_, hSu6, _, _, _, ha_card2, _, _⟩ := conway99_q3_unique_outer_profile hG e
  let x := (e u).1
  let N := G.neighborFinset x
  let NH := N ∩ H
  let NE := N ∩ q3E12Set H e
  let NA := N ∩ q3A8Set H e
  let Su := attachClassQ3 H e {u}
  -- 1. Four-way disjoint partition of `N = N(e u)` into `NH, NE, NA, Su`
  have hSu_sub : Su ⊆ N := fun w hw =>
    (SimpleGraph.mem_neighborFinset G _ _).mpr
      ((Finset.mem_filter.mp (by rw [(Finset.mem_filter.mp hw).2]; simp : u ∈ attachSetQ3 e w)).2).symm
  have hNA_eq : NA = attachClassQ3 H e {u, q3Antipode u} := by
    have hk_ex : ∃ k : Fin 4, ({u, q3Antipode u} : Finset (Fin 8)) = q3Antipode4 k :=
      (by decide : ∀ a : Fin 8, ∃ k : Fin 4, ({a, q3Antipode a} : Finset (Fin 8)) = q3Antipode4 k) u
    obtain ⟨ku, hku⟩ := hk_ex
    ext w
    simp only [NA, N, x, q3A8Set, attachClassQ3, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, G.adj_comm]
    constructor
    · rintro ⟨hwu, k, hwOut, hk⟩
      have hu_in : u ∈ q3Antipode4 k := hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩
      have hkeq : k = ku := by
        have huniq : ∀ (a : Fin 8) (k₁ k₂ : Fin 4),
            a ∈ q3Antipode4 k₁ → a ∈ q3Antipode4 k₂ → k₁ = k₂ := by decide
        exact huniq u k ku hu_in (hku ▸ by simp)
      exact ⟨hwOut, hk.trans (hkeq ▸ hku.symm)⟩
    · rintro ⟨hwOut, hS⟩
      have hwu : G.Adj w (e u).1 :=
        (Finset.mem_filter.mp (by rw [hS]; simp : u ∈ attachSetQ3 e w)).2
      exact ⟨hwu, ku, hwOut, hS.trans hku⟩
  have hNA_card : NA.card = 2 := by
    have hk_ex : ∃ k : Fin 4, ({u, q3Antipode u} : Finset (Fin 8)) = q3Antipode4 k :=
      (by decide : ∀ a : Fin 8, ∃ k : Fin 4, ({a, q3Antipode a} : Finset (Fin 8)) = q3Antipode4 k) u
    obtain ⟨ku, hku⟩ := hk_ex
    rw [hNA_eq, hku]; exact ha_card2 ku
  have hcov : N = NH ∪ NE ∪ NA ∪ Su := by
    ext w
    simp only [Finset.mem_union, NH, NE, NA, Su, N, x, q3E12Set, q3A8Set, attachClassQ3,
      Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    constructor
    · intro hwN
      by_cases hwH : w ∈ H
      · exact Or.inl (Or.inl (Or.inl ⟨hwN, hwH⟩))
      · have hwu : G.Adj w (e u).1 := ((SimpleGraph.mem_neighborFinset G _ _).mp hwN).symm
        have hu_mem : u ∈ attachSetQ3 e w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩
        have h25 := (conway99_q3_outer_deg_le_two hG e hwH).1
        rcases (q3_isValid_iff _).mp (Finset.mem_filter.mp h25).2 with
          h0 | ⟨y, hy⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [h0] at hu_mem; exact (Finset.notMem_empty _ hu_mem).elim
        · rw [hy, Finset.mem_singleton] at hu_mem; subst hu_mem
          exact Or.inr ⟨hwH, hy⟩
        · exact Or.inl (Or.inl (Or.inr ⟨hwN, k, hwH, hk⟩))
        · exact Or.inl (Or.inr ⟨hwN, k, hwH, hk⟩)
    · rintro (((⟨hwN, _⟩ | ⟨hwN, _⟩) | ⟨hwN, _⟩) | ⟨hwH, hS⟩)
      · exact hwN
      · exact hwN
      · exact hwN
      · exact hSu_sub (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwH⟩, hS⟩)
  have hd_HE : Disjoint NH NE := Finset.disjoint_left.mpr fun w h1 h2 => by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h2).2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hk).1).2 (Finset.mem_inter.mp h1).2
  have hd_HA : Disjoint NH NA := Finset.disjoint_left.mpr fun w h1 h2 => by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h2).2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hk).1).2 (Finset.mem_inter.mp h1).2
  have hd_HS : Disjoint NH Su := Finset.disjoint_left.mpr fun w h1 h2 =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_inter.mp h1).2
  have hd_EA : Disjoint NE NA :=
    (q3_e12_disjoint_a8 e).mono Finset.inter_subset_right Finset.inter_subset_right
  have hd_ES : Disjoint NE Su := Finset.disjoint_left.mpr fun w h1 h2 => by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h1).2
    have h12 : ({u} : Finset (Fin 8)) = q3Edge12 k :=
      (Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp hk).2
    have hc := congrArg Finset.card h12
    rw [Finset.card_singleton, q3_edge12_card2 k] at hc; omega
  have hd_AS : Disjoint NA Su := Finset.disjoint_left.mpr fun w h1 h2 => by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h1).2
    have h12 : ({u} : Finset (Fin 8)) = q3Antipode4 k :=
      (Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp hk).2
    have hc := congrArg Finset.card h12
    rw [Finset.card_singleton, q3_antipode4_card2 k] at hc; omega
  -- Helper: split `dirEdgeCount G A N = dirEdgeCount G A NH + ... + dirEdgeCount G A Su`
  have hsplit_N : ∀ A : Finset V, A ⊆ N →
      A.card = dirEdgeCount G A NH + dirEdgeCount G A NE +
               dirEdgeCount G A NA + dirEdgeCount G A Su := by
    intro A hA
    have hdeg1 : ∀ w ∈ A, (G.neighborFinset w ∩ N).card = 1 := fun w hw => by
      have hadj : G.Adj w x := ((SimpleGraph.mem_neighborFinset G _ _).mp (hA hw)).symm
      exact hG.srg.adj_common hadj
    have hpt : ∀ w ∈ A, 1 = (G.neighborFinset w ∩ NH).card + (G.neighborFinset w ∩ NE).card +
        (G.neighborFinset w ∩ NA).card + (G.neighborFinset w ∩ Su).card := by
      intro w hw
      rw [← hdeg1 w hw, hcov, Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
        Finset.inter_union_distrib_left]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr
              ⟨hd_HS.mono Finset.inter_subset_right Finset.inter_subset_right,
               hd_ES.mono Finset.inter_subset_right Finset.inter_subset_right⟩,
             hd_AS.mono Finset.inter_subset_right Finset.inter_subset_right⟩),
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨hd_HA.mono Finset.inter_subset_right Finset.inter_subset_right,
             hd_EA.mono Finset.inter_subset_right Finset.inter_subset_right⟩),
          Finset.card_union_of_disjoint
            (hd_HE.mono Finset.inter_subset_right Finset.inter_subset_right)]
    have hsum := Finset.sum_congr rfl hpt
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_add_distrib] at hsum
    exact hsum
  -- 2. Every vertex `w ∈ NE` already has its unique neighbor in `N` inside `NH` (`⇒ NE` has 0 edges to `NA` and `Su`)
  have hNE_only_H : ∀ w ∈ NE, ∀ y ∈ N, G.Adj w y → y ∈ H := by
    intro w hw y hy hadj
    have hwN : w ∈ N := (Finset.mem_inter.mp hw).1
    have hwx : G.Adj w x := ((SimpleGraph.mem_neighborFinset G _ _).mp hwN).symm
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hw).2
    have hS : attachSetQ3 e w = q3Edge12 k := (Finset.mem_filter.mp hk).2
    have hu_in : u ∈ q3Edge12 k := hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩
    have hex_v : ∃ v : Fin 8, q3.Adj u v ∧ v ∈ q3Edge12 k :=
      (by decide : ∀ (a : Fin 8) (j : Fin 12), a ∈ q3Edge12 j → ∃ b : Fin 8, q3.Adj a b ∧ b ∈ q3Edge12 j)
        u k hu_in
    obtain ⟨v, huv, hv_in⟩ := hex_v
    have hxv : G.Adj x (e v).1 := e.map_rel_iff.mpr huv
    have hwv : G.Adj w (e v).1 := (Finset.mem_filter.mp (hS.symm ▸ hv_in : v ∈ attachSetQ3 e w)).2
    have hv_mem : (e v).1 ∈ G.neighborFinset w ∩ N :=
      Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hwv,
         (SimpleGraph.mem_neighborFinset G _ _).mpr hxv⟩
    have hy_mem : y ∈ G.neighborFinset w ∩ N :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hy⟩
    have hcard1 : (G.neighborFinset w ∩ N).card = 1 := hG.srg.adj_common hwx
    have hy_eq : y = (e v).1 := Finset.card_le_one.mp hcard1.le y hy_mem (e v).1 hv_mem
    exact hy_eq ▸ (e v).2
  -- 3. Four zero `dirEdgeCount` terms: `(Su, NH)`, `(Su, NE)`, `(NA, NH)`, `(NA, NE)`, `(NA, NA)`
  have hSu_NH : dirEdgeCount G Su NH = 0 := by
    refine Finset.sum_eq_zero fun w hw => Finset.card_eq_zero.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
    obtain ⟨hwy, hyNH⟩ := Finset.mem_inter.mp hy
    obtain ⟨hyN, hyH⟩ := Finset.mem_inter.mp hyNH
    have hxy : G.Adj x y := (SimpleGraph.mem_neighborFinset G _ _).mp hyN
    have hne : y ≠ x := (G.ne_of_adj hxy).symm
    let j := e.symm ⟨y, hyH⟩
    have hj_in : j ∈ attachSetQ3 e w := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [j] using (SimpleGraph.mem_neighborFinset G _ _).mp hwy⟩
    rw [(Finset.mem_filter.mp hw).2, Finset.mem_singleton] at hj_in
    have hy_eq : y = x := by
      have := congrArg (fun t : Fin 8 => (e t).1) hj_in
      simpa [j, x] using this
    exact hne hy_eq
  have hSu_NE : dirEdgeCount G Su NE = 0 := by
    refine Finset.sum_eq_zero fun w hw => Finset.card_eq_zero.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
    obtain ⟨hwy, hyNE⟩ := Finset.mem_inter.mp hy
    have hwH : w ∈ H := hNE_only_H y hyNE w (hSu_sub hw)
      ((SimpleGraph.mem_neighborFinset G _ _).mp hwy).symm
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2 hwH
  have hNA_NH : dirEdgeCount G NA NH = 0 := by
    refine Finset.sum_eq_zero fun a ha => Finset.card_eq_zero.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
    obtain ⟨hay, hyNH⟩ := Finset.mem_inter.mp hy
    obtain ⟨hyN, hyH⟩ := Finset.mem_inter.mp hyNH
    let j := e.symm ⟨y, hyH⟩
    have huj : q3.Adj u j := e.map_rel_iff.mp (by simpa [j, x] using (SimpleGraph.mem_neighborFinset G _ _).mp hyN)
    have hj_in : j ∈ attachSetQ3 e a := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [j] using (SimpleGraph.mem_neighborFinset G _ _).mp hay⟩
    rw [hNA_eq] at ha
    rw [(Finset.mem_filter.mp ha).2, Finset.mem_insert, Finset.mem_singleton] at hj_in
    rcases hj_in with hj1 | hj2
    · rw [hj1] at huj; exact q3.loopless.irrefl u huj
    · rw [hj2] at huj; exact (by decide : ∀ t : Fin 8, ¬ q3.Adj t (q3Antipode t)) u huj
  have hNA_NE : dirEdgeCount G NA NE = 0 := by
    refine Finset.sum_eq_zero fun a ha => Finset.card_eq_zero.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
    obtain ⟨hay, hyNE⟩ := Finset.mem_inter.mp hy
    have haH : a ∈ H := hNE_only_H y hyNE a (Finset.mem_inter.mp ha).1
      ((SimpleGraph.mem_neighborFinset G _ _).mp hay).symm
    rw [hNA_eq] at ha
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).2 haH
  have hNA_NA : dirEdgeCount G NA NA = 0 := by
    refine Finset.sum_eq_zero fun a ha => Finset.card_eq_zero.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr fun b hb => ?_)
    obtain ⟨hab, hbNA⟩ := Finset.mem_inter.mp hb
    have hab' : G.Adj a b := (SimpleGraph.mem_neighborFinset G _ _).mp hab
    rw [hNA_eq] at ha hbNA
    have hSa := (Finset.mem_filter.mp ha).2
    have hSb := (Finset.mem_filter.mp hbNA).2
    have hau : G.Adj a (e u).1 := (Finset.mem_filter.mp (by rw [hSa]; simp : u ∈ attachSetQ3 e a)).2
    have hbu : G.Adj b (e u).1 := (Finset.mem_filter.mp (by rw [hSb]; simp : u ∈ attachSetQ3 e b)).2
    have haa : G.Adj a (e (q3Antipode u)).1 :=
      (Finset.mem_filter.mp (by rw [hSa]; simp : q3Antipode u ∈ attachSetQ3 e a)).2
    have hba : G.Adj b (e (q3Antipode u)).1 :=
      (Finset.mem_filter.mp (by rw [hSb]; simp : q3Antipode u ∈ attachSetQ3 e b)).2
    have hne : (e u).1 ≠ (e (q3Antipode u)).1 :=
      (q3_val_inj e).ne ((by decide : ∀ t : Fin 8, t ≠ q3Antipode t) u)
    have hsub2 : ({(e u).1, (e (q3Antipode u)).1} : Finset V) ⊆
        G.neighborFinset a ∩ G.neighborFinset b := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hau,
           (SimpleGraph.mem_neighborFinset G _ _).mpr hbu⟩
      · exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr haa,
           (SimpleGraph.mem_neighborFinset G _ _).mpr hba⟩
    have hle := Finset.card_le_card hsub2
    rw [Finset.card_pair hne, hG.srg.adj_common hab'] at hle
    omega
  -- 4. Deduce `dirEdgeCount G NA Su = 2`, hence `dirEdgeCount G Su Su = 4` and `e(S_u, S_u) = 2`!
  have hNA_eq2 := hsplit_N NA Finset.inter_subset_left
  rw [hNA_card, hNA_NH, hNA_NE, hNA_NA] at hNA_eq2
  have hSu_NA : dirEdgeCount G Su NA = 2 := by rw [dirEdgeCount_comm]; omega
  have hSu_eq6 := hsplit_N Su hSu_sub
  rw [hSu6 u, hSu_NH, hSu_NE, hSu_NA] at hSu_eq6
  have hdir4 : dirEdgeCount G Su Su = 4 := by omega
  have hshake := (conway99_subset_rayleigh_bound hG Su).1
  exact ⟨hdir4, by change inducedEdgeCard G Su = 2; omega⟩

/-- **Exact Pointwise `W₀` and `P₂₀` Degree Identities on `Q₃` (`conway99_q3_pointwise_w0_p20_degrees`):**
In ANY Conway-99 graph (NO `#L₂(3) = 0`, NO symmetry assumption), every induced `H ≅ Q₃` satisfies:
1. `|N(w) ∩ P₂₀| = 2 + |N(w) ∩ W₀|` for every `w ∈ W₀`, and
2. `|N(p) ∩ W₀| = 4 + |N(p) ∩ P₂₀|` for every `p ∈ P₂₀`. -/
theorem conway99_q3_pointwise_w0_p20_degrees (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) :
    (∀ w ∈ attachClassQ3 H e ∅,
      (G.neighborFinset w ∩ q3P20Set H e).card =
        2 + (G.neighborFinset w ∩ attachClassQ3 H e ∅).card) ∧
    (∀ p ∈ q3P20Set H e,
      (G.neighborFinset p ∩ attachClassQ3 H e ∅).card =
        4 + (G.neighborFinset p ∩ q3P20Set H e).card) := by
  let W0 := attachClassQ3 H e ∅
  let P20 := q3P20Set H e
  constructor
  · -- Part 1: `w ∈ W₀ ⇒ d_{P₂₀}(w) = 2 + d_{W₀}(w)`
    intro w hw
    have hwH : w ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
    have hwS : attachSetQ3 e w = ∅ := (Finset.mem_filter.mp hw).2
    have hN_disj : ∀ v ∈ G.neighborFinset w, v ∉ H := by
      intro v hv hvH
      have hu : e.symm ⟨v, hvH⟩ ∈ attachSetQ3 e w :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp hv⟩
      rw [hwS] at hu; exact Finset.notMem_empty _ hu
    have hsum16 : ∑ v ∈ G.neighborFinset w, (attachSetQ3 e v).card = 16 := by
      have h1 : ∀ v ∈ G.neighborFinset w,
          (attachSetQ3 e v).card = ∑ u : Fin 8, if G.Adj v (e u).1 then 1 else 0 := fun v _ => by
        rw [← Finset.card_filter]; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have hu2 : ∀ u : Fin 8, (∑ v ∈ G.neighborFinset w, if G.Adj v (e u).1 then 1 else 0) = 2 := by
        intro u
        rw [← Finset.card_filter]
        have hflt : (G.neighborFinset w).filter (fun v => G.Adj v (e u).1) =
            G.neighborFinset w ∩ G.neighborFinset (e u).1 := by
          ext v; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
        rw [hflt]
        have hne : w ≠ (e u).1 := fun h => hwH (h ▸ (e u).2)
        have hnadj : ¬ G.Adj w (e u).1 := fun h => by
          have hm : u ∈ attachSetQ3 e w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [hwS] at hm; exact Finset.notMem_empty _ hm
        exact hG.srg.nonadj_common hne hnadj
      rw [Finset.sum_congr rfl fun u _ => hu2 u]; simp
    have hpt : ∀ v ∈ G.neighborFinset w,
        (attachSetQ3 e v).card + (if (attachSetQ3 e v).card = 0 then 1 else 0) =
          1 + (if (attachSetQ3 e v).card = 2 then 1 else 0) := by
      intro v hv
      have h2 : (attachSetQ3 e v).card ≤ 2 := by
        rw [q3_card_attachSet e v]; exact (conway99_q3_outer_deg_le_two hG e (hN_disj v hv)).2
      interval_cases (attachSetQ3 e v).card <;> simp
    have hsum := Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      ← Finset.card_filter] at hsum
    have hW0_eq : (G.neighborFinset w).filter (fun v => (attachSetQ3 e v).card = 0) =
        G.neighborFinset w ∩ attachClassQ3 H e ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_inter, attachClassQ3, Finset.mem_sdiff,
        Finset.mem_univ, true_and, Finset.card_eq_zero]
      exact ⟨fun ⟨hv, h0⟩ => ⟨hv, hN_disj v hv, h0⟩, fun ⟨hv, _, h0⟩ => ⟨hv, h0⟩⟩
    have hP_eq : (G.neighborFinset w).filter (fun v => (attachSetQ3 e v).card = 2) =
        G.neighborFinset w ∩ q3P20Set H e := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_inter, q3P20Set, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨hv, h2⟩ => ⟨hv, hN_disj v hv, h2⟩, fun ⟨hv, _, h2⟩ => ⟨hv, h2⟩⟩
    rw [hsum16, hW0_eq, hP_eq, hG.srg.deg w] at hsum
    omega
  · -- Part 2: `p ∈ P₂₀ ⇒ d_{W₀}(p) = 4 + d_{P₂₀}(p)`
    intro p hp
    have hpH : p ∉ H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2
    have hp2 : (attachSetQ3 e p).card = 2 := (Finset.mem_filter.mp hp).2
    have hNH12 : (G.neighborFinset p \ H).card = 12 := by
      have h := Finset.card_sdiff_add_card_eq_card
        (Finset.inter_subset_left : G.neighborFinset p ∩ H ⊆ G.neighborFinset p)
      have hs : G.neighborFinset p \ (G.neighborFinset p ∩ H) = G.neighborFinset p \ H := by
        ext x; simp
      rw [hs, ← q3_card_attachSet e p, hp2, hG.srg.deg p] at h; omega
    have hsum8 : ∑ v ∈ G.neighborFinset p \ H, (attachSetQ3 e v).card = 8 := by
      have h1 : ∀ v ∈ G.neighborFinset p \ H,
          (attachSetQ3 e v).card = ∑ u : Fin 8, if G.Adj v (e u).1 then 1 else 0 := fun v _ => by
        rw [← Finset.card_filter]; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have hu : ∀ u : Fin 8, (∑ v ∈ G.neighborFinset p \ H, if G.Adj v (e u).1 then 1 else 0) =
          (if u ∈ attachSetQ3 e p then 1 else 2) - (q3.neighborFinset u ∩ attachSetQ3 e p).card := by
        intro u
        rw [← Finset.card_filter]
        have hflt : (G.neighborFinset p \ H).filter (fun v => G.Adj v (e u).1) =
            (G.neighborFinset p ∩ G.neighborFinset (e u).1) \ H := by
          ext v; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter,
            SimpleGraph.mem_neighborFinset, G.adj_comm]; tauto
        rw [hflt]
        have hsplit := Finset.card_sdiff_add_card_eq_card
          (Finset.inter_subset_left : G.neighborFinset p ∩ G.neighborFinset (e u).1 ∩ H ⊆
            G.neighborFinset p ∩ G.neighborFinset (e u).1)
        have hs : (G.neighborFinset p ∩ G.neighborFinset (e u).1) \
            (G.neighborFinset p ∩ G.neighborFinset (e u).1 ∩ H) =
            (G.neighborFinset p ∩ G.neighborFinset (e u).1) \ H := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hin : (G.neighborFinset p ∩ G.neighborFinset (e u).1 ∩ H).card =
            (q3.neighborFinset u ∩ attachSetQ3 e p).card := by
          refine Finset.card_bij (fun y hy => e.symm ⟨y, (Finset.mem_inter.mp hy).2⟩) ?_
            (fun _ _ _ _ h => congrArg Subtype.val (e.symm.injective h)) ?_
          · intro y hy
            obtain ⟨h12, hyH⟩ := Finset.mem_inter.mp hy
            obtain ⟨h1', h2'⟩ := Finset.mem_inter.mp h12
            exact Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset q3 _ _).mpr
                 (e.map_rel_iff.mp (by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h2')),
               Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                 by simpa using (SimpleGraph.mem_neighborFinset G _ _).mp h1'⟩⟩
          · intro j hj
            obtain ⟨h1', h2'⟩ := Finset.mem_inter.mp hj
            exact ⟨(e j).1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp h2').2,
               (SimpleGraph.mem_neighborFinset G _ _).mpr
                 (e.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset q3 _ _).mp h1'))⟩,
              (e j).2⟩, e.symm_apply_apply j⟩
        rw [hs, hin] at hsplit
        by_cases hu_mem : u ∈ attachSetQ3 e p
        · simp only [hu_mem, ↓reduceIte]
          have hadj : G.Adj p (e u).1 := (Finset.mem_filter.mp hu_mem).2
          rw [hG.srg.adj_common hadj] at hsplit; omega
        · simp only [hu_mem, ↓reduceIte]
          have hne : p ≠ (e u).1 := fun h => hpH (h ▸ (e u).2)
          have hnadj : ¬ G.Adj p (e u).1 := fun h =>
            hu_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [hG.srg.nonadj_common hne hnadj] at hsplit; omega
      rw [Finset.sum_congr rfl fun u _ => hu u]
      have h25 := (conway99_q3_outer_deg_le_two hG e hpH).1
      rcases (q3_isValid_iff _).mp (Finset.mem_filter.mp h25).2 with
        h0 | ⟨x, hx⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [h0] at hp2; simp at hp2
      · rw [hx] at hp2; simp at hp2
      · rw [hk]
        exact (by decide : ∀ j : Fin 12,
          (∑ u : Fin 8, ((if u ∈ q3Edge12 j then 1 else 2) -
            (q3.neighborFinset u ∩ q3Edge12 j).card)) = 8) k
      · rw [hk]
        exact (by decide : ∀ j : Fin 4,
          (∑ u : Fin 8, ((if u ∈ q3Antipode4 j then 1 else 2) -
            (q3.neighborFinset u ∩ q3Antipode4 j).card)) = 8) k
    have hpt : ∀ v ∈ G.neighborFinset p \ H,
        (attachSetQ3 e v).card + (if (attachSetQ3 e v).card = 0 then 1 else 0) =
          1 + (if (attachSetQ3 e v).card = 2 then 1 else 0) := by
      intro v hv
      have h2 : (attachSetQ3 e v).card ≤ 2 := by
        rw [q3_card_attachSet e v]
        exact (conway99_q3_outer_deg_le_two hG e (Finset.mem_sdiff.mp hv).2).2
      interval_cases (attachSetQ3 e v).card <;> simp
    have hsum := Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      ← Finset.card_filter] at hsum
    have hW0_eq : (G.neighborFinset p \ H).filter (fun v => (attachSetQ3 e v).card = 0) =
        G.neighborFinset p ∩ W0 := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, W0, attachClassQ3,
        Finset.mem_univ, true_and, Finset.card_eq_zero]
      tauto
    have hP_eq : (G.neighborFinset p \ H).filter (fun v => (attachSetQ3 e v).card = 2) =
        G.neighborFinset p ∩ P20 := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, P20, q3P20Set,
        Finset.mem_univ, true_and]
      tauto
    rw [hsum8, hW0_eq, hNH12, hP_eq] at hsum
    dsimp only [W0, P20] at hsum
    omega

/-- **Exact `Q₃` Global Edge Identities & Pure-`ℤ` Rayleigh Ceiling (`conway99_q3_w0_p20_edge_identities_and_rayleigh`):**
In ANY Conway-99 graph (NO `#L₂(3) = 0`, NO symmetry assumption, ZERO floating point), every
induced `H ≅ Q₃` satisfies:
1. `E[P₂₀, W₀] = 80 + 2 |E(P₂₀)|`,
2. `2 e(W₀, W₀) = 34 + 2 |E(P₂₀)|` and **`e(W₀, W₀) = 17 + |E(P₂₀)|`**,
3. **`2 e(W₀, W₀) ≤ 127`** (pure-`ℤ` Rayleigh bound on `1_{W₀}`: `99 · 2 e(W₀, W₀) ≤ 12650`),
4. **`e(W₀, W₀) ≤ 63`**, and
5. **`|E(P₂₀)| ≤ 46`**! -/
theorem conway99_q3_w0_p20_edge_identities_and_rayleigh (hG : IsConway99 G) {H : Finset V}
    (e : q3 ≃g G.induce (H : Set V)) :
    let W0 := attachClassQ3 H e ∅
    let P20 := q3P20Set H e
    dirEdgeCount G P20 W0 = 80 + 2 * inducedEdgeCard G P20 ∧
    dirEdgeCount G W0 W0 = 34 + dirEdgeCount G P20 P20 ∧
    inducedEdgeCard G W0 = 17 + inducedEdgeCard G P20 ∧
    dirEdgeCount G W0 W0 ≤ 127 ∧
    inducedEdgeCard G W0 ≤ 63 ∧
    inducedEdgeCard G P20 ≤ 46 := by
  let W0 := attachClassQ3 H e ∅
  let P20 := q3P20Set H e
  obtain ⟨hW0_card, _, _, _, _, _, _, hP20_card⟩ := conway99_q3_unique_outer_profile hG e
  obtain ⟨hW0_deg, hP20_deg⟩ := conway99_q3_pointwise_w0_p20_degrees hG e
  obtain ⟨hW0_shake, hW0_ray⟩ := conway99_subset_rayleigh_bound hG W0
  have hP20_shake := (conway99_subset_rayleigh_bound hG P20).1
  have hsum_W0 : dirEdgeCount G W0 P20 = 46 + dirEdgeCount G W0 W0 := by
    unfold dirEdgeCount
    rw [Finset.sum_congr rfl fun w hw => hW0_deg w hw, Finset.sum_add_distrib, Finset.sum_const,
      smul_eq_mul, hW0_card]
  have hsum_P20 : dirEdgeCount G P20 W0 = 80 + dirEdgeCount G P20 P20 := by
    unfold dirEdgeCount
    rw [Finset.sum_congr rfl fun p hp => hP20_deg p hp, Finset.sum_add_distrib, Finset.sum_const,
      smul_eq_mul, hP20_card]
  have hE_PW : dirEdgeCount G P20 W0 = 80 + 2 * inducedEdgeCard G P20 := by
    rw [hsum_P20, hP20_shake]
  have hdir_eq : dirEdgeCount G W0 W0 = 34 + dirEdgeCount G P20 P20 := by
    have hcomm := dirEdgeCount_comm (G := G) W0 P20
    omega
  have hedge_eq : inducedEdgeCard G W0 = 17 + inducedEdgeCard G P20 := by omega
  have hdir_le127 : dirEdgeCount G W0 W0 ≤ 127 := by
    rw [hW0_card] at hW0_ray; omega
  have heW0_le63 : inducedEdgeCard G W0 ≤ 63 := by omega
  have heP20_le46 : inducedEdgeCard G P20 ≤ 46 := by omega
  exact ⟨hE_PW, hdir_eq, hedge_eq, hdir_le127, heW0_le63, heP20_le46⟩

end Q3Theory

end Graphs.Conway99
