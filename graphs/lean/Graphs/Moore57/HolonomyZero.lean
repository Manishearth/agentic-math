import Graphs.Moore57.Basic

/-!
# The Holonomy-Zero Theorem for Moore Graphs with `Fix(x) ≅ C₅`

This module formalizes the Holonomy-Zero Theorem: for any odd integer `p ≥ 3`, any girth-5 Moore
graph `G` of degree `p + 2` (i.e. `srg((p+2)^2 + 1, p+2, 0, 1)`), and any automorphism `x` with
`x ^ p = 1` acting freely off `Fix(x) ≅ C₅`:

* The five external neighborhoods `U_i = N(c_i) \ Fix(x)` (`i : ZMod 5`) are pairwise disjoint
  free `x`-orbits of size `p`, connected in a pentagram (`U_i` matched equivariantly to `U_{i+2}`
  by shifts `s_i : ZMod p`).
* The pentagram shift holonomy `σ = ∑ i : ZMod 5, s_i` vanishes in `ZMod p` (`σ = 0`).
* Consequently, the induced subgraph `G[U]` on `U = ⋃_i U_i` is isomorphic to `p` vertex-disjoint
  5-cycles (`p C₅`).

## Applications
* `p = 5`: any order-5 automorphism of the Hoffman–Singleton graph (`d = 7`) with `Fix(x) ≅ C₅`.
* `p = 55`: any `C₅₅` subgroup of Moore-57 (`d = 57`) with `Fix(C₅₅) ≅ C₅`.

## Main results
* `Graphs.Moore57.holonomy_zero_fix_c5_odd`: general odd `p ≥ 3` theorem (both `σ = 0` and the
  explicit graph isomorphism `p C₅ ≃g G[U]`).
* `Graphs.Moore57.holonomy_zero_fix_c5`: prime corollary for any odd prime `p` (where freeness
  off `Fix(x)` is automatic).
-/

namespace Graphs.Moore57

open scoped BigOperators

section HolonomyZero

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma zmod5_cases (m : ZMod 5) :
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
  revert m; decide

/-- The disjoint union of `p` copies of `C₅`, on vertex set `ZMod p × ZMod 5`. -/
def disjointC5Graph (p : ℕ) : SimpleGraph (ZMod p × ZMod 5) where
  Adj a b := a.1 = b.1 ∧ (b.2 = a.2 + 1 ∨ b.2 = a.2 - 1)
  symm := ⟨by
    rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ ⟨hr, h | h⟩
    · refine ⟨hr.symm, Or.inr ?_⟩; linear_combination -h
    · refine ⟨hr.symm, Or.inl ?_⟩; linear_combination -h⟩
  loopless := ⟨by
    rintro ⟨r, j⟩ ⟨_, h | h⟩
    · have h1 : (1 : ZMod 5) = 0 := by linear_combination -h
      exact (by decide : (1 : ZMod 5) ≠ 0) h1
    · have h1 : (1 : ZMod 5) = 0 := by linear_combination h
      exact (by decide : (1 : ZMod 5) ≠ 0) h1⟩

/-- Action of `ZMod p` on `V` via `x` (intended when `x ^ p = 1`). -/
def zmodPAct {G : SimpleGraph V} (p : ℕ) (x : Aut G) (k : ZMod p) (v : V) : V :=
  (x ^ k.val) v

omit [Fintype V] [DecidableEq V] in
private lemma pow_mod_p {G : SimpleGraph V} {p : ℕ} (x : Aut G) (hxp : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p]
  rw [pow_add, pow_mul, hxp, one_pow, one_mul]

omit [Fintype V] [DecidableEq V] in
private lemma zmodPAct_zero {G : SimpleGraph V} {p : ℕ} [NeZero p] (x : Aut G) (v : V) :
    zmodPAct p x 0 v = v := by
  simp [zmodPAct]

omit [Fintype V] [DecidableEq V] in
private lemma zmodPAct_add {G : SimpleGraph V} {p : ℕ} [NeZero p] (x : Aut G) (hxp : x ^ p = 1)
    (a b : ZMod p) (v : V) :
    zmodPAct p x (a + b) v = zmodPAct p x a (zmodPAct p x b v) := by
  simp only [zmodPAct, ZMod.val_add]
  rw [pow_mod_p x hxp (a.val + b.val), pow_add]
  rfl

omit [Fintype V] [DecidableEq V] in
private lemma zmodPAct_adj {G : SimpleGraph V} {p : ℕ} (x : Aut G) (k : ZMod p) (u v : V) :
    G.Adj (zmodPAct p x k u) (zmodPAct p x k v) ↔ G.Adj u v :=
  (x ^ k.val).map_rel_iff

omit [Fintype V] [DecidableEq V] in
private lemma zmodPAct_fix {G : SimpleGraph V} {p : ℕ} (x : Aut G) {z : V} (hz : x z = z)
    (k : ZMod p) : zmodPAct p x k z = z := by
  simp only [zmodPAct]
  induction k.val with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change x ((x ^ n) z) = z
    rw [ih, hz]

private lemma zmodP_sum_eq_zero_of_odd {p : ℕ} [NeZero p] (hp : Odd p) :
    ∑ d : ZMod p, d = 0 := by
  have h2sum : (2 : ZMod p) * (∑ d : ZMod p, d) = 0 := by
    have hneg : ∑ d : ZMod p, (-d) = ∑ d : ZMod p, d :=
      Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun _ => rfl)
    have hadd : (∑ d : ZMod p, d) + (∑ d : ZMod p, (-d)) = 0 := by
      rw [← Finset.sum_add_distrib]
      simp
    rw [hneg, ← two_mul] at hadd
    exact hadd
  rcases hp with ⟨m, rfl⟩
  have h2inv : ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (2 : ZMod (2 * m + 1)) = 1 := by
    have hnat : (m + 1) * 2 = (2 * m + 1) + 1 := by omega
    have hcast : (((m + 1) * 2 : ℕ) : ZMod (2 * m + 1)) =
        (((2 * m + 1) + 1 : ℕ) : ZMod (2 * m + 1)) := congrArg Nat.cast hnat
    rw [Nat.cast_mul, Nat.cast_add (2 * m + 1) 1, ZMod.natCast_self, zero_add, Nat.cast_one] at hcast
    exact hcast
  calc
    ∑ d : ZMod (2 * m + 1), d = 1 * (∑ d : ZMod (2 * m + 1), d) := (one_mul _).symm
    _ = (((m + 1 : ℕ) : ZMod (2 * m + 1)) * 2) * (∑ d : ZMod (2 * m + 1), d) := by rw [h2inv]
    _ = ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (2 * ∑ d : ZMod (2 * m + 1), d) := mul_assoc _ _ _
    _ = 0 := by rw [h2sum, mul_zero]

/-- **Holonomy-Zero Theorem (odd `p ≥ 3`)**: for any odd `p ≥ 3`, any Moore graph `G` of degree
`p + 2`, and any automorphism `x` with `x ^ p = 1` acting freely off `Fix(x) ≅ C₅`:
1. For any choice of basepoints `u i ∈ N(c i) \ Fix(x)`, the pentagram matching shifts
   `s : ZMod 5 → ZMod p` (`G.Adj (u i) (x^(s i) (u (i + 2)))`) exist uniquely and satisfy
   `∑ i : ZMod 5, s i = 0`.
2. The induced subgraph of `G` on `U = N(Fix(x)) \ Fix(x)` is isomorphic to `p C₅`. -/
theorem holonomy_zero_fix_c5_odd {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : ℕ} (hp_odd : Odd p) (hp3 : 3 ≤ p)
    (hG : IsMooreGraph G (p + 2)) (x : Aut G) (hxp : x ^ p = 1)
    (hfree : ∀ v : V, x v ≠ v → ∀ k : ZMod p, zmodPAct p x k v = v → k = 0)
    (c : ZMod 5 ↪ V)
    (hc_fix : ∀ v : V, x v = v ↔ v ∈ Set.range c)
    (hc_adj : ∀ i j : ZMod 5, G.Adj (c i) (c j) ↔ j = i + 1 ∨ j = i - 1) :
    let F : Finset V := Finset.univ.image c
    let U : Finset V := Finset.univ.biUnion (fun i : ZMod 5 => G.neighborFinset (c i) \ F)
    (∀ (u : ZMod 5 → V), (∀ i : ZMod 5, u i ∈ G.neighborFinset (c i) \ F) →
      ∃ s : ZMod 5 → ZMod p,
        (∀ i : ZMod 5, ∀ t : ZMod p,
          G.Adj (zmodPAct p x t (u i)) (zmodPAct p x (t + s i) (u (i + 2)))) ∧
        ∑ i : ZMod 5, s i = 0) ∧
    Nonempty (disjointC5Graph p ≃g G.induce (U : Set V)) := by
  have : NeZero p := ⟨by omega⟩
  intro F U
  have hmem_F : ∀ v : V, v ∈ F ↔ x v = v := by
    intro v
    rw [hc_fix v]
    simp [F]
  have hci_fix : ∀ i : ZMod 5, x (c i) = c i := fun i =>
    (hc_fix (c i)).mpr ⟨i, rfl⟩
  let Ui : ZMod 5 → Finset V := fun i => G.neighborFinset (c i) \ F
  -- Each `Ui i` has cardinality `p`.
  have hUi_card : ∀ i : ZMod 5, (Ui i).card = p := by
    intro i
    have hinter : G.neighborFinset (c i) ∩ F = {c (i + 1), c (i - 1)} := by
      ext v
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, F, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hadj, j, rfl⟩
        rcases (hc_adj i j).mp hadj with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨(hc_adj i (i + 1)).mpr (Or.inl rfl), i + 1, rfl⟩
        · exact ⟨(hc_adj i (i - 1)).mpr (Or.inr rfl), i - 1, rfl⟩
    have hne_pm : c (i + 1) ≠ c (i - 1) := by
      intro h
      have heq := c.injective h
      have h2 : (2 : ZMod 5) = 0 := by linear_combination heq
      exact (by decide : (2 : ZMod 5) ≠ 0) h2
    have h2 : (G.neighborFinset (c i) ∩ F).card = 2 := by
      rw [hinter, Finset.card_pair hne_pm]
    have hdeg : (G.neighborFinset (c i)).card = p + 2 := by
      rw [G.card_neighborFinset_eq_degree, hG.regular (c i)]
    have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset (c i)) F
    change (Ui i).card + (G.neighborFinset (c i) ∩ F).card = (G.neighborFinset (c i)).card at hsplit
    omega
  -- The five sets `Ui i` are pairwise disjoint.
  have hUi_disj : ∀ i j : ZMod 5, i ≠ j → Disjoint (Ui i) (Ui j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have h1 : G.Adj (c i) v := (SimpleGraph.mem_neighborFinset G (c i) v).mp (Finset.mem_sdiff.mp hvi).1
    have h2 : G.Adj (c j) v := (SimpleGraph.mem_neighborFinset G (c j) v).mp (Finset.mem_sdiff.mp hvj).1
    have hvF : v ∉ F := (Finset.mem_sdiff.mp hvi).2
    by_cases hadj : G.Adj (c i) (c j)
    · exact hG.triangle_free (c i) (c j) v hadj h2 h1
    · have hcij_ne : c i ≠ c j := fun h => hij (c.injective h)
      obtain ⟨d, hj_eq⟩ : ∃ d : ZMod 5, j = i + d := ⟨j - i, by ring⟩
      have hd_ne0 : d ≠ 0 := by intro h0; apply hij; rw [hj_eq, h0, add_zero]
      have hd_ne1 : d ≠ 1 := fun h => hadj ((hc_adj i j).mpr (Or.inl (by rw [hj_eq, h])))
      have hd_ne4 : d ≠ -1 := fun h => hadj ((hc_adj i j).mpr (Or.inr (by rw [hj_eq, h]; ring)))
      rcases zmod5_cases d with rfl | rfl | rfl | rfl | rfl
      · exact hd_ne0 rfl
      · exact hd_ne1 rfl
      · -- `j = i + 2`: `c (i + 1)` is already a common neighbor of `c i` and `c j`.
        have hcn1 : G.Adj (c i) (c (i + 1)) := (hc_adj i (i + 1)).mpr (Or.inl rfl)
        have hcn2 : G.Adj (c j) (c (i + 1)) := (hc_adj j (i + 1)).mpr (Or.inr (by rw [hj_eq]; ring))
        have hv_eq : v = c (i + 1) := hG.common_neighbor_unique hcij_ne h1 h2 hcn1 hcn2
        exact hvF (hv_eq ▸ Finset.mem_image.mpr ⟨i + 1, Finset.mem_univ _, rfl⟩)
      · -- `j = i + 3 = i - 2`: `c (i - 1)` is already a common neighbor of `c i` and `c j`.
        have h3 : (3 : ZMod 5) = -2 := by decide
        have hcn1 : G.Adj (c i) (c (i - 1)) := (hc_adj i (i - 1)).mpr (Or.inr rfl)
        have hcn2 : G.Adj (c j) (c (i - 1)) :=
          (hc_adj j (i - 1)).mpr (Or.inl (by rw [hj_eq, show (3 : ZMod 5) = -2 from h3]; ring))
        have hv_eq : v = c (i - 1) := hG.common_neighbor_unique hcij_ne h1 h2 hcn1 hcn2
        exact hvF (hv_eq ▸ Finset.mem_image.mpr ⟨i - 1, Finset.mem_univ _, rfl⟩)
      · exact hd_ne4 (by decide)
  -- Each `Ui i` is `x`-invariant and a single free `x`-orbit.
  have hUi_inv : ∀ (i : ZMod 5) (k : ZMod p) {v : V}, v ∈ Ui i → zmodPAct p x k v ∈ Ui i := by
    intro i k v hv
    have h1 : G.Adj (c i) v := (SimpleGraph.mem_neighborFinset G (c i) v).mp (Finset.mem_sdiff.mp hv).1
    have h2 : v ∉ F := (Finset.mem_sdiff.mp hv).2
    refine Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G (c i) _).mpr ?_, ?_⟩
    · have := (zmodPAct_adj x k (c i) v).mpr h1
      rwa [zmodPAct_fix x (hci_fix i)] at this
    · intro hmem
      have hfix : x (zmodPAct p x k v) = zmodPAct p x k v := (hmem_F _).mp hmem
      have hv_eq : v = zmodPAct p x (-k) (zmodPAct p x k v) := by
        rw [← zmodPAct_add x hxp, neg_add_cancel, zmodPAct_zero]
      have hv_fix : x v = v := by
        rw [hv_eq, zmodPAct_fix x hfix (-k)]
        exact hfix
      exact h2 ((hmem_F v).mpr hv_fix)
  have hact_inj : ∀ {v : V}, v ∉ F → Function.Injective (fun k : ZMod p => zmodPAct p x k v) := by
    intro v hvF a b hab
    have hv_ne : x v ≠ v := fun h => hvF ((hmem_F v).mpr h)
    have hfix_ba : zmodPAct p x (b - a) v = v := by
      have h1 := congrArg (zmodPAct p x (-a)) hab
      rw [← zmodPAct_add x hxp, ← zmodPAct_add x hxp, neg_add_cancel, zmodPAct_zero] at h1
      rw [sub_eq_neg_add]
      exact h1.symm
    exact (sub_eq_zero.mp (hfree v hv_ne (b - a) hfix_ba)).symm
  have hUi_orbit : ∀ (i : ZMod 5) {u : V}, u ∈ Ui i →
      ∀ v ∈ Ui i, ∃! k : ZMod p, zmodPAct p x k u = v := by
    intro i u hu
    have huF : u ∉ F := (Finset.mem_sdiff.mp hu).2
    have himg_sub : Finset.univ.image (fun k : ZMod p => zmodPAct p x k u) ⊆ Ui i := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
      exact hUi_inv i k hu
    have himg_card : (Finset.univ.image (fun k : ZMod p => zmodPAct p x k u)).card = p := by
      rw [Finset.card_image_of_injective _ (hact_inj huF), Finset.card_univ, ZMod.card]
    have himg_eq : Finset.univ.image (fun k : ZMod p => zmodPAct p x k u) = Ui i :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, hUi_card i])
    intro v hv
    rw [← himg_eq] at hv
    rcases Finset.mem_image.mp hv with ⟨k, _, hk⟩
    exact ⟨k, hk, fun k' hk' => hact_inj huF (hk'.trans hk.symm)⟩
  -- Structural adjacency facts inside `U`:
  -- (a) No edges within `Ui i`.
  have hUi_indep : ∀ (i : ZMod 5) {u v : V}, u ∈ Ui i → v ∈ Ui i → ¬ G.Adj u v := by
    intro i u v hu hv huv
    have h1 : G.Adj (c i) u := (SimpleGraph.mem_neighborFinset G (c i) u).mp (Finset.mem_sdiff.mp hu).1
    have h2 : G.Adj (c i) v := (SimpleGraph.mem_neighborFinset G (c i) v).mp (Finset.mem_sdiff.mp hv).1
    exact hG.triangle_free (c i) u v h1 huv h2
  -- (b) No edges between `Ui i` and `Ui (i + 1)` (or `Ui (i - 1)`).
  have hUi_no_adj_next : ∀ (i : ZMod 5) {u v : V}, u ∈ Ui i → v ∈ Ui (i + 1) → ¬ G.Adj u v := by
    intro i u v hu hv huv
    have h1 : G.Adj (c i) u := (SimpleGraph.mem_neighborFinset G (c i) u).mp (Finset.mem_sdiff.mp hu).1
    have h2 : G.Adj (c (i + 1)) v := (SimpleGraph.mem_neighborFinset G (c (i + 1)) v).mp (Finset.mem_sdiff.mp hv).1
    have hc12 : G.Adj (c i) (c (i + 1)) := (hc_adj i (i + 1)).mpr (Or.inl rfl)
    have hciv_ne : c i ≠ v := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hu_eq : u = c (i + 1) := hG.common_neighbor_unique hciv_ne h1 huv.symm hc12 h2.symm
    exact (Finset.mem_sdiff.mp hu).2 (hu_eq ▸ Finset.mem_image.mpr ⟨i + 1, Finset.mem_univ _, rfl⟩)
  -- (c) Every `u ∈ Ui i` has a unique neighbor in `Ui (i + 2)` (and in `Ui (i - 2)`).
  have hUi_match : ∀ (i : ZMod 5) {u : V}, u ∈ Ui i → ∃! v : V, v ∈ Ui (i + 2) ∧ G.Adj u v := by
    intro i u hu
    have huF : u ∉ F := (Finset.mem_sdiff.mp hu).2
    have hne : u ≠ c (i + 2) := fun h => huF (h ▸ Finset.mem_image.mpr ⟨i + 2, Finset.mem_univ _, rfl⟩)
    have hnadj : ¬ G.Adj u (c (i + 2)) := by
      intro hadj
      have hu2 : u ∈ Ui (i + 2) := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ u).mpr hadj.symm, huF⟩
      have hi2 : i ≠ i + 2 := by
        intro h
        have h0 : i + 2 - i = 0 := by rw [← h, sub_self]
        simp only [add_sub_cancel_left] at h0
        exact (by decide : (2 : ZMod 5) ≠ 0) h0
      exact Finset.disjoint_left.mp (hUi_disj i (i + 2) hi2) hu hu2
    obtain ⟨v, ⟨huv, hvc⟩, hv_uniq⟩ := hG.unique_common_neighbor u (c (i + 2)) hne hnadj
    have hvF : v ∉ F := by
      intro hvmem
      rcases Finset.mem_image.mp hvmem with ⟨k, _, rfl⟩
      have hk_ne_i : i ≠ k := by
        intro rfl
        have : G.Adj (c i) (c (i + 2)) := hvc.symm
        rcases (hc_adj i (i + 2)).mp this with h | h
        · have : (1 : ZMod 5) = 0 := by linear_combination h
          exact (by decide : (1 : ZMod 5) ≠ 0) this
        · have : (3 : ZMod 5) = 0 := by linear_combination h
          exact (by decide : (3 : ZMod 5) ≠ 0) this
      have huk : u ∈ Ui k := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G (c k) u).mpr huv.symm, huF⟩
      exact Finset.disjoint_left.mp (hUi_disj i k hk_ne_i) hu huk
    have hv_mem : v ∈ Ui (i + 2) := Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ v).mpr hvc, hvF⟩
    refine ⟨v, ⟨hv_mem, huv⟩, ?_⟩
    rintro v' ⟨hv'_mem, huv'⟩
    have hv'c : G.Adj (c (i + 2)) v' := (SimpleGraph.mem_neighborFinset G _ v').mp (Finset.mem_sdiff.mp hv'_mem).1
    exact hv_uniq v' ⟨huv', hv'c⟩
  -- Core proof of Part 1: for any basepoints `u`, construct `s` and prove `∑ s i = 0`.
  have hpart1 :
      ∀ (u : ZMod 5 → V), (∀ i : ZMod 5, u i ∈ Ui i) →
        ∃ s : ZMod 5 → ZMod p,
          (∀ i : ZMod 5, ∀ t : ZMod p,
            G.Adj (zmodPAct p x t (u i)) (zmodPAct p x (t + s i) (u (i + 2)))) ∧
          ∑ i : ZMod 5, s i = 0 := by
    intro u hu
    -- For each `i`, define `s i` from the unique neighbor of `u i` in `Ui (i + 2)`.
    have hs_ex : ∀ i : ZMod 5, ∃ s : ZMod p, G.Adj (u i) (zmodPAct p x s (u (i + 2))) := by
      intro i
      obtain ⟨v, ⟨hv_mem, huv⟩, _⟩ := hUi_match i (hu i)
      obtain ⟨s, hs, _⟩ := hUi_orbit (i + 2) (hu (i + 2)) v hv_mem
      exact ⟨s, hs ▸ huv⟩
    let s : ZMod 5 → ZMod p := fun i => Classical.choose (hs_ex i)
    have hs_adj : ∀ i : ZMod 5, G.Adj (u i) (zmodPAct p x (s i) (u (i + 2))) :=
      fun i => Classical.choose_spec (hs_ex i)
    have hs_equiv : ∀ i : ZMod 5, ∀ t : ZMod p,
        G.Adj (zmodPAct p x t (u i)) (zmodPAct p x (t + s i) (u (i + 2))) := by
      intro i t
      rw [zmodPAct_add x hxp t (s i)]
      exact (zmodPAct_adj x t _ _).mpr (hs_adj i)
    refine ⟨s, hs_equiv, ?_⟩
    -- Define `W₀ = N(u 0) \ (F ∪ U)`.
    let W₀ : Finset V := G.neighborFinset (u 0) \ (F ∪ U)
    -- Every neighbor of `u 0` inside `F ∪ U` is one of `c 0`, `x^(s 0) (u 2)`, or `x^(-s 3) (u 3)`.
    have hv_in_U3 : G.Adj (u 0) (zmodPAct p x (-(s 3)) (u 3)) := by
      have h1 := hs_equiv 3 (-(s 3))
      have h32 : (3 : ZMod 5) + 2 = 0 := by decide
      rw [neg_add_cancel, h32, zmodPAct_zero] at h1
      exact h1.symm
    have hFU_inter :
        G.neighborFinset (u 0) ∩ (F ∪ U) =
          {c 0, zmodPAct p x (s 0) (u 2), zmodPAct p x (-(s 3)) (u 3)} := by
      ext v
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨huv, hvF | hvU⟩
        · rcases Finset.mem_image.mp hvF with ⟨k, _, rfl⟩
          have hk0 : k = 0 := by
            by_contra hk
            have hu_k : u 0 ∈ Ui k :=
              Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G (c k) _).mpr huv.symm,
                (Finset.mem_sdiff.mp (hu 0)).2⟩
            exact Finset.disjoint_left.mp (hUi_disj 0 k (Ne.symm hk)) (hu 0) hu_k
          left; rw [hk0]
        · rcases Finset.mem_biUnion.mp hvU with ⟨k, _, hvk⟩
          rcases zmod5_cases k with rfl | rfl | rfl | rfl | rfl
          · exact (hUi_indep 0 (hu 0) hvk huv).elim
          · exact (hUi_no_adj_next 0 (hu 0) hvk huv).elim
          · right; left
            obtain ⟨v₀, _, hv₀_uniq⟩ := hUi_match 0 (hu 0)
            have h1 := hv₀_uniq v ⟨hvk, huv⟩
            have h2 := hv₀_uniq (zmodPAct p x (s 0) (u 2)) ⟨hUi_inv 2 (s 0) (hu 2), hs_adj 0⟩
            exact h1.trans h2.symm
          · right; right
            have h0_ne_c3 : u 0 ≠ c 3 := fun h =>
              (Finset.mem_sdiff.mp (hu 0)).2 (h ▸ Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩)
            have hv_c3 : G.Adj (c 3) v := (SimpleGraph.mem_neighborFinset G (c 3) v).mp (Finset.mem_sdiff.mp hvk).1
            have hu3_mem : zmodPAct p x (-(s 3)) (u 3) ∈ Ui 3 := hUi_inv 3 (-(s 3)) (hu 3)
            have hu3_c3 : G.Adj (c 3) (zmodPAct p x (-(s 3)) (u 3)) :=
              (SimpleGraph.mem_neighborFinset G (c 3) _).mp (Finset.mem_sdiff.mp hu3_mem).1
            exact hG.common_neighbor_unique h0_ne_c3 huv hv_c3 hv_in_U3 hu3_c3
          · have h41 : (4 : ZMod 5) + 1 = 0 := by decide
            exact (hUi_no_adj_next 4 hvk (by rw [h41]; exact hu 0) huv.symm).elim
      · rintro (rfl | rfl | rfl)
        · exact ⟨((SimpleGraph.mem_neighborFinset G (c 0) (u 0)).mp (Finset.mem_sdiff.mp (hu 0)).1).symm,
            Or.inl (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)⟩
        · exact ⟨hs_adj 0, Or.inr (Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ _, hUi_inv 2 (s 0) (hu 2)⟩)⟩
        · exact ⟨hv_in_U3, Or.inr (Finset.mem_biUnion.mpr ⟨3, Finset.mem_univ _, hUi_inv 3 (-(s 3)) (hu 3)⟩)⟩
    have hFU_card : (G.neighborFinset (u 0) ∩ (F ∪ U)).card = 3 := by
      rw [hFU_inter]
      have hne1 : c 0 ≠ zmodPAct p x (s 0) (u 2) := fun h =>
        (Finset.mem_sdiff.mp (hUi_inv 2 (s 0) (hu 2))).2 (h ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
      have hne2 : c 0 ≠ zmodPAct p x (-(s 3)) (u 3) := fun h =>
        (Finset.mem_sdiff.mp (hUi_inv 3 (-(s 3)) (hu 3))).2 (h ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
      have hne3 : zmodPAct p x (s 0) (u 2) ≠ zmodPAct p x (-(s 3)) (u 3) := fun h =>
        Finset.disjoint_left.mp (hUi_disj 2 3 (by decide)) (hUi_inv 2 (s 0) (hu 2))
          (h ▸ hUi_inv 3 (-(s 3)) (hu 3))
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne3]
      · simp [hne1, hne2]
    have hW₀_card : W₀.card = p - 1 := by
      have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset (u 0)) (F ∪ U)
      have hdeg : (G.neighborFinset (u 0)).card = p + 2 := by
        rw [G.card_neighborFinset_eq_degree, hG.regular (u 0)]
      change W₀.card + (G.neighborFinset (u 0) ∩ (F ∪ U)).card = (G.neighborFinset (u 0)).card at hsplit
      omega
    -- Every `w ∈ W₀` has a unique neighbor `x^(t i w) (u i)` in each `Ui i`.
    have ht_ex : ∀ (i : ZMod 5) (w : V), w ∈ W₀ →
        ∃ t : ZMod p, G.Adj w (zmodPAct p x t (u i)) := by
      intro i w hw
      have hw_not_FU : w ∉ F ∪ U := (Finset.mem_sdiff.mp hw).2
      have hwF : w ∉ F := fun h => hw_not_FU (Finset.mem_union_left _ h)
      have hwU : w ∉ U := fun h => hw_not_FU (Finset.mem_union_right _ h)
      have hne : w ≠ c i := fun h => hwF (h ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have hnadj : ¬ G.Adj w (c i) := fun hadj =>
        hwU (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G (c i) w).mpr hadj.symm, hwF⟩⟩)
      obtain ⟨v, ⟨hwv, hvc⟩, _⟩ := hG.unique_common_neighbor w (c i) hne hnadj
      have hvF : v ∉ F := by
        intro hvmem
        rcases Finset.mem_image.mp hvmem with ⟨k, _, rfl⟩
        exact hwU (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G (c k) w).mpr hwv.symm, hwF⟩⟩)
      have hv_mem : v ∈ Ui i :=
        Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G (c i) v).mpr hvc, hvF⟩
      obtain ⟨t, ht, _⟩ := hUi_orbit i (hu i) v hv_mem
      exact ⟨t, ht ▸ hwv⟩
    let t : ZMod 5 → V → ZMod p := fun i w =>
      if hw : w ∈ W₀ then Classical.choose (ht_ex i w hw) else 0
    have ht_adj : ∀ (i : ZMod 5) {w : V}, w ∈ W₀ → G.Adj w (zmodPAct p x (t i w) (u i)) := by
      intro i w hw
      dsimp only [t]
      split_ifs
      exact Classical.choose_spec (ht_ex i w hw)
    -- For each `i : ZMod 5`, the difference map `w ↦ t (i + 2) w - t i w` is a bijection `W₀ ↔ univ.erase (s i)`.
    have hsum_i : ∀ i : ZMod 5, ∑ w ∈ W₀, (t (i + 2) w - t i w) = -s i := by
      intro i
      let Δ : V → ZMod p := fun w => t (i + 2) w - t i w
      have hΔ_ne : ∀ w ∈ W₀, Δ w ∈ (Finset.univ.erase (s i) : Finset (ZMod p)) := by
        intro w hw
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hsum_eq : t i w + s i = t (i + 2) w := by linear_combination -heq
        have h1 := ht_adj i hw
        have h2 := ht_adj (i + 2) hw
        have h3 := hs_equiv i (t i w)
        rw [hsum_eq] at h3
        exact hG.triangle_free w (zmodPAct p x (t i w) (u i)) (zmodPAct p x (t (i + 2) w) (u (i + 2)))
          h1 h3 h2
      have hΔ_inj : Set.InjOn Δ W₀ := by
        intro w₁ hw₁ w₂ hw₂ heq
        let k : ZMod p := t i w₂ - t i w₁
        have hk2 : k + t (i + 2) w₁ = t (i + 2) w₂ := by
          dsimp only [Δ] at heq
          linear_combination heq
        have hk1 : k + t i w₁ = t i w₂ := by simp [k]
        have hshift1 : G.Adj (zmodPAct p x k w₁) (zmodPAct p x (t i w₂) (u i)) := by
          have h := (zmodPAct_adj x k w₁ (zmodPAct p x (t i w₁) (u i))).mpr (ht_adj i hw₁)
          rwa [← zmodPAct_add x hxp, hk1] at h
        have hshift2 : G.Adj (zmodPAct p x k w₁) (zmodPAct p x (t (i + 2) w₂) (u (i + 2))) := by
          have h := (zmodPAct_adj x k w₁ (zmodPAct p x (t (i + 2) w₁) (u (i + 2)))).mpr (ht_adj (i + 2) hw₁)
          rwa [← zmodPAct_add x hxp, hk2] at h
        have hv12_ne : zmodPAct p x (t i w₂) (u i) ≠ zmodPAct p x (t (i + 2) w₂) (u (i + 2)) := by
          intro h
          have hi2 : i ≠ i + 2 := by
            intro hi; have : (2 : ZMod 5) = 0 := by linear_combination -hi
            exact (by decide : (2 : ZMod 5) ≠ 0) this
          exact Finset.disjoint_left.mp (hUi_disj i (i + 2) hi2)
            (hUi_inv i (t i w₂) (hu i)) (h ▸ hUi_inv (i + 2) (t (i + 2) w₂) (hu (i + 2)))
        have hw2_eq : zmodPAct p x k w₁ = w₂ :=
          hG.common_neighbor_unique hv12_ne hshift1.symm hshift2.symm
            (ht_adj i hw₂).symm (ht_adj (i + 2) hw₂).symm
        -- Now both `w₁` and `w₂ = x^k w₁` are adjacent to `u 0`, forcing `k = 0`.
        have hu0_w1 : G.Adj (u 0) w₁ := (SimpleGraph.mem_neighborFinset G (u 0) w₁).mp (Finset.mem_sdiff.mp hw₁).1
        have hu0_w2 : G.Adj (u 0) (zmodPAct p x k w₁) := by
          rw [hw2_eq]
          exact (SimpleGraph.mem_neighborFinset G (u 0) w₂).mp (Finset.mem_sdiff.mp hw₂).1
        have hu0_shift_w1 : G.Adj (zmodPAct p x (-k) (u 0)) w₁ := by
          have h := (zmodPAct_adj x (-k) (u 0) (zmodPAct p x k w₁)).mpr hu0_w2
          rwa [← zmodPAct_add x hxp, neg_add_cancel, zmodPAct_zero] at h
        have hk0 : k = 0 := by
          by_contra hk_ne
          have hu0_ne_shift : u 0 ≠ zmodPAct p x (-k) (u 0) := by
            intro h
            have h0 : (0 : ZMod p) = -k :=
              hact_inj (Finset.mem_sdiff.mp (hu 0)).2 (by dsimp only; rw [zmodPAct_zero]; exact h)
            exact hk_ne (neg_eq_zero.mp h0.symm)
          have hu0_c0 : G.Adj (u 0) (c 0) :=
            ((SimpleGraph.mem_neighborFinset G (c 0) (u 0)).mp (Finset.mem_sdiff.mp (hu 0)).1).symm
          have hshift_c0 : G.Adj (zmodPAct p x (-k) (u 0)) (c 0) := by
            have h := (zmodPAct_adj x (-k) (u 0) (c 0)).mpr hu0_c0
            rwa [zmodPAct_fix x (hci_fix 0)] at h
          have hw1_eq_c0 : w₁ = c 0 :=
            hG.common_neighbor_unique hu0_ne_shift hu0_w1 hu0_shift_w1 hu0_c0 hshift_c0
          exact (Finset.mem_sdiff.mp hw₁).2
            (Finset.mem_union_left _ (hw1_eq_c0 ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))
        rw [hk0, zmodPAct_zero] at hw2_eq
        exact hw2_eq
      have himg_sub : W₀.image Δ ⊆ Finset.univ.erase (s i) := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨w, hw, rfl⟩
        exact hΔ_ne w hw
      have himg_card : (W₀.image Δ).card = (Finset.univ.erase (s i) : Finset (ZMod p)).card := by
        rw [Finset.card_image_of_injOn hΔ_inj, hW₀_card,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      have himg_eq : W₀.image Δ = Finset.univ.erase (s i) :=
        Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
      have hsum_eq : ∑ w ∈ W₀, Δ w = ∑ d ∈ Finset.univ.erase (s i), d := by
        rw [← himg_eq, Finset.sum_image hΔ_inj]
      rw [hsum_eq]
      have hadd := Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) (fun d : ZMod p => d) (Finset.mem_univ (s i))
      rw [zmodP_sum_eq_zero_of_odd hp_odd] at hadd
      linear_combination hadd
    -- Summing over `i : ZMod 5` telescopes the LHS to `0`, forcing `∑ s i = 0`!
    have hneg_sum : -(∑ i : ZMod 5, s i) = 0 := by
      calc
        -(∑ i : ZMod 5, s i) = ∑ i : ZMod 5, (-s i) := by rw [Finset.sum_neg_distrib]
        _ = ∑ i : ZMod 5, ∑ w ∈ W₀, (t (i + 2) w - t i w) := by
            refine Finset.sum_congr rfl fun i _ => (hsum_i i).symm
        _ = ∑ w ∈ W₀, ∑ i : ZMod 5, (t (i + 2) w - t i w) := Finset.sum_comm
        _ = ∑ w ∈ W₀, (0 : ZMod p) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_sub_distrib]
            have hshift : ∑ i : ZMod 5, t (i + 2) w = ∑ i : ZMod 5, t i w :=
              Fintype.sum_equiv (Equiv.addRight (2 : ZMod 5)) _ _ (fun _ => rfl)
            rw [hshift, sub_self]
        _ = 0 := Finset.sum_const_zero
    exact neg_eq_zero.mp hneg_sum
  refine ⟨hpart1, ?_⟩
  -- Part 2: construct the explicit graph isomorphism `disjointC5Graph p ≃g G.induce (U : Set V)`.
  have hu_ex : ∀ i : ZMod 5, ∃ v : V, v ∈ Ui i := fun i =>
    Finset.card_pos.mp (by rw [hUi_card i]; omega)
  let u : ZMod 5 → V := fun i => Classical.choose (hu_ex i)
  have hu : ∀ i : ZMod 5, u i ∈ Ui i := fun i => Classical.choose_spec (hu_ex i)
  obtain ⟨s, hs_equiv, hhol⟩ := hpart1 u hu
  -- Define the cumulative pentagram shift `cum : ZMod 5 → ZMod p`:
  -- `0 ↦ 0`, `1 ↦ s 0`, `2 ↦ s 0 + s 2`, `3 ↦ s 0 + s 2 + s 4`, `4 ↦ s 0 + s 2 + s 4 + s 1`.
  let cum : ZMod 5 → ZMod p := fun j =>
    if j = 0 then 0
    else if j = 1 then s 0
    else if j = 2 then s 0 + s 2
    else if j = 3 then s 0 + s 2 + s 4
    else s 0 + s 2 + s 4 + s 1
  have hcum_step : ∀ j : ZMod 5, cum (j + 1) = cum j + s (2 * j) := by
    intro j
    have hne10 : (1 : ZMod 5) ≠ 0 := by decide
    have hne20 : (2 : ZMod 5) ≠ 0 := by decide
    have hne21 : (2 : ZMod 5) ≠ 1 := by decide
    have hne30 : (3 : ZMod 5) ≠ 0 := by decide
    have hne31 : (3 : ZMod 5) ≠ 1 := by decide
    have hne32 : (3 : ZMod 5) ≠ 2 := by decide
    have hne40 : (4 : ZMod 5) ≠ 0 := by decide
    have hne41 : (4 : ZMod 5) ≠ 1 := by decide
    have hne42 : (4 : ZMod 5) ≠ 2 := by decide
    have hne43 : (4 : ZMod 5) ≠ 3 := by decide
    rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl
    · simp [cum, hne10]
    · have h11 : (1 : ZMod 5) + 1 = 2 := by decide
      have h21 : (2 : ZMod 5) * 1 = 2 := by decide
      rw [h11, h21]; simp [cum, hne10, hne20, hne21]
    · have h21 : (2 : ZMod 5) + 1 = 3 := by decide
      have h22 : (2 : ZMod 5) * 2 = 4 := by decide
      rw [h21, h22]; simp [cum, hne20, hne21, hne30, hne31, hne32]
    · have h31 : (3 : ZMod 5) + 1 = 4 := by decide
      have h23 : (2 : ZMod 5) * 3 = 1 := by decide
      rw [h31, h23]; simp [cum, hne30, hne31, hne32, hne40, hne41, hne42, hne43]
    · have h41 : (4 : ZMod 5) + 1 = 0 := by decide
      have h24 : (2 : ZMod 5) * 4 = 3 := by decide
      rw [h41, h24]
      simp only [cum, ↓reduceIte, hne40, hne41, hne42, hne43]
      have huniv5 : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
      have hsum5 : s 0 + s 2 + s 4 + s 1 + s 3 = ∑ i : ZMod 5, s i := by
        rw [huniv5]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          or_self, not_false_eq_true, Ne.symm hne10, Ne.symm hne20, Ne.symm hne30, Ne.symm hne40,
          Ne.symm hne21, Ne.symm hne31, Ne.symm hne41, Ne.symm hne32, Ne.symm hne42, Ne.symm hne43]
        abel
      rw [hsum5, hhol]
  let fVal : ZMod p × ZMod 5 → V := fun a => zmodPAct p x (a.1 + cum a.2) (u (2 * a.2))
  have hf_mem : ∀ a : ZMod p × ZMod 5, fVal a ∈ U := fun a =>
    Finset.mem_biUnion.mpr ⟨2 * a.2, Finset.mem_univ _, hUi_inv (2 * a.2) (a.1 + cum a.2) (hu (2 * a.2))⟩
  let f : ZMod p × ZMod 5 → (U : Set V) := fun a => ⟨fVal a, hf_mem a⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ heq
    have hval : zmodPAct p x (r₁ + cum j₁) (u (2 * j₁)) = zmodPAct p x (r₂ + cum j₂) (u (2 * j₂)) :=
      congrArg Subtype.val heq
    have hj_2 : 2 * j₁ = 2 * j₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hUi_disj (2 * j₁) (2 * j₂) hne)
        (hUi_inv (2 * j₁) (r₁ + cum j₁) (hu (2 * j₁)))
        (hval.symm ▸ hUi_inv (2 * j₂) (r₂ + cum j₂) (hu (2 * j₂)))
    have hj : j₁ = j₂ := by
      have h3 : (3 : ZMod 5) * (2 * j₁) = (3 : ZMod 5) * (2 * j₂) := congrArg ((3 : ZMod 5) * ·) hj_2
      have h32 : (3 : ZMod 5) * 2 = 1 := by decide
      simpa [← mul_assoc, h32] using h3
    subst hj
    have hr_add := hact_inj (Finset.mem_sdiff.mp (hu (2 * j₁))).2 hval
    have hr : r₁ = r₂ := add_right_cancel hr_add
    rw [hr]
  have hf_surj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
    let j : ZMod 5 := 3 * i
    have h2j : 2 * j = i := by
      simp only [j, ← mul_assoc, show (2 : ZMod 5) * 3 = 1 by decide, one_mul]
    obtain ⟨k, hk, _⟩ := hUi_orbit (2 * j) (hu (2 * j)) v (h2j ▸ hvi)
    refine ⟨(k - cum j, j), Subtype.ext ?_⟩
    simp only [f, fVal, sub_add_cancel, hk]
  let e : (ZMod p × ZMod 5) ≃ (U : Set V) := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have he_adj : ∀ a b : ZMod p × ZMod 5, G.Adj (fVal a) (fVal b) ↔ (disjointC5Graph p).Adj a b := by
    rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩
    constructor
    · intro hadj
      -- Since `fVal (r₁, j₁) ∈ Ui (2 * j₁)` and `fVal (r₂, j₂) ∈ Ui (2 * j₂)`,
      -- no edges exist unless `2 * j₂ = 2 * j₁ ± 2`, i.e., `j₂ = j₁ ± 1`.
      obtain ⟨d, hj2⟩ : ∃ d : ZMod 5, j₂ = j₁ + d := ⟨j₂ - j₁, by ring⟩
      have hmem1 : fVal (r₁, j₁) ∈ Ui (2 * j₁) := hUi_inv _ _ (hu _)
      have hmem2 : fVal (r₂, j₂) ∈ Ui (2 * j₂) := hUi_inv _ _ (hu _)
      rcases zmod5_cases d with rfl | rfl | rfl | rfl | rfl
      · have hj2_eq : j₂ = j₁ := by simpa using hj2
        rw [hj2_eq] at hadj hmem2
        exact (hUi_indep (2 * j₁) hmem1 hmem2 hadj).elim
      · have hj2_eq : j₂ = j₁ + 1 := hj2
        rw [hj2_eq] at hadj hmem2 ⊢
        refine ⟨?_, Or.inl rfl⟩
        -- Unique neighbor of `fVal (r₁, j₁)` in `Ui (2 * j₁ + 2)` is `fVal (r₁, j₁ + 1)`!
        obtain ⟨w, _, hw_uniq⟩ := hUi_match (2 * j₁) hmem1
        have h2add : 2 * (j₁ + 1) = 2 * j₁ + 2 := by ring
        have hmem2' : fVal (r₂, j₁ + 1) ∈ Ui (2 * j₁ + 2) := h2add ▸ hmem2
        have hmem1' : fVal (r₁, j₁ + 1) ∈ Ui (2 * j₁ + 2) := h2add ▸ hUi_inv _ _ (hu _)
        have hadj_step : G.Adj (fVal (r₁, j₁)) (fVal (r₁, j₁ + 1)) := by
          have h := hs_equiv (2 * j₁) (r₁ + cum j₁)
          have hsum : r₁ + cum j₁ + s (2 * j₁) = r₁ + cum (j₁ + 1) := by
            rw [hcum_step j₁]; ring
          rw [hsum, ← h2add] at h
          exact h
        have hfeq : fVal (r₂, j₁ + 1) = fVal (r₁, j₁ + 1) :=
          (hw_uniq _ ⟨hmem2', hadj⟩).trans (hw_uniq _ ⟨hmem1', hadj_step⟩).symm
        have hr := add_right_cancel (hact_inj (Finset.mem_sdiff.mp (hu (2 * (j₁ + 1)))).2 hfeq)
        exact hr.symm
      · have h2d : 2 * j₂ = 2 * j₁ - 1 := by
          rw [hj2, mul_add, show (2 : ZMod 5) * 2 = -1 by decide]
          ring
        have hadd : (2 * j₂) + 1 = 2 * j₁ := by linear_combination h2d
        exact (hUi_no_adj_next (2 * j₂) hmem2 (hadd ▸ hmem1) hadj.symm).elim
      · have h2d : 2 * j₂ = 2 * j₁ + 1 := by
          rw [hj2, mul_add, show (2 : ZMod 5) * 3 = 1 by decide]
        exact (hUi_no_adj_next (2 * j₁) hmem1 (h2d ▸ hmem2) hadj).elim
      · have hj2_eq : j₂ = j₁ - 1 := by
          rw [hj2, show (4 : ZMod 5) = -1 by decide]; ring
        have hj1_eq : j₁ = j₂ + 1 := by linear_combination -hj2_eq
        refine ⟨?_, Or.inr hj2_eq⟩
        obtain ⟨w, _, hw_uniq⟩ := hUi_match (2 * j₂) hmem2
        have h2add : 2 * (j₂ + 1) = 2 * j₂ + 2 := by ring
        have hmem1' : fVal (r₁, j₂ + 1) ∈ Ui (2 * j₂ + 2) := h2add ▸ (hj1_eq ▸ hmem1)
        have hmem2' : fVal (r₂, j₂ + 1) ∈ Ui (2 * j₂ + 2) := h2add ▸ hUi_inv _ _ (hu _)
        have hadj_step : G.Adj (fVal (r₂, j₂)) (fVal (r₂, j₂ + 1)) := by
          have h := hs_equiv (2 * j₂) (r₂ + cum j₂)
          have hsum : r₂ + cum j₂ + s (2 * j₂) = r₂ + cum (j₂ + 1) := by
            rw [hcum_step j₂]; ring
          rw [hsum, ← h2add] at h
          exact h
        have hfeq : fVal (r₁, j₂ + 1) = fVal (r₂, j₂ + 1) :=
          (hw_uniq _ ⟨hmem1', hj1_eq ▸ hadj.symm⟩).trans (hw_uniq _ ⟨hmem2', hadj_step⟩).symm
        exact add_right_cancel (hact_inj (Finset.mem_sdiff.mp (hu (2 * (j₂ + 1)))).2 hfeq)
    · rintro ⟨rfl, h | h⟩
      · subst h
        have h1 := hs_equiv (2 * j₁) (r₁ + cum j₁)
        have hsum : r₁ + cum j₁ + s (2 * j₁) = r₁ + cum (j₁ + 1) := by rw [hcum_step j₁]; ring
        have h2add : 2 * (j₁ + 1) = 2 * j₁ + 2 := by ring
        rw [hsum, ← h2add] at h1
        exact h1
      · have hj1 : j₁ = j₂ + 1 := by linear_combination -h
        rw [hj1]
        have h1 := hs_equiv (2 * j₂) (r₁ + cum j₂)
        have hsum : r₁ + cum j₂ + s (2 * j₂) = r₁ + cum (j₂ + 1) := by rw [hcum_step j₂]; ring
        have h2add : 2 * (j₂ + 1) = 2 * j₂ + 2 := by ring
        rw [hsum, ← h2add] at h1
        exact h1.symm
  exact ⟨⟨e, fun {a b} => he_adj a b⟩⟩

/-- **Prime Corollary of the Holonomy-Zero Theorem**: for any odd prime `p`, any girth-5 Moore
graph `G` of degree `p + 2`, and any automorphism `x` with `x ^ p = 1` and `Fix(x) ≅ C₅`,
freeness off `Fix(x)` is automatic, the pentagram holonomy vanishes (`σ = 0`), and `G[U] ≅ p C₅`. -/
theorem holonomy_zero_fix_c5 {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hG : IsMooreGraph G (p + 2)) (x : Aut G) (hxp : x ^ p = 1)
    (c : ZMod 5 ↪ V)
    (hc_fix : ∀ v : V, x v = v ↔ v ∈ Set.range c)
    (hc_adj : ∀ i j : ZMod 5, G.Adj (c i) (c j) ↔ j = i + 1 ∨ j = i - 1) :
    let F : Finset V := Finset.univ.image c
    let U : Finset V := Finset.univ.biUnion (fun i : ZMod 5 => G.neighborFinset (c i) \ F)
    (∀ (u : ZMod 5 → V), (∀ i : ZMod 5, u i ∈ G.neighborFinset (c i) \ F) →
      ∃ s : ZMod 5 → ZMod p,
        (∀ i : ZMod 5, ∀ t : ZMod p,
          G.Adj (zmodPAct p x t (u i)) (zmodPAct p x (t + s i) (u (i + 2)))) ∧
        ∑ i : ZMod 5, s i = 0) ∧
    Nonempty (disjointC5Graph p ≃g G.induce (U : Set V)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have : NeZero p := ⟨by omega⟩
  have hfree : ∀ v : V, x v ≠ v → ∀ k : ZMod p, zmodPAct p x k v = v → k = 0 := by
    intro v hv k hk
    by_contra hk_ne
    have hmul : ∀ n : ℕ, zmodPAct p x ((n : ZMod p) * k) v = v := by
      intro n
      induction n with
      | zero => simp [zmodPAct_zero]
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, zmodPAct_add x hxp, hk, ih]
    have hinv : ((k⁻¹.val : ℕ) : ZMod p) * k = 1 := by
      rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hk_ne]
    have h1 := hmul k⁻¹.val
    rw [hinv] at h1
    have hv1 : zmodPAct p x 1 v = x v := by
      simp only [zmodPAct, ZMod.val_one]
      simp
    exact hv (hv1 ▸ h1)
  exact holonomy_zero_fix_c5_odd hp_odd hp3 hG x hxp hfree c hc_fix hc_adj

end HolonomyZero

end Graphs.Moore57
