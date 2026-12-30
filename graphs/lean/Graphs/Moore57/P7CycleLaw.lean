import Graphs.Moore57.Basic

/-!
# Cycle-Orbit Laws for Order-7 Automorphisms

This module formalizes the three cycle-orbit laws for an order-7 automorphism `x` (`x^7 = 1`)
of a girth-5 Moore graph `G` (in particular, Moore-57):

1. **Law 1** (`p7_law1_fixNbhd_at_most_one_in_orbit`): every vertex `u ∈ N(Fix(x)) \ Fix(x)` has
   at most `1` neighbor in any `x`-orbit.
2. **Law 2** (`p7_law2_cycle_orbit_shift_diff`, `p7_law2_cycle_orbit_le_two`,
   `p7_law2_cycle_orbit_unique_two_edge`): every 7-cycle orbit of step `±k` (`k ∈ (ZMod 7)ˣ`) has
   at most `2` edges to any other orbit, any pair of edges to another orbit has shift difference
   `±3k (mod 7)`, and there is a unique other orbit with `2` edges.
3. **Law 3** (`p7_law3_two_edge_same_step_class`): no two 7-cycle orbits of distinct step classes
   `{±k₁} ≠ {±k₂}` have a 2-edge between them.
-/

namespace Graphs.Moore57

section P7CycleLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma zmod7_cases (m : ZMod 7) :
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by
  revert m; decide

/-- Action of `ZMod 7` on vertices via an automorphism `x` (intended when `x ^ 7 = 1`). -/
def zmod7Act {G : SimpleGraph V} (x : Aut G) (k : ZMod 7) (v : V) : V :=
  (x ^ k.val) v

/-- The `x`-orbit of a vertex `v` under an order-7 automorphism `x`. -/
def orbit7 {G : SimpleGraph V} (x : Aut G) (v : V) : Finset V :=
  Finset.univ.image (fun k : ZMod 7 => zmod7Act x k v)

omit [Fintype V] [DecidableEq V] in
lemma zmod7Act_zero {G : SimpleGraph V} (x : Aut G) (v : V) : zmod7Act x 0 v = v := by
  simp [zmod7Act]

omit [Fintype V] [DecidableEq V] in
lemma zmod7Act_one {G : SimpleGraph V} (x : Aut G) (v : V) : zmod7Act x 1 v = x v := by
  simp [zmod7Act, ZMod.val_one]

omit [Fintype V] [DecidableEq V] in
lemma pow_mod_seven {G : SimpleGraph V} (x : Aut G) (hx7 : x ^ 7 = 1) (n : ℕ) :
    x ^ (n % 7) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 7]
  rw [pow_add, pow_mul, hx7, one_pow, one_mul]

omit [Fintype V] [DecidableEq V] in
lemma zmod7Act_add {G : SimpleGraph V} (x : Aut G) (hx7 : x ^ 7 = 1)
    (a b : ZMod 7) (v : V) :
    zmod7Act x (a + b) v = zmod7Act x a (zmod7Act x b v) := by
  simp only [zmod7Act, ZMod.val_add]
  rw [pow_mod_seven x hx7 (a.val + b.val), pow_add]
  rfl

omit [Fintype V] [DecidableEq V] in
lemma zmod7Act_adj {G : SimpleGraph V} (x : Aut G) (k : ZMod 7) (u v : V) :
    G.Adj (zmod7Act x k u) (zmod7Act x k v) ↔ G.Adj u v :=
  (x ^ k.val).map_rel_iff

omit [Fintype V] [DecidableEq V] in
lemma zmod7Act_fix {G : SimpleGraph V} (x : Aut G) {z : V} (hz : x z = z) (k : ZMod 7) :
    zmod7Act x k z = z := by
  simp only [zmod7Act]
  induction k.val with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change x ((x ^ n) z) = z
    rw [ih, hz]

omit [Fintype V] [DecidableEq V] in
lemma zmod7Act_eq_self_imp_fix {G : SimpleGraph V} (x : Aut G) (hx7 : x ^ 7 = 1)
    {k : ZMod 7} (hk : k ≠ 0) {v : V} (hv : zmod7Act x k v = v) : x v = v := by
  have hmul : ∀ n : ℕ, zmod7Act x ((n : ZMod 7) * k) v = v := by
    intro n
    induction n with
    | zero => simp [zmod7Act_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, zmod7Act_add x hx7, hv, ih]
  have hinv : ((k⁻¹.val : ℕ) : ZMod 7) * k = 1 := by
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hk]
  have h1 := hmul k⁻¹.val
  rw [hinv, zmod7Act_one] at h1
  exact h1

omit [Fintype V] [DecidableEq V] in
lemma zmod7Act_inj_of_not_fix {G : SimpleGraph V} (x : Aut G) (hx7 : x ^ 7 = 1)
    {v : V} (hv : x v ≠ v) : Function.Injective (fun k : ZMod 7 => zmod7Act x k v) := by
  intro a b hab
  by_contra hne
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hfix_ba : zmod7Act x (b - a) v = v := by
    have h1 := congrArg (zmod7Act x (-a)) hab
    rw [← zmod7Act_add x hx7, ← zmod7Act_add x hx7, neg_add_cancel, zmod7Act_zero] at h1
    rw [sub_eq_neg_add]
    exact h1.symm
  exact hv (zmod7Act_eq_self_imp_fix x hx7 hba hfix_ba)

omit [Fintype V] in
lemma mem_orbit7_self {G : SimpleGraph V} (x : Aut G) (v : V) : v ∈ orbit7 x v :=
  Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, zmod7Act_zero x v⟩

omit [Fintype V] in
lemma orbit7_eq_of_mem {G : SimpleGraph V} (x : Aut G) (hx7 : x ^ 7 = 1)
    {u v : V} (hu : u ∈ orbit7 x v) : orbit7 x u = orbit7 x v := by
  rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
  ext w
  simp only [orbit7, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a + k, zmod7Act_add x hx7 a k v⟩
  · rintro ⟨b, rfl⟩
    refine ⟨b - k, ?_⟩
    rw [← zmod7Act_add x hx7, sub_add_cancel]

omit [Fintype V] in
lemma zmod7Act_mem_orbit7 {G : SimpleGraph V} (x : Aut G) (hx7 : x ^ 7 = 1)
    {u v : V} (hu : u ∈ orbit7 x v) (k : ZMod 7) : zmod7Act x k u ∈ orbit7 x v := by
  rw [← orbit7_eq_of_mem x hx7 hu]
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩

/-- **Law 1 (`p = 7`)**: every vertex `u ∈ N(Fix(x)) \ Fix(x)` has at most `1` neighbor in any
`x`-orbit. -/
theorem p7_law1_fixNbhd_at_most_one_in_orbit {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : IsMooreGraph G d) (x : Aut G) (hx7 : x ^ 7 = 1)
    {u z : V} (hu_not_fix : x u ≠ u) (hz_fix : x z = z) (hzu : G.Adj z u) (w : V) :
    (G.neighborFinset u ∩ orbit7 x w).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro v₁ hv₁ v₂ hv₂
  by_contra hne
  have huv1 : G.Adj u v₁ := (SimpleGraph.mem_neighborFinset G u v₁).mp (Finset.mem_inter.mp hv₁).1
  have huv2 : G.Adj u v₂ := (SimpleGraph.mem_neighborFinset G u v₂).mp (Finset.mem_inter.mp hv₂).1
  have hv2_mem : v₂ ∈ orbit7 x v₁ := by
    rw [orbit7_eq_of_mem x hx7 (Finset.mem_inter.mp hv₁).2]
    exact (Finset.mem_inter.mp hv₂).2
  rcases Finset.mem_image.mp hv2_mem with ⟨k, _, rfl⟩
  have hk_ne : k ≠ 0 := by
    intro hk0; apply hne; rw [hk0, zmod7Act_zero]
  have hshift_u : G.Adj (zmod7Act x (-k) u) v₁ := by
    have h1 := (zmod7Act_adj x (-k) u (zmod7Act x k v₁)).mpr huv2
    rwa [← zmod7Act_add x hx7, neg_add_cancel, zmod7Act_zero] at h1
  have hshift_z : G.Adj (zmod7Act x (-k) u) z := by
    have h1 := (zmod7Act_adj x (-k) u z).mpr hzu.symm
    rwa [zmod7Act_fix x hz_fix] at h1
  have hu_ne_shift : u ≠ zmod7Act x (-k) u := by
    intro heq
    have hneg_ne : (-k : ZMod 7) ≠ 0 := neg_ne_zero.mpr hk_ne
    exact hu_not_fix (zmod7Act_eq_self_imp_fix x hx7 hneg_ne heq.symm)
  have hv1_eq_z : v₁ = z := hG.common_neighbor_unique hu_ne_shift huv1 hshift_u hzu.symm hshift_z
  apply hne
  rw [hv1_eq_z, zmod7Act_fix x hz_fix]

omit [Fintype V] [DecidableEq V] in
/-- In a 7-cycle orbit of step `k ≠ 0`, `w` is not fixed by `x`. -/
lemma p7_cycle_not_fix {G : SimpleGraph V} (x : Aut G)
    {w : V} {k : ZMod 7} (hadj : G.Adj w (zmod7Act x k w)) : x w ≠ w := by
  intro hfix
  rw [zmod7Act_fix x hfix] at hadj
  exact G.loopless.irrefl w hadj

/-- **Law 2a (`p = 7`)**: if a 7-cycle orbit vertex `w` (`G.Adj w (x^k w)`, `k ≠ 0`) has two
distinct neighbors `x^a v` and `x^b v` in another orbit (`v ∉ orbit7 x w`), then the shift
difference satisfies `b - a = 3 * k` or `b - a = -(3 * k)`. -/
theorem p7_law2_cycle_orbit_shift_diff {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : IsMooreGraph G d) (x : Aut G) (hx7 : x ^ 7 = 1)
    {w v : V} {k a b : ZMod 7} (hk : k ≠ 0) (hcycle : G.Adj w (zmod7Act x k w))
    (hv_out : v ∉ orbit7 x w)
    (ha : G.Adj w (zmod7Act x a v)) (hb : G.Adj w (zmod7Act x b v))
    (hne : zmod7Act x a v ≠ zmod7Act x b v) :
    b - a = 3 * k ∨ b - a = -(3 * k) := by
  have hw_not_fix : x w ≠ w := p7_cycle_not_fix x hcycle
  let s : ZMod 7 := b - a
  have hs_ne : s ≠ 0 := by
    intro hs0
    apply hne
    have hab : b = a := sub_eq_zero.mp hs0
    rw [hab]
  let v' : V := zmod7Act x a v
  have hv'_out : v' ∉ orbit7 x w := by
    intro hmem
    apply hv_out
    have h1 := zmod7Act_mem_orbit7 x hx7 hmem (-a)
    rwa [← zmod7Act_add x hx7, neg_add_cancel, zmod7Act_zero] at h1
  have hv'_b : zmod7Act x s v' = zmod7Act x b v := by
    simp only [v', s, ← zmod7Act_add x hx7, sub_add_cancel]
  have hshift_w : G.Adj (zmod7Act x (-s) w) v' := by
    have h1 := (zmod7Act_adj x (-s) w (zmod7Act x s v')).mpr (hv'_b.symm ▸ hb)
    rwa [← zmod7Act_add x hx7, neg_add_cancel, zmod7Act_zero] at h1
  have hcycle_neg : G.Adj w (zmod7Act x (-k) w) := by
    have h1 := (zmod7Act_adj x (-k) w (zmod7Act x k w)).mpr hcycle
    rw [← zmod7Act_add x hx7, neg_add_cancel, zmod7Act_zero] at h1
    exact h1.symm
  obtain ⟨m, hs_eq⟩ : ∃ m : ZMod 7, s = m * k :=
    ⟨s * k⁻¹, by simp [mul_assoc, inv_mul_cancel₀ hk]⟩
  rcases zmod7_cases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; apply hs_ne; simp [hs_eq]
  · exfalso
    have hs1 : s = k := by simpa using hs_eq
    rw [hs1] at hshift_w
    exact hG.triangle_free w v' (zmod7Act x (-k) w) ha hshift_w.symm hcycle_neg
  · exfalso
    have hs2 : s = 2 * k := by simpa using hs_eq
    rw [hs2] at hshift_w
    have hw_ne : w ≠ zmod7Act x (-(2 * k)) w := by
      intro heq
      have hne0 : (-(2 * k) : ZMod 7) ≠ 0 := by
        intro h0
        have h2 : (2 : ZMod 7) * k = 0 := neg_eq_zero.mp h0
        have h2ne : (2 : ZMod 7) ≠ 0 := by decide
        exact hk ((mul_eq_zero.mp h2).resolve_left h2ne)
      exact hw_not_fix (zmod7Act_eq_self_imp_fix x hx7 hne0 heq.symm)
    have hcn2 : G.Adj (zmod7Act x (-(2 * k)) w) (zmod7Act x (-k) w) := by
      have h1 := (zmod7Act_adj x (-(2 * k)) w (zmod7Act x k w)).mpr hcycle
      have hadd : -(2 * k) + k = -k := by ring
      rwa [← zmod7Act_add x hx7, hadd] at h1
    have hv'_eq : v' = zmod7Act x (-k) w :=
      hG.common_neighbor_unique hw_ne ha hshift_w hcycle_neg hcn2
    exact hv'_out (hv'_eq ▸ Finset.mem_image.mpr ⟨-k, Finset.mem_univ _, rfl⟩)
  · left; simpa [s] using hs_eq
  · right
    have h4 : (4 : ZMod 7) = -3 := by decide
    change s = -(3 * k)
    rw [hs_eq, show (4 : ZMod 7) * k = -(3 * k) by rw [h4]; ring]
  · exfalso
    have hs5 : s = -(2 * k) := by
      have h5 : (5 : ZMod 7) = -2 := by decide
      rw [hs_eq, show (5 : ZMod 7) * k = -(2 * k) by rw [h5]; ring]
    rw [hs5, neg_neg] at hshift_w
    have hw_ne : w ≠ zmod7Act x (2 * k) w := by
      intro heq
      have hne0 : (2 * k : ZMod 7) ≠ 0 := by
        intro h0
        have h2ne : (2 : ZMod 7) ≠ 0 := by decide
        exact hk ((mul_eq_zero.mp h0).resolve_left h2ne)
      exact hw_not_fix (zmod7Act_eq_self_imp_fix x hx7 hne0 heq.symm)
    have hcn2 : G.Adj (zmod7Act x (2 * k) w) (zmod7Act x k w) := by
      have h1 := (zmod7Act_adj x (2 * k) w (zmod7Act x (-k) w)).mpr hcycle_neg
      have hadd : 2 * k + (-k) = k := by ring
      rwa [← zmod7Act_add x hx7, hadd] at h1
    have hv'_eq : v' = zmod7Act x k w :=
      hG.common_neighbor_unique hw_ne ha hshift_w hcycle hcn2
    exact hv'_out (hv'_eq ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  · exfalso
    have hs6 : s = -k := by
      have h6 : (6 : ZMod 7) = -1 := by decide
      rw [hs_eq, show (6 : ZMod 7) * k = -k by rw [h6]; ring]
    rw [hs6, neg_neg] at hshift_w
    exact hG.triangle_free w v' (zmod7Act x k w) ha hshift_w.symm hcycle

/-- **Law 2b (`p = 7`)**: a 7-cycle orbit vertex `w` has at most `2` neighbors in any other
`x`-orbit. -/
theorem p7_law2_cycle_orbit_le_two {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : IsMooreGraph G d) (x : Aut G) (hx7 : x ^ 7 = 1)
    {w v : V} {k : ZMod 7} (hk : k ≠ 0) (hcycle : G.Adj w (zmod7Act x k w))
    (hv_out : v ∉ orbit7 x w) :
    (G.neighborFinset w ∩ orbit7 x v).card ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ (G.neighborFinset w ∩ orbit7 x v).card := by omega
  obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset w ∩ orbit7 x v).card)
  have hrest_pos : 0 < ((G.neighborFinset w ∩ orbit7 x v).erase u₁ |>.erase u₂).card := by
    have h2mem : u₂ ∈ (G.neighborFinset w ∩ orbit7 x v).erase u₁ :=
      Finset.mem_erase.mpr ⟨h12.symm, hu₂⟩
    rw [Finset.card_erase_of_mem h2mem, Finset.card_erase_of_mem hu₁]
    omega
  obtain ⟨u₃, hu₃_er⟩ := Finset.card_pos.mp hrest_pos
  have h32 : u₃ ≠ u₂ := (Finset.mem_erase.mp hu₃_er).1
  have hu₃_er1 := Finset.mem_of_mem_erase hu₃_er
  have h31 : u₃ ≠ u₁ := (Finset.mem_erase.mp hu₃_er1).1
  have hu₃ := Finset.mem_of_mem_erase hu₃_er1
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hu₁).2 with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hu₂).2 with ⟨b, _, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hu₃).2 with ⟨c, _, rfl⟩
  have ha : G.Adj w (zmod7Act x a v) := (SimpleGraph.mem_neighborFinset G w _).mp (Finset.mem_inter.mp hu₁).1
  have hb : G.Adj w (zmod7Act x b v) := (SimpleGraph.mem_neighborFinset G w _).mp (Finset.mem_inter.mp hu₂).1
  have hc : G.Adj w (zmod7Act x c v) := (SimpleGraph.mem_neighborFinset G w _).mp (Finset.mem_inter.mp hu₃).1
  have hab := p7_law2_cycle_orbit_shift_diff hG x hx7 hk hcycle hv_out ha hb h12
  have hac := p7_law2_cycle_orbit_shift_diff hG x hx7 hk hcycle hv_out ha hc h31.symm
  have hbc := p7_law2_cycle_orbit_shift_diff hG x hx7 hk hcycle hv_out hb hc h32.symm
  have h1ne : (1 : ZMod 7) ≠ 0 := by decide
  have h6eq : (6 : ZMod 7) = -1 := by decide
  rcases hab with h1 | h1 <;> rcases hac with h2 | h2
  · apply h32
    have hcb : c = b := by
      have : c - b = 0 := by linear_combination h2 - h1
      exact sub_eq_zero.mp this
    rw [hcb]
  · have hcb : c - b = k := by
      have hsub : c - b = -(6 * k) := by linear_combination h2 - h1
      rw [hsub, show -(6 * k) = k by rw [h6eq]; ring]
    rcases hbc with h3 | h3
    · have h2k : (2 : ZMod 7) * k = 0 := by linear_combination hcb - h3
      exact hk ((mul_eq_zero.mp h2k).resolve_left (by decide))
    · have h4k : (4 : ZMod 7) * k = 0 := by linear_combination h3 - hcb
      exact hk ((mul_eq_zero.mp h4k).resolve_left (by decide))
  · have hcb : c - b = -k := by
      have hsub : c - b = 6 * k := by linear_combination h2 - h1
      rw [hsub, show 6 * k = -k by rw [h6eq]; ring]
    rcases hbc with h3 | h3
    · have h4k : (4 : ZMod 7) * k = 0 := by linear_combination hcb - h3
      exact hk ((mul_eq_zero.mp h4k).resolve_left (by decide))
    · have h2k : (2 : ZMod 7) * k = 0 := by linear_combination h3 - hcb
      exact hk ((mul_eq_zero.mp h2k).resolve_left (by decide))
  · apply h32
    have hcb : c = b := by
      have : c - b = 0 := by linear_combination h2 - h1
      exact sub_eq_zero.mp this
    rw [hcb]

/-- **Law 2c (`p = 7`)**: for every 7-cycle orbit vertex `w` (`G.Adj w (x^k w)`, `k ≠ 0`), there
exists a unique other `x`-orbit `O'` (`∃ v ∉ orbit7 x w, O' = orbit7 x v`) in which `w` has
exactly `2` neighbors. -/
theorem p7_law2_cycle_orbit_unique_two_edge {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : IsMooreGraph G d) (x : Aut G) (hx7 : x ^ 7 = 1)
    {w : V} {k : ZMod 7} (hk : k ≠ 0) (hcycle : G.Adj w (zmod7Act x k w)) :
    ∃! O' : Finset V, (∃ v : V, v ∉ orbit7 x w ∧ O' = orbit7 x v) ∧
      (G.neighborFinset w ∩ O').card = 2 := by
  have hw_not_fix : x w ≠ w := p7_cycle_not_fix x hcycle
  have hcycle_neg : G.Adj w (zmod7Act x (-k) w) := by
    have h1 := (zmod7Act_adj x (-k) w (zmod7Act x k w)).mpr hcycle
    rw [← zmod7Act_add x hx7, neg_add_cancel, zmod7Act_zero] at h1
    exact h1.symm
  have h3k_ne : (3 : ZMod 7) * k ≠ 0 := mul_ne_zero (by decide) hk
  have hw_ne_3k : w ≠ zmod7Act x (3 * k) w := fun h =>
    hw_not_fix (zmod7Act_eq_self_imp_fix x hx7 h3k_ne h.symm)
  -- Helper: `w` is not adjacent to `x^{2k} w` (triangle-free) or `x^{3k} w` (no 4-cycles).
  have hnot_2k : ¬ G.Adj w (zmod7Act x (2 * k) w) := by
    intro h2
    have hk_2k : G.Adj (zmod7Act x k w) (zmod7Act x (2 * k) w) := by
      have h1 := (zmod7Act_adj x k w (zmod7Act x k w)).mpr hcycle
      rwa [← zmod7Act_add x hx7, show k + k = 2 * k by ring] at h1
    exact hG.triangle_free w (zmod7Act x k w) (zmod7Act x (2 * k) w) hcycle hk_2k h2
  have hnot_3k : ¬ G.Adj w (zmod7Act x (3 * k) w) := by
    intro h3
    have hw_ne_2k : w ≠ zmod7Act x (2 * k) w := fun h =>
      hw_not_fix (zmod7Act_eq_self_imp_fix x hx7 (mul_ne_zero (by decide) hk) h.symm)
    have h2k_k : G.Adj (zmod7Act x (2 * k) w) (zmod7Act x k w) := by
      have h1 := (zmod7Act_adj x k w (zmod7Act x k w)).mpr hcycle
      rw [← zmod7Act_add x hx7, show k + k = 2 * k by ring] at h1
      exact h1.symm
    have h2k_3k : G.Adj (zmod7Act x (2 * k) w) (zmod7Act x (3 * k) w) := by
      have h1 := (zmod7Act_adj x (2 * k) w (zmod7Act x k w)).mpr hcycle
      rwa [← zmod7Act_add x hx7, show 2 * k + k = 3 * k by ring] at h1
    have heq : zmod7Act x k w = zmod7Act x (3 * k) w :=
      hG.common_neighbor_unique hw_ne_2k hcycle h2k_k h3 h2k_3k
    have hk_eq := zmod7Act_inj_of_not_fix x hx7 hw_not_fix heq
    have h2k0 : (2 : ZMod 7) * k = 0 := by linear_combination -hk_eq
    exact hk ((mul_eq_zero.mp h2k0).resolve_left (by decide))
  obtain ⟨v₀, ⟨hwv₀, h3wv₀⟩, hv₀_uniq⟩ := hG.unique_common_neighbor w (zmod7Act x (3 * k) w) hw_ne_3k hnot_3k
  have hv₀_out : v₀ ∉ orbit7 x w := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨s, _, rfl⟩
    obtain ⟨m, hs_eq⟩ : ∃ m : ZMod 7, s = m * k :=
      ⟨s * k⁻¹, by simp [mul_assoc, inv_mul_cancel₀ hk]⟩
    rw [hs_eq] at hwv₀ h3wv₀
    rcases zmod7_cases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [zero_mul, zmod7Act_zero] at hwv₀
      exact G.loopless.irrefl w hwv₀
    · simp only [one_mul] at h3wv₀
      have h1 := (zmod7Act_adj x (-k) (zmod7Act x (3 * k) w) (zmod7Act x k w)).mpr h3wv₀
      rw [← zmod7Act_add x hx7, ← zmod7Act_add x hx7, neg_add_cancel, zmod7Act_zero,
        show -k + 3 * k = 2 * k by ring] at h1
      exact hnot_2k h1.symm
    · exact hnot_2k hwv₀
    · exact G.loopless.irrefl (zmod7Act x (3 * k) w) h3wv₀
    · have h1 := (zmod7Act_adj x (3 * k) w (zmod7Act x (4 * k) w)).mpr hwv₀
      rw [← zmod7Act_add x hx7, show 3 * k + 4 * k = (7 : ZMod 7) * k by ring,
        show (7 : ZMod 7) = 0 by decide, zero_mul, zmod7Act_zero] at h1
      exact hnot_3k h1.symm
    · have h1 := (zmod7Act_adj x (2 * k) w (zmod7Act x (5 * k) w)).mpr hwv₀
      rw [← zmod7Act_add x hx7, show 2 * k + 5 * k = (7 : ZMod 7) * k by ring,
        show (7 : ZMod 7) = 0 by decide, zero_mul, zmod7Act_zero] at h1
      exact hnot_2k h1.symm
    · have h1 := (zmod7Act_adj x (-(3 * k)) (zmod7Act x (3 * k) w) (zmod7Act x (6 * k) w)).mpr h3wv₀
      rw [← zmod7Act_add x hx7, ← zmod7Act_add x hx7, neg_add_cancel, zmod7Act_zero,
        show -(3 * k) + 6 * k = 3 * k by ring] at h1
      exact hnot_3k h1
  have hv₀_not_fix : x v₀ ≠ v₀ := by
    intro hfix
    have hkwv₀ : G.Adj (zmod7Act x k w) v₀ := by
      have h1 := (zmod7Act_adj x k w v₀).mpr hwv₀
      rwa [zmod7Act_fix x hfix] at h1
    exact hG.triangle_free w (zmod7Act x k w) v₀ hcycle hkwv₀ hwv₀
  have hwv₀' : G.Adj w (zmod7Act x (-(3 * k)) v₀) := by
    have h1 := (zmod7Act_adj x (-(3 * k)) (zmod7Act x (3 * k) w) v₀).mpr h3wv₀
    rwa [← zmod7Act_add x hx7, neg_add_cancel, zmod7Act_zero] at h1
  have hv₀_ne_shift : v₀ ≠ zmod7Act x (-(3 * k)) v₀ := fun h =>
    hv₀_not_fix (zmod7Act_eq_self_imp_fix x hx7 (neg_ne_zero.mpr h3k_ne) h.symm)
  have hcard2 : (G.neighborFinset w ∩ orbit7 x v₀).card = 2 := by
    have hle := p7_law2_cycle_orbit_le_two hG x hx7 hk hcycle hv₀_out
    have hge : 2 ≤ (G.neighborFinset w ∩ orbit7 x v₀).card := by
      have hsub : ({v₀, zmod7Act x (-(3 * k)) v₀} : Finset V) ⊆ G.neighborFinset w ∩ orbit7 x v₀ := by
        intro u hu
        rcases Finset.mem_insert.mp hu with hu_eq | hu'
        · rw [hu_eq]
          exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w v₀).mpr hwv₀,
            mem_orbit7_self x v₀⟩
        · rw [Finset.mem_singleton.mp hu']
          exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w _).mpr hwv₀',
            Finset.mem_image.mpr ⟨-(3 * k), Finset.mem_univ _, rfl⟩⟩
      have hpair : ({v₀, zmod7Act x (-(3 * k)) v₀} : Finset V).card = 2 :=
        Finset.card_pair hv₀_ne_shift
      calc
        2 = ({v₀, zmod7Act x (-(3 * k)) v₀} : Finset V).card := hpair.symm
        _ ≤ (G.neighborFinset w ∩ orbit7 x v₀).card := Finset.card_le_card hsub
    omega
  refine ⟨orbit7 x v₀, ⟨⟨v₀, hv₀_out, rfl⟩, hcard2⟩, ?_⟩
  rintro O' ⟨⟨v, hv_out, rfl⟩, hO'_card⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset w ∩ orbit7 x v).card)
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hu₁).2 with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hu₂).2 with ⟨b, _, rfl⟩
  have ha : G.Adj w (zmod7Act x a v) := (SimpleGraph.mem_neighborFinset G w _).mp (Finset.mem_inter.mp hu₁).1
  have hb : G.Adj w (zmod7Act x b v) := (SimpleGraph.mem_neighborFinset G w _).mp (Finset.mem_inter.mp hu₂).1
  rcases p7_law2_cycle_orbit_shift_diff hG x hx7 hk hcycle hv_out ha hb h12 with hdiff | hdiff
  · have h3_adj : G.Adj (zmod7Act x (3 * k) w) (zmod7Act x b v) := by
      have h1 := (zmod7Act_adj x (3 * k) w (zmod7Act x a v)).mpr ha
      have hba : 3 * k + a = b := by linear_combination -hdiff
      rwa [← zmod7Act_add x hx7, hba] at h1
    have hbv₀ : zmod7Act x b v = v₀ := hv₀_uniq (zmod7Act x b v) ⟨hb, h3_adj⟩
    have hv₀_mem : v₀ ∈ orbit7 x v := hbv₀ ▸ Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
    exact (orbit7_eq_of_mem x hx7 hv₀_mem).symm
  · have h3_adj : G.Adj (zmod7Act x (3 * k) w) (zmod7Act x a v) := by
      have h1 := (zmod7Act_adj x (3 * k) w (zmod7Act x b v)).mpr hb
      have hab : 3 * k + b = a := by linear_combination hdiff
      rwa [← zmod7Act_add x hx7, hab] at h1
    have hav₀ : zmod7Act x a v = v₀ := hv₀_uniq (zmod7Act x a v) ⟨ha, h3_adj⟩
    have hv₀_mem : v₀ ∈ orbit7 x v := hav₀ ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    exact (orbit7_eq_of_mem x hx7 hv₀_mem).symm

/-- **Law 3 (`p = 7`)**: no two distinct 7-cycle orbits of distinct step classes (`k₁ ≠ ±k₂`)
have a 2-edge between them. -/
theorem p7_law3_two_edge_same_step_class {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : IsMooreGraph G d) (x : Aut G) (hx7 : x ^ 7 = 1)
    {w₁ w₂ : V} {k₁ k₂ : ZMod 7} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hcyc₁ : G.Adj w₁ (zmod7Act x k₁ w₁)) (hcyc₂ : G.Adj w₂ (zmod7Act x k₂ w₂))
    (hdiff_orb : w₂ ∉ orbit7 x w₁)
    (htwo : (G.neighborFinset w₁ ∩ orbit7 x w₂).card = 2) :
    k₁ = k₂ ∨ k₁ = -k₂ := by
  have hw1_not_fix : x w₁ ≠ w₁ := p7_cycle_not_fix x hcyc₁
  have hw1_out : w₁ ∉ orbit7 x w₂ := by
    intro hmem
    apply hdiff_orb
    rw [orbit7_eq_of_mem x hx7 hmem]
    exact mem_orbit7_self x w₂
  obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset w₁ ∩ orbit7 x w₂).card)
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hu₁).2 with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hu₂).2 with ⟨b, _, rfl⟩
  have ha1 : G.Adj w₁ (zmod7Act x a w₂) := (SimpleGraph.mem_neighborFinset G w₁ _).mp (Finset.mem_inter.mp hu₁).1
  have hb1 : G.Adj w₁ (zmod7Act x b w₂) := (SimpleGraph.mem_neighborFinset G w₁ _).mp (Finset.mem_inter.mp hu₂).1
  have hdiff1 := p7_law2_cycle_orbit_shift_diff hG x hx7 hk₁ hcyc₁ hdiff_orb ha1 hb1 h12
  have ha2 : G.Adj w₂ (zmod7Act x (-a) w₁) := by
    have h1 := (zmod7Act_adj x (-a) w₁ (zmod7Act x a w₂)).mpr ha1
    rw [← zmod7Act_add x hx7, neg_add_cancel, zmod7Act_zero] at h1
    exact h1.symm
  have hb2 : G.Adj w₂ (zmod7Act x (-b) w₁) := by
    have h1 := (zmod7Act_adj x (-b) w₁ (zmod7Act x b w₂)).mpr hb1
    rw [← zmod7Act_add x hx7, neg_add_cancel, zmod7Act_zero] at h1
    exact h1.symm
  have hab_ne : a ≠ b := fun h => h12 (by rw [h])
  have h12' : zmod7Act x (-a) w₁ ≠ zmod7Act x (-b) w₁ := fun h =>
    hab_ne (neg_inj.mp (zmod7Act_inj_of_not_fix x hx7 hw1_not_fix h))
  have hdiff2 := p7_law2_cycle_orbit_shift_diff hG x hx7 hk₂ hcyc₂ hw1_out ha2 hb2 h12'
  have h3_ne : (3 : ZMod 7) ≠ 0 := by decide
  rcases hdiff1 with h1 | h1 <;> rcases hdiff2 with h2 | h2
  · right
    have h3eq : (3 : ZMod 7) * (k₁ + k₂) = 0 := by linear_combination -(h1 + h2)
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h3eq).resolve_left h3_ne)
  · left
    have h3eq : (3 : ZMod 7) * (k₁ - k₂) = 0 := by linear_combination -(h1 + h2)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3eq).resolve_left h3_ne)
  · left
    have h3eq : (3 : ZMod 7) * (k₂ - k₁) = 0 := by linear_combination -(h1 + h2)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h3eq).resolve_left h3_ne)).symm
  · right
    have h3eq : (3 : ZMod 7) * (k₁ + k₂) = 0 := by linear_combination h1 + h2
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h3eq).resolve_left h3_ne)

end P7CycleLaw

end Graphs.Moore57
