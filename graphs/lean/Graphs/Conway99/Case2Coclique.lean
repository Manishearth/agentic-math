import Mathlib.Algebra.Order.Group.End
import Graphs.Conway99.Basic
import Graphs.Conway99.Involution

/-!
# Conway-99 `p = 3` Case 2: 3-Way Inclusion-Exclusion and Hoffman Coclique `C_22`

This module formalizes the exact orbit-quotient algebra, 3-way inclusion-exclusion theorem,
and Hoffman coclique `C_22` theorem for a Conway-99 graph `srg(99, 14, 1, 2)` admitting an
order-`3` automorphism `g ∈ Aut(G)` (`g ^ 3 = 1`) with `Fix(g) ≅ K_3 = {v₀, v₁, v₂}`.

All results are derived strictly from `IsConway99 G` and the order-`3` automorphism hypotheses
with zero extra axioms:

1. **Forced `a_1(g) = 6` and Case-2 Orbit Frame** (`case2_a1_eq_six`, `Case2Frame`,
   `exists_case2Frame`): counting the `231` triangles mod `3` forces `a_1(g) ≡ 6 (mod 9)`,
   which combined with `dvd_seven_of_order_three` (`7 ∣ a_1(g) - 6`) and `a_1(g) ≤ 60` forces
   `a_1(g) = 6` (`|T| = 2` triangle orbits `{12, 13}`, `|I| = 18` independent orbits `{14..31}`,
   and `3 × 4 = 12` neighborhood orbits `U_0 ⊔ U_1 ⊔ U_2`).
2. **Quotient-Matrix Identities** (`cardRowDeg`, `cardFix`, `cnSelf`, `existsUnique_t2`, `qSq`):
   row-degree, fixed-vertex common-neighbor, self-orbit common-neighbor, unique `Q = 2` partner
   `t_2(u) ∈ I` for every `u ∈ U`, and quadratic identity
   `∑ l, Q[i, l] * Q[l, j] + Q[i, j] + 3 * fixC(i, j) = 6` (`i ≠ j`).
3. **3-Way Inclusion-Exclusion on `W = T ∪ (I \ {14})`** (`|W| = 19`) for a `Q[0, 4] = 1`
   collision `t_2(0) = t_2(4) = 14`:
   - `|A| = |B| = |C| = 8`, `|A ∩ B| + 1_{w₀ = w₄} = 1`, `|A ∩ C| + Q[14, w₀] = 2`,
     `|B ∩ C| + Q[14, w₄] = 2`.
   - **Corollary 1 (`case2_k3_impossible`, `K_3` Theorem A):** `w₀ = w₄` (`c_3 = 1`) is impossible.
   - **Corollary 2 (`case2_w_partition_exact`):** `Q[14, w₀] = Q[14, w₄] = 0`,
     `N_{U_2}(14) = U_2 \ {w₀, w₄}`, `A ∩ B ∩ C = ∅`, `A ∪ B ∪ C = W`, and exact 6-way partition
     `W = Z[1] ⊔ AC[2] ⊔ BC[2] ⊔ A'[5] ⊔ B'[5] ⊔ C'[4]`.
4. **Corollary 3 (`biC_4` `Q = 1` Theorem B & Hoffman Coclique `C_22`):**
   - `case2_biC4_q1_impossible`: `Q[1, 5] = 0` and `Q[1, S] = Q[5, S] = 0`.
   - `case2_tBlock_disjoint_setS`: `T ∩ S = ∅`.
   - `case2_setS_independent`: `S` is an independent set in `Q`, non-adjacent to `{1, 5}`.
   - `case2_cardC22Rx`: exact linear degree equations `R_x + Q[x, 1] + Q[x, 5] = 3` on `U_2` and
     `= 4` on `{2, 3, 6, 7} ∪ (W \ S)`.
   - `case2_hoffman_coclique_C22`: `C_22 = {v₂} ∪ orb(1) ∪ orb(5) ∪ ⋃_{s ∈ S} orb(s)` is a
     `g`-invariant coclique of size `22` (the Hoffman bound `99 · 4 / (14 + 4)`) with every
     vertex in `V \ C_22` having exact degree `4` into `C_22`.
5. **Exact `107`-Case `parts5` Enumeration** (`card_case2Parts5Domain`,
   `case2_parts5_mem_domain`): every normalized collision places `(p₁₂, p₁₃, p₁₅, p₁₆, p₁₇)`
   in the canonical `107`-element capacity-checked domain.
-/

open scoped BigOperators
open SimpleGraph

namespace Graphs.Conway99

section Case2Coclique

section GPowerHelpers

variable {V : Type*} {G : SimpleGraph V}

/-! ### Section 1: Forced `a_1(g) = 6` and Case-2 Orbit Frame Construction -/

private lemma g_pow_three_apply {g : G ≃g G} (hg3 : g ^ 3 = 1) (v : V) :
    g (g (g v)) = v := by
  have := congrArg (fun φ : G ≃g G => φ v) hg3
  simpa [pow_succ'] using this

private lemma g_pow_add_fin3 {g : G ≃g G} (hg3 : g ^ 3 = 1) (r s : Fin 3) (v : V) :
    (g ^ r.val) ((g ^ s.val) v) = (g ^ (r + s).val) v := by
  have h : g ^ (r.val + s.val) = g ^ (r + s).val := by
    rw [Fin.val_add, ← Nat.div_add_mod (r.val + s.val) 3, pow_add, pow_mul, hg3, one_pow, one_mul]
    rw [Nat.div_add_mod]
  change (g ^ r.val * g ^ s.val) v = _
  rw [← pow_add, h]

private lemma g_pow_succ_fin3 {g : G ≃g G} (hg3 : g ^ 3 = 1) (s : Fin 3) (v : V) :
    g ((g ^ s.val) v) = (g ^ (s + 1).val) v := by
  have := g_pow_add_fin3 hg3 1 s v
  rwa [Fin.val_one, pow_one, add_comm] at this

private lemma g_pow_shift_adj_fin3 {g : G ≃g G} (hg3 : g ^ 3 = 1) (r s k : Fin 3) (x y : V) :
    G.Adj ((g ^ r.val) x) ((g ^ s.val) y) ↔
      G.Adj ((g ^ (r + k).val) x) ((g ^ (s + k).val) y) := by
  rw [← (g ^ k.val).map_rel_iff, g_pow_add_fin3 hg3, g_pow_add_fin3 hg3, add_comm k r, add_comm k s]

private lemma g_pow_eq_iterate {g : G ≃g G} (n : ℕ) (x : V) : (g ^ n) x = (g^[n]) x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Function.iterate_succ_apply']; exact congrArg g ih

end GPowerHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma sum_inter_comm (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  simp_rw [Finset.card_eq_sum_ones]
  have hL : ∑ a ∈ A, ∑ _b ∈ G.neighborFinset a ∩ B, (1 : ℕ) =
      ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter]; congr 1; ext b; simp [SimpleGraph.mem_neighborFinset, and_comm]
  have hR : ∑ b ∈ B, ∑ _a ∈ G.neighborFinset b ∩ A, (1 : ℕ) =
      ∑ b ∈ B, ∑ a ∈ A, if G.Adj a b then 1 else 0 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_filter]; congr 1; ext a
    simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
  rw [hL, hR, Finset.sum_comm]

/-- Free order-`3` orbit decomposition of a `g`-invariant finite set. -/
private lemma exists_order3_orbits {α : Type*} [DecidableEq α]
    (f : α → α) : ∀ (k : ℕ) (s : Finset α), s.card = 3 * k →
    (∀ a ∈ s, f a ∈ s) → (∀ a ∈ s, f (f (f a)) = a) → (∀ a ∈ s, f a ≠ a) →
    ∃ r : Fin k → α, (∀ i, r i ∈ s) ∧
      ∀ i j : Fin k, ∀ u v : Fin 3,
        (f^[u.val]) (r i) = (f^[v.val]) (r j) → i = j ∧ u = v
  | 0, _, _, _, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k + 1, s, hcard, hm, h3, hn => by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hfa : f a ∈ s := hm a ha
    have hffa : f (f a) ∈ s := hm _ hfa
    have ha_ne1 : a ≠ f a := (hn a ha).symm
    have hfa_ne2 : f a ≠ f (f a) := (hn _ hfa).symm
    have ha_ne2 : a ≠ f (f a) := fun h => hn a ha (by
      have := congrArg f h; rw [h3 a ha] at this; exact this)
    let orb : Finset α := {a, f a, f (f a)}
    have horb_sub : orb ⊆ s := by
      intro x hx; simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have horb_card : orb.card = 3 := by
      dsimp only [orb]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hfa_ne2]
      · simp [ha_ne1, ha_ne2]
    let s' := s \ orb
    have hcard' : s'.card = 3 * k := by
      have h := Finset.card_sdiff_add_card_eq_card horb_sub
      dsimp only [s']; rw [horb_card] at h; omega
    have hm' : ∀ b ∈ s', f b ∈ s' := by
      intro b hb; rcases Finset.mem_sdiff.mp hb with ⟨hbs, hbno⟩
      refine Finset.mem_sdiff.mpr ⟨hm b hbs, fun hf => hbno ?_⟩
      simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hf ⊢
      have hfinj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y := fun x hx y hy hxy => by
        have := congrArg (fun z => f (f z)) hxy; rwa [h3 x hx, h3 y hy] at this
      rcases hf with h | h | h
      · exact Or.inr (Or.inr (hfinj b hbs _ hffa (h.trans (h3 a ha).symm)))
      · exact Or.inl (hfinj b hbs a ha h)
      · exact Or.inr (Or.inl (hfinj b hbs _ hfa h))
    obtain ⟨r', hr'm, hr'd⟩ := exists_order3_orbits f k s' hcard' hm'
      (fun b hb => h3 b (Finset.mem_sdiff.mp hb).1) (fun b hb => hn b (Finset.mem_sdiff.mp hb).1)
    have hit_in : ∀ b ∈ s', ∀ v : Fin 3, (f^[v.val]) b ∈ s' := by
      intro b hb v; fin_cases v
      · exact hb
      · exact hm' b hb
      · exact hm' _ (hm' b hb)
    have hait : ∀ u : Fin 3, (f^[u.val]) a ∈ orb := by
      intro u; fin_cases u <;> simp [orb]
    refine ⟨Fin.cons a r', fun i => Fin.cases ha (fun j => (Finset.mem_sdiff.mp (hr'm j)).1) i, ?_⟩
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro u v heq
    · refine ⟨rfl, ?_⟩
      fin_cases u <;> fin_cases v <;> simp_all
    · exact absurd (heq ▸ hait u) (Finset.mem_sdiff.mp (hit_in _ (hr'm j') v)).2
    · exact absurd (heq.symm ▸ hait v) (Finset.mem_sdiff.mp (hit_in _ (hr'm i') u)).2
    · obtain ⟨rfl, rfl⟩ := hr'd i' j' u v heq; exact ⟨rfl, rfl⟩

/-- If `f` acts freely of order `3` on a finite set `s`, then `3 ∣ s.card`. -/
private lemma three_dvd_card_of_order3_fpf {α : Type*} [DecidableEq α]
    (f : α → α) : ∀ (n : ℕ) (s : Finset α), s.card = n →
    (∀ a ∈ s, f a ∈ s) → (∀ a ∈ s, f (f (f a)) = a) → (∀ a ∈ s, f a ≠ a) →
    3 ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hcard hm h3 hn
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha⟩ := hs
      have hfa : f a ∈ s := hm a ha
      have hffa : f (f a) ∈ s := hm _ hfa
      have ha_ne1 : a ≠ f a := (hn a ha).symm
      have hfa_ne2 : f a ≠ f (f a) := (hn _ hfa).symm
      have ha_ne2 : a ≠ f (f a) := fun h => hn a ha (by
        have := congrArg f h; rw [h3 a ha] at this; exact this)
      let orb : Finset α := {a, f a, f (f a)}
      have horb_sub : orb ⊆ s := by
        intro x hx; simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have horb_card : orb.card = 3 := by
        dsimp only [orb]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hfa_ne2]
        · simp [ha_ne1, ha_ne2]
      let s' := s \ orb
      have hadd := Finset.card_sdiff_add_card_eq_card horb_sub
      have hcard' : s'.card = n - 3 := by dsimp only [s']; omega
      have hlt : n - 3 < n := by omega
      have hm' : ∀ b ∈ s', f b ∈ s' := by
        intro b hb; rcases Finset.mem_sdiff.mp hb with ⟨hbs, hbno⟩
        refine Finset.mem_sdiff.mpr ⟨hm b hbs, fun hf => hbno ?_⟩
        simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hf ⊢
        have hfinj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y := fun x hx y hy hxy => by
          have := congrArg (fun z => f (f z)) hxy; rwa [h3 x hx, h3 y hy] at this
        rcases hf with h | h | h
        · exact Or.inr (Or.inr (hfinj b hbs _ hffa (h.trans (h3 a ha).symm)))
        · exact Or.inl (hfinj b hbs a ha h)
        · exact Or.inr (Or.inl (hfinj b hbs _ hfa h))
      have hdvd := ih (n - 3) hlt s' hcard' hm'
        (fun b hb => h3 b (Finset.mem_sdiff.mp hb).1) (fun b hb => hn b (Finset.mem_sdiff.mp hb).1)
      rcases hdvd with ⟨q, hq⟩
      exact ⟨q + 1, by omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      rw [hs, Finset.card_empty] at hcard
      subst hcard; exact ⟨0, rfl⟩

/-- Any Conway-99 graph has exactly `231` triangles (`3`-cliques). -/
private lemma card_triangles_conway99 (hG : IsConway99 G) :
    let adjPairs : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun p => G.Adj p.1 p.2
    let triOf : V × V → Finset V := fun p =>
      if G.Adj p.1 p.2 then {p.1, p.2, triMate hG.srg p.1 p.2} else ∅
    let tris : Finset (Finset V) := adjPairs.image triOf
    tris.card = 231 ∧
      ∀ T ∈ tris, T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y := by
  intro adjPairs triOf tris
  have hadjPairs_card : adjPairs.card = 1386 := by
    have hsum : adjPairs.card = ∑ u : V, (G.neighborFinset u).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := adjPairs) (t := (Finset.univ : Finset V))
        (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp', hu⟩
        have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp').2
        exact (SimpleGraph.mem_neighborFinset G u p.2).mpr (hu ▸ hadj)
      · intro p₁ hp₁ p₂ hp₂ h2
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h2
      · intro v hv
        exact ⟨(u, v), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G u v).mp hv⟩,
           rfl⟩, rfl⟩
    rw [hsum, Finset.sum_congr rfl fun u _ => hG.srg.deg u, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, hG.card_eq]
  have htri_prop : ∀ T ∈ tris, T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y := by
    intro T hT
    obtain ⟨⟨a, b⟩, hab_m, rfl⟩ := Finset.mem_image.mp hT
    have hab : G.Adj a b := (Finset.mem_filter.mp hab_m).2
    set c := triMate hG.srg a b
    have hac : G.Adj a c := triMate_adj_left hG.srg hab
    have hbc : G.Adj b c := triMate_adj_right hG.srg hab
    have hab_ne : a ≠ b := G.ne_of_adj hab
    have hac_ne : a ≠ c := G.ne_of_adj hac
    have hbc_ne : b ≠ c := G.ne_of_adj hbc
    have hEq : triOf (a, b) = {a, b, c} := ite_eq_left hab
    rw [hEq]
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]), Finset.card_pair hbc_ne]
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hab
      · exact hac
      · exact hab.symm
      · exact (hxy rfl).elim
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact (hxy rfl).elim
  have hfib6 : ∀ T ∈ tris, (adjPairs.filter fun p => triOf p = T).card = 6 := by
    intro T hT
    obtain ⟨hT3, hTcl⟩ := htri_prop T hT
    have hEq : adjPairs.filter (fun p => triOf p = T) = (T ×ˢ T).filter fun p => p.1 ≠ p.2 := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, adjPairs, Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxy, hto⟩
        have hEq' : triOf (x, y) = {x, y, triMate hG.srg x y} := ite_eq_left hxy
        rw [hEq'] at hto
        have hx : x ∈ T := hto ▸ by simp
        have hy : y ∈ T := hto ▸ by simp
        exact ⟨⟨hx, hy⟩, G.ne_of_adj hxy⟩
      · rintro ⟨⟨hx, hy⟩, hxy_ne⟩
        have hxy : G.Adj x y := hTcl x hx y hy hxy_ne
        refine ⟨hxy, ?_⟩
        dsimp only [triOf]
        rw [ite_eq_left hxy]
        obtain ⟨z, hzT, hzx, hzy⟩ : ∃ z ∈ T, z ≠ x ∧ z ≠ y := by
          have hsub : ({x, y} : Finset V) ⊆ T := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          have hcard := Finset.card_sdiff_add_card_eq_card hsub
          rw [Finset.card_pair hxy_ne, hT3] at hcard
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (T \ {x, y}).card)
          rcases Finset.mem_sdiff.mp hz with ⟨hz1, hz2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz2
          exact ⟨z, hz1, hz2.1, hz2.2⟩
        have hmate : z = triMate hG.srg x y :=
          triMate_eq_of_adj hG.srg hxy (hTcl x hx z hzT hzx.symm) (hTcl y hy z hzT hzy.symm)
        have hsub : ({x, y, z} : Finset V) ⊆ T := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have hcard3 : ({x, y, z} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hxy_ne, hzx.symm]), Finset.card_pair hzy.symm]
        rw [← hmate]
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [hEq]
    have hdiag : (T ×ˢ T) \ T.image (fun a => (a, a)) = (T ×ˢ T).filter fun p => p.1 ≠ p.2 := by
      ext ⟨a, b⟩; simp [eq_comm]; tauto
    have hs := Finset.card_sdiff_add_card_eq_card (show T.image (fun a => (a, a)) ⊆ T ×ˢ T from
      fun p hp => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp; simp [ha])
    rw [hdiag, Finset.card_product,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hT3] at hs
    omega
  have hsum := Finset.card_eq_sum_card_fiberwise (s := adjPairs) (t := tris) (f := triOf)
    (fun p hp => Finset.mem_image_of_mem triOf hp)
  rw [Finset.sum_congr rfl hfib6, Finset.sum_const, smul_eq_mul, hadjPairs_card] at hsum
  exact ⟨by omega, htri_prop⟩

/-- If `f` is fixed by an order-`3` automorphism `g` of Conway-99, no neighbor of `f` is adjacent
to its `g`-image (by `λ = 1`). -/
private lemma no_adj_g_of_adj_fix (hG : IsConway99 G) {g : G ≃g G} (hg3 : g ^ 3 = 1)
    {f u : V} (hf : g f = f) (hfu : G.Adj f u) : ¬ G.Adj u (g u) := by
  intro hadj
  have hg3v := g_pow_three_apply hg3
  have hfgu : G.Adj f (g u) := hf ▸ g.map_rel_iff.mpr hfu
  have hggu_u : G.Adj (g (g u)) u := by
    have := g.map_rel_iff.mpr (g.map_rel_iff.mpr hadj); rwa [hg3v u] at this
  have hggu_gu : G.Adj (g (g u)) (g u) := (g.map_rel_iff.mpr hadj).symm
  have hf_in : f ∈ G.neighborFinset u ∩ G.neighborFinset (g u) :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hfu.symm,
      (SimpleGraph.mem_neighborFinset G _ _).mpr hfgu.symm⟩
  have hg2_in : g (g u) ∈ G.neighborFinset u ∩ G.neighborFinset (g u) :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hggu_u.symm,
      (SimpleGraph.mem_neighborFinset G _ _).mpr hggu_gu.symm⟩
  have hf_eq : f = g (g u) :=
    Finset.card_le_one.mp (by rw [hG.srg.adj_common hadj]) f hf_in (g (g u)) hg2_in
  have huf : g f = u := by rw [hf_eq, hg3v u]
  rw [hf] at huf; exact G.loopless.irrefl _ (huf ▸ hfu)

/-- **Forced `a_1(g) = 6` for Conway-99 `p = 3` Case 2:**
Any order-`3` automorphism `g` of Conway-99 whose fixed-point set is a triangle `{v₀, v₁, v₂}`
automatically satisfies `a_1(g) = 6` (exact `2` triangle orbits and `18` independent outer orbits). -/
theorem case2_a1_eq_six (hG : IsConway99 G) (g : G ≃g G) (hg3 : g ^ 3 = 1)
    {v₀ v₁ v₂ : V} (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h02 : G.Adj v₀ v₂)
    (hfix : fixedFinset g = {v₀, v₁, v₂}) :
    a1 g = 6 := by
  have hg3v := g_pow_three_apply hg3
  have h01ne : v₀ ≠ v₁ := G.ne_of_adj h01
  have h12ne : v₁ ≠ v₂ := G.ne_of_adj h12
  have h02ne : v₀ ≠ v₂ := G.ne_of_adj h02
  have hfix_iff : ∀ v : V, g v = v ↔ v = v₀ ∨ v = v₁ ∨ v = v₂ := by
    intro v
    have h := Finset.ext_iff.mp hfix v
    simpa [fixedFinset] using h
  have hv0_fix : g v₀ = v₀ := (hfix_iff v₀).mpr (Or.inl rfl)
  have hv1_fix : g v₁ = v₁ := (hfix_iff v₁).mpr (Or.inr (Or.inl rfl))
  have hv2_fix : g v₂ = v₂ := (hfix_iff v₂).mpr (Or.inr (Or.inr rfl))
  have ha0 : a0 g = 3 := by
    rw [← card_fixedFinset, hfix,
      Finset.card_insert_of_notMem (by simp [h01ne, h02ne]), Finset.card_pair h12ne]
  have hdvd7 : (7 : ℤ) ∣ (a1 g : ℤ) - 6 := by
    have h := dvd_seven_of_order_three hG g hg3v
    rw [ha0] at h
    have hEq : (4 : ℤ) * (3 : ℕ) + (a1 g : ℤ) - 18 = (a1 g : ℤ) - 6 := by ring
    rwa [hEq] at h
  -- Step 1: `a1 g ≤ 60` (disjoint from `Fix(g)` and the `36`-vertex `U_0 ∪ U_1 ∪ U_2`)
  let U0 := G.neighborFinset v₀ \ {v₁, v₂}
  let U1 := G.neighborFinset v₁ \ {v₀, v₂}
  let U2 := G.neighborFinset v₂ \ {v₀, v₁}
  have hU_card : ∀ (a b c : V), G.Adj a b → G.Adj a c → b ≠ c →
      (G.neighborFinset a \ {b, c}).card = 12 := by
    intro a b c hab hac hbc
    have hsub : ({b, c} : Finset V) ⊆ G.neighborFinset a := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset G _ _).mpr ‹_›
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair hbc, hG.srg.deg a] at h; omega
  have hU0_card : U0.card = 12 := hU_card v₀ v₁ v₂ h01 h02 h12ne
  have hU1_card : U1.card = 12 := hU_card v₁ v₀ v₂ h01.symm h12 h02ne
  have hU2_card : U2.card = 12 := hU_card v₂ v₀ v₁ h02.symm h12.symm h01ne
  have hU_disj : ∀ (a b c : V), G.Adj a b → G.Adj a c → G.Adj b c →
      Disjoint (G.neighborFinset a \ {b, c}) (G.neighborFinset b \ {a, c}) := by
    intro a b c hab hac hbc
    rw [Finset.disjoint_left]; intro w hwa hwb
    rcases Finset.mem_sdiff.mp hwa with ⟨hwa1, hwa2⟩
    rcases Finset.mem_sdiff.mp hwb with ⟨hwb1, _⟩
    have hc_in : c ∈ G.neighborFinset a ∩ G.neighborFinset b :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hac,
        (SimpleGraph.mem_neighborFinset G _ _).mpr hbc⟩
    have hw_in : w ∈ G.neighborFinset a ∩ G.neighborFinset b := Finset.mem_inter.mpr ⟨hwa1, hwb1⟩
    have hwc : w = c := Finset.card_le_one.mp (by rw [hG.srg.adj_common hab]) w hw_in c hc_in
    exact hwa2 (by simp [hwc])
  have hD01 : Disjoint U0 U1 := hU_disj v₀ v₁ v₂ h01 h02 h12
  have hD02 : Disjoint U0 U2 := by
    have := hU_disj v₀ v₂ v₁ h02 h01 h12.symm
    simpa [U0, U2, Finset.pair_comm] using this
  have hD12 : Disjoint U1 U2 := by
    have := hU_disj v₁ v₂ v₀ h12 h01.symm h02.symm
    simpa [U1, U2, Finset.pair_comm] using this
  let B39 : Finset V := {v₀, v₁, v₂} ∪ U0 ∪ U1 ∪ U2
  have hFixDisjU : Disjoint ({v₀, v₁, v₂} : Finset V) (U0 ∪ U1 ∪ U2) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
    simp only [Finset.mem_union, U0, U1, U2, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
      Finset.mem_insert, Finset.mem_singleton] at hw2
    rcases hw1 with rfl | rfl | rfl <;>
      rcases hw2 with (⟨h, hne⟩ | ⟨h, hne⟩) | ⟨h, hne⟩ <;>
      first | exact G.loopless.irrefl _ h | exact hne (by simp)
  have hB39_card : B39.card = 39 := by
    have hEq : B39 = {v₀, v₁, v₂} ∪ (U0 ∪ U1 ∪ U2) := by simp [B39, Finset.union_assoc]
    rw [hEq, Finset.card_union_of_disjoint hFixDisjU,
      Finset.card_insert_of_notMem (by simp [h01ne, h02ne]), Finset.card_pair h12ne,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD02, hD12⟩),
      Finset.card_union_of_disjoint hD01, hU0_card, hU1_card, hU2_card]
  have hDisjFlip : Disjoint (adjMovedFinset g) B39 := by
    rw [Finset.disjoint_left]; intro u hu hB
    have hadj : G.Adj u (g u) := (Finset.mem_filter.mp hu).2
    simp only [B39, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, U0, U1, U2,
      Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hB
    rcases hB with (((rfl | rfl | rfl) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩
    · exact G.loopless.irrefl _ (hv0_fix ▸ hadj)
    · exact G.loopless.irrefl _ (hv1_fix ▸ hadj)
    · exact G.loopless.irrefl _ (hv2_fix ▸ hadj)
    · exact no_adj_g_of_adj_fix hG hg3 hv0_fix h hadj
    · exact no_adj_g_of_adj_fix hG hg3 hv1_fix h hadj
    · exact no_adj_g_of_adj_fix hG hg3 hv2_fix h hadj
  have ha1_le60 : a1 g ≤ 60 := by
    have hle := Finset.card_le_univ (adjMovedFinset g ∪ B39)
    rw [Finset.card_union_of_disjoint hDisjFlip, card_adjMovedFinset, hB39_card,
      hG.card_eq] at hle
    omega
  -- Step 2: `3 ∣ (231 - (1 + a1 g / 3))`, i.e., `a1 g % 9 = 6`
  obtain ⟨htris_card, htris_prop⟩ := card_triangles_conway99 hG
  let adjPairs : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun p => G.Adj p.1 p.2
  let triOf : V × V → Finset V := fun p =>
    if G.Adj p.1 p.2 then {p.1, p.2, triMate hG.srg p.1 p.2} else ∅
  let tris : Finset (Finset V) := adjPairs.image triOf
  let gTri : Finset V → Finset V := fun T => T.image g
  have hmem_tris : ∀ T : Finset V,
      T ∈ tris ↔ T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y := by
    intro T; constructor
    · exact htris_prop T
    · rintro ⟨hT3, hTcl⟩
      obtain ⟨a, ha, b, hb, hab_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
      have hab : G.Adj a b := hTcl a ha b hb hab_ne
      refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, ?_⟩
      dsimp only [triOf]
      rw [ite_eq_left hab]
      obtain ⟨c, hcT, hca, hcb⟩ : ∃ c ∈ T, c ≠ a ∧ c ≠ b := by
        have hsub : ({a, b} : Finset V) ⊆ T := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        have hc := Finset.card_sdiff_add_card_eq_card hsub
        rw [Finset.card_pair hab_ne, hT3] at hc
        obtain ⟨c, hc'⟩ := Finset.card_pos.mp (by omega : 0 < (T \ {a, b}).card)
        rcases Finset.mem_sdiff.mp hc' with ⟨hc1, hc2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc2
        exact ⟨c, hc1, hc2.1, hc2.2⟩
      have hmate : c = triMate hG.srg a b :=
        triMate_eq_of_adj hG.srg hab (hTcl a ha c hcT hca.symm) (hTcl b hb c hcT hcb.symm)
      have hsub : ({a, b, c} : Finset V) ⊆ T := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hc3 : ({a, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab_ne, hca.symm]), Finset.card_pair hcb.symm]
      rw [← hmate]
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hgTri_mem : ∀ T ∈ tris, gTri T ∈ tris := by
    intro T hT
    obtain ⟨hT3, hTcl⟩ := (hmem_tris T).mp hT
    rw [hmem_tris]
    refine ⟨by rw [Finset.card_image_of_injective _ g.injective, hT3], ?_⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact g.map_rel_iff.mpr (hTcl a ha b hb (fun h => hxy (congrArg g h)))
  have hgTri3 : ∀ T : Finset V, gTri (gTri (gTri T)) = T := by
    intro T; ext v
    simp only [gTri, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩; rwa [hg3v]
    · intro hv; exact ⟨g (g v), ⟨g v, ⟨v, hv, rfl⟩, rfl⟩, hg3v v⟩
  let fixTris := tris.filter fun T => gTri T = T
  let freeTris := tris \ fixTris
  have hfree_div3 : 3 ∣ freeTris.card := by
    refine three_dvd_card_of_order3_fpf gTri _ freeTris rfl ?_ (fun T _ => hgTri3 T) ?_
    · intro T hT
      rcases Finset.mem_sdiff.mp hT with ⟨hTt, hTnf⟩
      refine Finset.mem_sdiff.mpr ⟨hgTri_mem T hTt, fun hfix' => hTnf ?_⟩
      have h1 : gTri (gTri T) = gTri T := (Finset.mem_filter.mp hfix').2
      have h2 := congrArg gTri h1
      rw [hgTri3 T] at h2
      exact Finset.mem_filter.mpr ⟨hTt, (h2.trans h1).symm⟩
    · intro T hT heq
      exact (Finset.mem_sdiff.mp hT).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hT).1, heq⟩)
  let Tfix : Finset V := {v₀, v₁, v₂}
  have hTfix_mem : Tfix ∈ fixTris := by
    refine Finset.mem_filter.mpr ⟨(hmem_tris Tfix).mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [h01ne, h02ne]), Finset.card_pair h12ne]
    · intro x hx y hy hxy
      simp only [Tfix, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact h01
      · exact h02
      · exact h01.symm
      · exact (hxy rfl).elim
      · exact h12
      · exact h02.symm
      · exact h12.symm
      · exact (hxy rfl).elim
    · ext w; simp only [gTri, Tfix, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨a, rfl | rfl | rfl, rfl⟩ <;> simp [hv0_fix, hv1_fix, hv2_fix],
        by rintro (hw | hw | hw)
           · exact ⟨v₀, Or.inl rfl, hv0_fix.trans hw.symm⟩
           · exact ⟨v₁, Or.inr (Or.inl rfl), hv1_fix.trans hw.symm⟩
           · exact ⟨v₂, Or.inr (Or.inr rfl), hv2_fix.trans hw.symm⟩⟩
  let orbTri : V → Finset V := fun x => {x, g x, g (g x)}
  have hfixTris_eq : fixTris \ {Tfix} = (adjMovedFinset g).image orbTri := by
    ext T; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image, fixTris,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨hTt, hgT⟩, hneT⟩
      obtain ⟨hT3, hTcl⟩ := (hmem_tris T).mp hTt
      have hgx : ∀ x ∈ T, g x ∈ T := fun x hx => hgT ▸ Finset.mem_image_of_mem g hx
      have hnofix : ∀ x ∈ T, g x ≠ x := by
        intro x hx hfx
        have hT_eq : T = Tfix := by
          have hsub : T ⊆ Tfix := by
            intro y hy
            by_cases hfy : g y = y
            · rcases (hfix_iff y).mp hfy with rfl | rfl | rfl <;> simp [Tfix]
            · exfalso
              have hgy : g y ∈ T := hgx y hy
              have hggy : g (g y) ∈ T := hgx _ hgy
              have hy_ne1 : y ≠ g y := fun h => hfy h.symm
              have hgy_ne2 : g y ≠ g (g y) := fun h => hfy (g.injective h.symm)
              have hy_ne2 : y ≠ g (g y) := fun h => hfy (by
                have := congrArg g h; rw [hg3v y] at this; exact this)
              have horb_sub : ({y, g y, g (g y)} : Finset V) ⊆ T := by
                intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl <;> assumption
              have horb_c : ({y, g y, g (g y)} : Finset V).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [hy_ne1, hy_ne2]),
                  Finset.card_pair hgy_ne2]
              have hEq := Finset.eq_of_subset_of_card_le horb_sub (by omega)
              rw [← hEq] at hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact hfy hfx
              · exact hfy (g.injective hfx)
              · exact hfy (g.injective (g.injective hfx))
          exact Finset.eq_of_subset_of_card_le hsub (by
            rw [hT3]; simp [Tfix, Finset.card_insert_of_notMem, h01ne, h02ne, h12ne])
        exact hneT hT_eq
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      have hgx_m : g x ∈ T := hgx x hx
      have hggx_m : g (g x) ∈ T := hgx _ hgx_m
      have hx_ne1 : x ≠ g x := (hnofix x hx).symm
      have hgx_ne2 : g x ≠ g (g x) := (hnofix _ hgx_m).symm
      have hx_ne2 : x ≠ g (g x) := fun h => hnofix x hx (by
        have := congrArg g h; rw [hg3v x] at this; exact this)
      have hadj : G.Adj x (g x) := hTcl x hx (g x) hgx_m hx_ne1
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
      have hsub : orbTri x ⊆ T := by
        intro w hw; simp only [orbTri, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hc : (orbTri x).card = 3 := by
        dsimp only [orbTri]
        rw [Finset.card_insert_of_notMem (by simp [hx_ne1, hx_ne2]), Finset.card_pair hgx_ne2]
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    · rintro ⟨x, hx, rfl⟩
      have hadj : G.Adj x (g x) := (Finset.mem_filter.mp hx).2
      have h2 : G.Adj (g x) (g (g x)) := g.map_rel_iff.mpr hadj
      have h3 : G.Adj (g (g x)) x := by
        have := g.map_rel_iff.mpr h2; rwa [hg3v x] at this
      have hx1 : x ≠ g x := G.ne_of_adj hadj
      have hx2 : x ≠ g (g x) := (G.ne_of_adj h3).symm
      have hg12 : g x ≠ g (g x) := G.ne_of_adj h2
      refine ⟨⟨(hmem_tris _).mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · dsimp only [orbTri]
        rw [Finset.card_insert_of_notMem (by simp [hx1, hx2]), Finset.card_pair hg12]
      · intro a ha b hb hab
        simp only [orbTri, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact hadj
        · exact h3.symm
        · exact hadj.symm
        · exact (hab rfl).elim
        · exact h2
        · exact h3
        · exact h2.symm
        · exact (hab rfl).elim
      · ext w; simp only [gTri, orbTri, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro ⟨a, rfl | rfl | rfl, rfl⟩ <;> simp [hg3v],
          by rintro (rfl | rfl | rfl)
             · exact ⟨g (g w), Or.inr (Or.inr rfl), hg3v w⟩
             · exact ⟨x, Or.inl rfl, rfl⟩
             · exact ⟨g x, Or.inr (Or.inl rfl), rfl⟩⟩
      · intro heq
        have hx_in : x ∈ Tfix := heq ▸ by simp [orbTri]
        have hfx : g x = x := (hfix_iff x).mpr (by simpa [Tfix] using hx_in)
        exact hx1 hfx.symm
  have hfib3 : ∀ T ∈ (adjMovedFinset g).image orbTri,
      ((adjMovedFinset g).filter fun y => orbTri y = T).card = 3 := by
    intro T hT
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hT
    have hadj : G.Adj x (g x) := (Finset.mem_filter.mp hx).2
    have hx1 : x ≠ g x := G.ne_of_adj hadj
    have hg12 : g x ≠ g (g x) := G.ne_of_adj (g.map_rel_iff.mpr hadj)
    have hx2 : x ≠ g (g x) := fun h => hx1 (by
      have := congrArg g h; rw [hg3v x] at this; exact this.symm)
    have hEq : (adjMovedFinset g).filter (fun y => orbTri y = orbTri x) = orbTri x := by
      ext y; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, hy⟩; rw [← hy]; simp [orbTri]
      · intro hy
        simp only [orbTri, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨hx, rfl⟩
        · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.map_rel_iff.mpr hadj⟩, ?_⟩
          ext w; simp only [orbTri, Finset.mem_insert, Finset.mem_singleton, hg3v]; tauto
        · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            g.map_rel_iff.mpr (g.map_rel_iff.mpr hadj)⟩, ?_⟩
          ext w; simp only [orbTri, Finset.mem_insert, Finset.mem_singleton, hg3v]; tauto
    rw [hEq]
    dsimp only [orbTri]
    rw [Finset.card_insert_of_notMem (by simp [hx1, hx2]), Finset.card_pair hg12]
  have hsum_flip := Finset.card_eq_sum_card_fiberwise (s := adjMovedFinset g)
    (t := (adjMovedFinset g).image orbTri) (f := orbTri)
    (fun y hy => Finset.mem_image_of_mem orbTri hy)
  rw [Finset.sum_congr rfl hfib3, Finset.sum_const, smul_eq_mul, card_adjMovedFinset] at hsum_flip
  have hfix_card_split := Finset.card_sdiff_add_card_eq_card
    (Finset.singleton_subset_iff.mpr hTfix_mem)
  rw [hfixTris_eq, Finset.card_singleton] at hfix_card_split
  have htot_split := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun T => gTri T = T) tris)
  change freeTris.card + fixTris.card = tris.card at htot_split
  change tris.card = 231 at htris_card
  rcases hfree_div3 with ⟨q, hq⟩
  rcases hdvd7 with ⟨k, hk⟩
  omega

/-- Canonical `p = 3` Case-2 orbit frame for Conway-99 (`Fix(g) = K_3`, `a_1(g) = 6`):
- `fix : Fin 3 → V` enumerates `K_3 = {v₀, v₁, v₂}`.
- `rep : Fin 32 → V` picks one representative per size-`3` orbit:
  - `0..3`: `U_0 = N(v₀) \ {v₁, v₂}` paired as `{0, 1}`, `{2, 3}`,
  - `4..7`: `U_1 = N(v₁) \ {v₀, v₂}` paired as `{4, 5}`, `{6, 7}`,
  - `8..11`: `U_2 = N(v₂) \ {v₀, v₁}` paired as `{8, 9}`, `{10, 11}`,
  - `12..13`: `T` (`2` triangle orbits),
  - `14..31`: `I` (`18` independent outer orbits). -/
structure Case2Frame {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : G ≃g G) where
  hG : IsConway99 G
  hg3 : g ^ 3 = 1
  fix : Fin 3 → V
  fix_adj : ∀ r s : Fin 3, r ≠ s → G.Adj (fix r) (fix s)
  fix_fixed : ∀ r : Fin 3, g (fix r) = fix r
  rep : Fin 32 → V
  rep_fix_adj : ∀ (r : Fin 3) (i : Fin 32), G.Adj (fix r) (rep i) ↔ i.val / 4 = r.val
  rep_u_pair : ∀ r : Fin 3,
    G.Adj (rep ⟨4 * r.val, by omega⟩) (rep ⟨4 * r.val + 1, by omega⟩) ∧
    G.Adj (rep ⟨4 * r.val + 2, by omega⟩) (rep ⟨4 * r.val + 3, by omega⟩)
  rep_t_iff : ∀ i : Fin 32, G.Adj (rep i) (g (rep i)) ↔ i.val = 12 ∨ i.val = 13
  vert_bij : Function.Bijective (fun x : Fin 3 ⊕ (Fin 32 × Fin 3) =>
    match x with
    | Sum.inl r => fix r
    | Sum.inr (i, s) => (g ^ s.val) (rep i))

/-- Decompose a `12`-vertex `U_r = N(v) \ {a, b}` (for fixed `v, a, b`) into `4` paired free
`g`-orbits `(r₀, r₁, r₂, r₃)` with `r₀ ~ r₁` and `r₂ ~ r₃`. -/
private lemma exists_paired_u_reps (hG : IsConway99 G) (g : G ≃g G) (hg3 : g ^ 3 = 1)
    {v a b : V} (hv : g v = v) (ha : g a = a) (hb : g b = b)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hab : G.Adj a b)
    (hUr_fpf : ∀ u ∈ G.neighborFinset v \ {a, b}, g u ≠ u) :
    ∃ r : Fin 4 → V,
      (∀ i, r i ∈ G.neighborFinset v \ {a, b}) ∧
      G.Adj (r 0) (r 1) ∧ G.Adj (r 2) (r 3) ∧
      ∀ i j : Fin 4, ∀ u w : Fin 3,
        (g ^ u.val) (r i) = (g ^ w.val) (r j) → i = j ∧ u = w := by
  have hg3v := g_pow_three_apply hg3
  let U := G.neighborFinset v \ {a, b}
  have hU_card : U.card = 12 := by
    have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset G _ _).mpr ‹_›
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair (G.ne_of_adj hab), hG.srg.deg v] at h
    change U.card + 2 = 14 at h; omega
  have hU_cl : ∀ u ∈ U, g u ∈ U := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨hu1, hu2⟩
    refine Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
      (hv ▸ g.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset G _ _).mp hu1)), fun hgu => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu2 hgu
    rcases hgu with hgu | hgu
    · exact hu2 (Or.inl (g.injective (hgu.trans ha.symm)))
    · exact hu2 (Or.inr (g.injective (hgu.trans hb.symm)))
  have hmate_mem : ∀ u ∈ U, ∃ m ∈ U, G.Adj u m ∧ ∀ s : Fin 3, m ≠ (g ^ s.val) u := by
    intro u hu
    have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp hu).1
    have hune : u ∉ ({a, b} : Finset V) := (Finset.mem_sdiff.mp hu).2
    let m := triMate hG.srg v u
    have hvm : G.Adj v m := triMate_adj_left hG.srg hvu
    have hum : G.Adj u m := triMate_adj_right hG.srg hvu
    have hmU : m ∈ U := by
      refine Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hvm, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun hma => hune ?_, fun hmb => hune ?_⟩
      · have h1 := triMate_eq_of_adj hG.srg hva hvb hab
        have h2 := triMate_eq_of_adj hG.srg hva hvu (hma ▸ hum.symm)
        simp [h2.trans h1.symm]
      · have h1 := triMate_eq_of_adj hG.srg hvb hva hab.symm
        have h2 := triMate_eq_of_adj hG.srg hvb hvu (hmb ▸ hum.symm)
        simp [h2.trans h1.symm]
    refine ⟨m, hmU, hum, fun s hms => ?_⟩
    fin_cases s
    · simp only [pow_zero, RelIso.coe_one, id_eq] at hms
      exact G.loopless.irrefl _ (hms ▸ hum)
    · simp only [pow_one] at hms
      exact no_adj_g_of_adj_fix hG hg3 hv hvu (hms ▸ hum)
    · have hadj2 : G.Adj u (g (g u)) := by
        simpa [g_pow_eq_iterate] using (hms ▸ hum)
      have hadj1 : G.Adj (g u) u := by
        have := g.map_rel_iff.mpr hadj2; rwa [hg3v u] at this
      exact no_adj_g_of_adj_fix hG hg3 hv hvu hadj1.symm
  have horb_inj : ∀ u ∈ U, Function.Injective (fun s : Fin 3 => (g ^ s.val) u) := by
    intro u hu s₁ s₂ h
    have hne : g u ≠ u := hUr_fpf u hu
    have hne2 : g (g u) ≠ u := fun h2 => hne (by
      have := congrArg g h2; rw [hg3v u] at this; exact this.symm)
    have hne12 : g (g u) ≠ g u := fun h12 => hne (g.injective h12)
    fin_cases s₁ <;> fin_cases s₂
    · rfl
    · exact absurd (by simpa [g_pow_eq_iterate] using h) hne.symm
    · exact absurd (by simpa [g_pow_eq_iterate] using h) hne2.symm
    · exact absurd (by simpa [g_pow_eq_iterate] using h) hne
    · rfl
    · exact absurd (by simpa [g_pow_eq_iterate] using h) hne12.symm
    · exact absurd (by simpa [g_pow_eq_iterate] using h) hne2
    · exact absurd (by simpa [g_pow_eq_iterate] using h) hne12
    · rfl
  let orbOf : V → Finset V := fun u => Finset.univ.image fun s : Fin 3 => (g ^ s.val) u
  have horb_card : ∀ u ∈ U, (orbOf u).card = 3 := fun u hu => by
    rw [Finset.card_image_of_injective _ (horb_inj u hu), Finset.card_univ, Fintype.card_fin]
  have horb_sub : ∀ u ∈ U, orbOf u ⊆ U := by
    intro u hu w hw
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hw
    fin_cases s
    · simpa using hu
    · simpa using hU_cl u hu
    · simpa [g_pow_eq_iterate] using hU_cl _ (hU_cl u hu)
  have horb_disj_of_notMem : ∀ u ∈ U, ∀ w ∈ U, w ∉ orbOf u → Disjoint (orbOf u) (orbOf w) := by
    intro u hu w hw hnot
    rw [Finset.disjoint_left]; intro z hzu hzw
    obtain ⟨su, _, rfl⟩ := Finset.mem_image.mp hzu
    obtain ⟨sw, _, heq⟩ := Finset.mem_image.mp hzw
    have hw_eq : w = (g ^ (su - sw).val) u := by
      have := congrArg (g ^ (-sw).val) heq
      rw [g_pow_add_fin3 hg3, g_pow_add_fin3 hg3, neg_add_cancel] at this
      simpa [sub_eq_add_neg, add_comm] using this
    exact hnot (Finset.mem_image.mpr ⟨su - sw, Finset.mem_univ _, hw_eq.symm⟩)
  -- Pick first paired orbits `(r₀, r₁)`
  obtain ⟨r₀, hr₀U⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  obtain ⟨r₁, hr₁U, hr₀₁, hr₁_no⟩ := hmate_mem r₀ hr₀U
  have hd01 : Disjoint (orbOf r₀) (orbOf r₁) :=
    horb_disj_of_notMem r₀ hr₀U r₁ hr₁U fun hm => by
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hm; exact hr₁_no s hs.symm
  let U' := U \ (orbOf r₀ ∪ orbOf r₁)
  have hU'_card : U'.card = 6 := by
    have hsub : orbOf r₀ ∪ orbOf r₁ ⊆ U := Finset.union_subset (horb_sub r₀ hr₀U) (horb_sub r₁ hr₁U)
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint hd01, horb_card r₀ hr₀U, horb_card r₁ hr₁U, hU_card] at h
    dsimp only [U']; omega
  -- Pick second paired orbits `(r₂, r₃)` inside `U'`
  obtain ⟨r₂, hr₂U'⟩ := Finset.card_pos.mp (by omega : 0 < U'.card)
  have hr₂U : r₂ ∈ U := (Finset.mem_sdiff.mp hr₂U').1
  have hr₂_no01 : r₂ ∉ orbOf r₀ ∪ orbOf r₁ := (Finset.mem_sdiff.mp hr₂U').2
  obtain ⟨r₃, hr₃U, hr₂₃, hr₃_no⟩ := hmate_mem r₂ hr₂U
  have hr₃_no01 : r₃ ∉ orbOf r₀ ∪ orbOf r₁ := by
    intro hm
    have hmate_unique : ∀ {x y z : V}, G.Adj v x → G.Adj v y → G.Adj v z →
        G.Adj x y → G.Adj x z → y = z := fun hvx hvy hvz hxy hxz =>
      (triMate_eq_of_adj hG.srg hvx hvy hxy).trans (triMate_eq_of_adj hG.srg hvx hvz hxz).symm
    rcases Finset.mem_union.mp hm with h0 | h1
    · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp h0
      have hr₀_v : G.Adj v ((g ^ s.val) r₀) :=
        (SimpleGraph.mem_neighborFinset G _ _).mp
          (Finset.mem_sdiff.mp (horb_sub r₀ hr₀U (Finset.mem_image_of_mem _ (Finset.mem_univ s)))).1
      have hr₁_v : G.Adj v ((g ^ s.val) r₁) :=
        (SimpleGraph.mem_neighborFinset G _ _).mp
          (Finset.mem_sdiff.mp (horb_sub r₁ hr₁U (Finset.mem_image_of_mem _ (Finset.mem_univ s)))).1
      have hr₂_v : G.Adj v r₂ :=
        (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp hr₂U).1
      have heq := hmate_unique hr₀_v hr₁_v hr₂_v ((g ^ s.val).map_rel_iff.mpr hr₀₁) (hs ▸ hr₂₃.symm)
      exact hr₂_no01 (Finset.mem_union_right _ (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s)))
    · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp h1
      have hr₀_v : G.Adj v ((g ^ s.val) r₀) :=
        (SimpleGraph.mem_neighborFinset G _ _).mp
          (Finset.mem_sdiff.mp (horb_sub r₀ hr₀U (Finset.mem_image_of_mem _ (Finset.mem_univ s)))).1
      have hr₁_v : G.Adj v ((g ^ s.val) r₁) :=
        (SimpleGraph.mem_neighborFinset G _ _).mp
          (Finset.mem_sdiff.mp (horb_sub r₁ hr₁U (Finset.mem_image_of_mem _ (Finset.mem_univ s)))).1
      have hr₂_v : G.Adj v r₂ :=
        (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp hr₂U).1
      have heq := hmate_unique hr₁_v hr₀_v hr₂_v ((g ^ s.val).map_rel_iff.mpr hr₀₁.symm) (hs ▸ hr₂₃.symm)
      exact hr₂_no01 (Finset.mem_union_left _ (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s)))
  have hd02 : Disjoint (orbOf r₀) (orbOf r₂) :=
    horb_disj_of_notMem r₀ hr₀U r₂ hr₂U (fun h => hr₂_no01 (Finset.mem_union_left _ h))
  have hd12 : Disjoint (orbOf r₁) (orbOf r₂) :=
    horb_disj_of_notMem r₁ hr₁U r₂ hr₂U (fun h => hr₂_no01 (Finset.mem_union_right _ h))
  have hd03 : Disjoint (orbOf r₀) (orbOf r₃) :=
    horb_disj_of_notMem r₀ hr₀U r₃ hr₃U (fun h => hr₃_no01 (Finset.mem_union_left _ h))
  have hd13 : Disjoint (orbOf r₁) (orbOf r₃) :=
    horb_disj_of_notMem r₁ hr₁U r₃ hr₃U (fun h => hr₃_no01 (Finset.mem_union_right _ h))
  have hd23 : Disjoint (orbOf r₂) (orbOf r₃) :=
    horb_disj_of_notMem r₂ hr₂U r₃ hr₃U fun hm => by
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hm; exact hr₃_no s hs.symm
  let r : Fin 4 → V := ![r₀, r₁, r₂, r₃]
  refine ⟨r, fun i => by fin_cases i <;> assumption, hr₀₁, hr₂₃, ?_⟩
  intro i j u w heq
  have hmem_i : (g ^ u.val) (r i) ∈ orbOf (r i) := Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have hmem_j : (g ^ w.val) (r j) ∈ orbOf (r j) := Finset.mem_image_of_mem _ (Finset.mem_univ w)
  have hij : i = j := by
    by_contra hne
    have hdisj : Disjoint (orbOf (r i)) (orbOf (r j)) := by
      fin_cases i <;> fin_cases j <;> dsimp only [r]
      · exact (hne rfl).elim
      · exact hd01
      · exact hd02
      · exact hd03
      · exact hd01.symm
      · exact (hne rfl).elim
      · exact hd12
      · exact hd13
      · exact hd02.symm
      · exact hd12.symm
      · exact (hne rfl).elim
      · exact hd23
      · exact hd03.symm
      · exact hd13.symm
      · exact hd23.symm
      · exact (hne rfl).elim
    exact Finset.disjoint_left.mp hdisj hmem_i (heq ▸ hmem_j)
  subst hij
  refine ⟨rfl, horb_inj (r i) (by fin_cases i <;> assumption) heq⟩

/-- Every order-`3` automorphism `g` of Conway-99 fixing a triangle `{v₀, v₁, v₂}` admits a
`Case2Frame G g`. -/
theorem exists_case2Frame (hG : IsConway99 G) (g : G ≃g G) (hg3 : g ^ 3 = 1)
    {v₀ v₁ v₂ : V} (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h02 : G.Adj v₀ v₂)
    (hfix : fixedFinset g = {v₀, v₁, v₂}) :
    Nonempty (Case2Frame G g) := by
  have hg3v := g_pow_three_apply hg3
  have ha1 : a1 g = 6 := case2_a1_eq_six hG g hg3 h01 h12 h02 hfix
  have h01ne : v₀ ≠ v₁ := G.ne_of_adj h01
  have h12ne : v₁ ≠ v₂ := G.ne_of_adj h12
  have h02ne : v₀ ≠ v₂ := G.ne_of_adj h02
  have hfix_iff : ∀ v : V, g v = v ↔ v = v₀ ∨ v = v₁ ∨ v = v₂ := fun v => by
    have h := Finset.ext_iff.mp hfix v; simpa [fixedFinset] using h
  have hv0_fix : g v₀ = v₀ := (hfix_iff v₀).mpr (Or.inl rfl)
  have hv1_fix : g v₁ = v₁ := (hfix_iff v₁).mpr (Or.inr (Or.inl rfl))
  have hv2_fix : g v₂ = v₂ := (hfix_iff v₂).mpr (Or.inr (Or.inr rfl))
  let Fset : Finset V := {v₀, v₁, v₂}
  let U0 := G.neighborFinset v₀ \ {v₁, v₂}
  let U1 := G.neighborFinset v₁ \ {v₀, v₂}
  let U2 := G.neighborFinset v₂ \ {v₀, v₁}
  let Tset := adjMovedFinset g
  let Iset := (Finset.univ : Finset V) \ (Fset ∪ U0 ∪ U1 ∪ U2 ∪ Tset)
  have hU_fpf : ∀ (a b c : V), ({a, b, c} : Finset V) = Fset →
      ∀ u ∈ G.neighborFinset a \ {b, c}, g u ≠ u := by
    intro a b c hEq u hu hgu
    have huF : u ∈ Fset := by
      rcases (hfix_iff u).mp hgu with rfl | rfl | rfl <;> simp [Fset]
    rw [← hEq] at huF
    rcases Finset.mem_sdiff.mp hu with ⟨hu1, hu2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at huF hu2
    rcases huF with rfl | rfl | rfl
    · exact G.loopless.irrefl _ ((SimpleGraph.mem_neighborFinset G _ _).mp hu1)
    · exact hu2 (Or.inl rfl)
    · exact hu2 (Or.inr rfl)
  obtain ⟨u0R, hu0m, hu0_01, hu0_23, hu0d⟩ :=
    exists_paired_u_reps hG g hg3 hv0_fix hv1_fix hv2_fix h01 h02 h12
      (hU_fpf v₀ v₁ v₂ rfl)
  obtain ⟨u1R, hu1m, hu1_01, hu1_23, hu1d⟩ :=
    exists_paired_u_reps hG g hg3 hv1_fix hv0_fix hv2_fix h01.symm h12 h02
      (hU_fpf v₁ v₀ v₂ (by ext x; simp [Fset]; tauto))
  obtain ⟨u2R, hu2m, hu2_01, hu2_23, hu2d⟩ :=
    exists_paired_u_reps hG g hg3 hv2_fix hv0_fix hv1_fix h02.symm h12.symm h01
      (hU_fpf v₂ v₀ v₁ (by ext x; simp [Fset]; tauto))
  have hU_cl : ∀ {a b c : V}, g a = a → g b = b → g c = c →
      ∀ u ∈ G.neighborFinset a \ {b, c}, g u ∈ G.neighborFinset a \ {b, c} := by
    intro a b c ga gb gc u hu
    rcases Finset.mem_sdiff.mp hu with ⟨hu1, hu2⟩
    refine Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
      (ga ▸ g.map_rel_iff.mpr ((SimpleGraph.mem_neighborFinset G _ _).mp hu1)), fun hgu => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu2 hgu
    rcases hgu with h | h
    · exact hu2 (Or.inl (g.injective (h.trans gb.symm)))
    · exact hu2 (Or.inr (g.injective (h.trans gc.symm)))
  have hT_card : Tset.card = 6 := by rw [card_adjMovedFinset, ha1]
  have hT_cl : ∀ u ∈ Tset, g u ∈ Tset := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.map_rel_iff.mpr (Finset.mem_filter.mp hu).2⟩
  have hT_fpf : ∀ u ∈ Tset, g u ≠ u := fun u hu heq =>
    G.loopless.irrefl _ (heq ▸ (Finset.mem_filter.mp hu).2)
  obtain ⟨tR, htRm, htRd⟩ := exists_order3_orbits g 2 Tset (by omega) hT_cl (fun _ _ => hg3v _) hT_fpf
  -- Disjointness and cardinalities of the 5 blocks outside `Iset`
  have hU_card : ∀ (a b c : V), G.Adj a b → G.Adj a c → b ≠ c →
      (G.neighborFinset a \ {b, c}).card = 12 := by
    intro a b c hab hac hbc
    have hsub : ({b, c} : Finset V) ⊆ G.neighborFinset a := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset G _ _).mpr ‹_›
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair hbc, hG.srg.deg a] at h; omega
  have hU_disj : ∀ (a b c : V), G.Adj a b → G.Adj a c → G.Adj b c →
      Disjoint (G.neighborFinset a \ {b, c}) (G.neighborFinset b \ {a, c}) := by
    intro a b c hab hac hbc
    rw [Finset.disjoint_left]; intro w hwa hwb
    rcases Finset.mem_sdiff.mp hwa with ⟨hwa1, hwa2⟩
    rcases Finset.mem_sdiff.mp hwb with ⟨hwb1, _⟩
    have hc_in : c ∈ G.neighborFinset a ∩ G.neighborFinset b :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hac,
        (SimpleGraph.mem_neighborFinset G _ _).mpr hbc⟩
    have hw_in : w ∈ G.neighborFinset a ∩ G.neighborFinset b := Finset.mem_inter.mpr ⟨hwa1, hwb1⟩
    exact hwa2 (by simp [Finset.card_le_one.mp (by rw [hG.srg.adj_common hab]) w hw_in c hc_in])
  have hD01 : Disjoint U0 U1 := hU_disj v₀ v₁ v₂ h01 h02 h12
  have hD02 : Disjoint U0 U2 := by
    simpa [U0, U2, Finset.pair_comm] using hU_disj v₀ v₂ v₁ h02 h01 h12.symm
  have hD12 : Disjoint U1 U2 := by
    simpa [U1, U2, Finset.pair_comm] using hU_disj v₁ v₂ v₀ h12 h01.symm h02.symm
  have hF_disj_U : Disjoint Fset (U0 ∪ U1 ∪ U2) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [Fset, Finset.mem_insert, Finset.mem_singleton] at hw1
    simp only [Finset.mem_union, U0, U1, U2, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
      Finset.mem_insert, Finset.mem_singleton] at hw2
    rcases hw1 with rfl | rfl | rfl <;>
      rcases hw2 with (⟨h, hne⟩ | ⟨h, hne⟩) | ⟨h, hne⟩ <;>
      first | exact G.loopless.irrefl _ h | exact hne (by simp)
  have hT_disj_FU : Disjoint Tset (Fset ∪ U0 ∪ U1 ∪ U2) := by
    rw [Finset.disjoint_left]; intro u hu hB
    have hadj : G.Adj u (g u) := (Finset.mem_filter.mp hu).2
    simp only [Fset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, U0, U1, U2,
      Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hB
    rcases hB with (((rfl | rfl | rfl) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩
    · exact G.loopless.irrefl _ (hv0_fix ▸ hadj)
    · exact G.loopless.irrefl _ (hv1_fix ▸ hadj)
    · exact G.loopless.irrefl _ (hv2_fix ▸ hadj)
    · exact no_adj_g_of_adj_fix hG hg3 hv0_fix h hadj
    · exact no_adj_g_of_adj_fix hG hg3 hv1_fix h hadj
    · exact no_adj_g_of_adj_fix hG hg3 hv2_fix h hadj
  have hI_card : Iset.card = 54 := by
    have h45 : (Fset ∪ U0 ∪ U1 ∪ U2 ∪ Tset).card = 45 := by
      have h39 : (Fset ∪ U0 ∪ U1 ∪ U2).card = 39 := by
        have hEq : Fset ∪ U0 ∪ U1 ∪ U2 = Fset ∪ (U0 ∪ U1 ∪ U2) := by simp [Finset.union_assoc]
        rw [hEq, Finset.card_union_of_disjoint hF_disj_U,
          Finset.card_insert_of_notMem (by simp [h01ne, h02ne]), Finset.card_pair h12ne,
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD02, hD12⟩),
          Finset.card_union_of_disjoint hD01,
          hU_card v₀ v₁ v₂ h01 h02 h12ne, hU_card v₁ v₀ v₂ h01.symm h12 h02ne,
          hU_card v₂ v₀ v₁ h02.symm h12.symm h01ne]
      rw [Finset.card_union_of_disjoint hT_disj_FU.symm, h39, hT_card]
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Fset ∪ U0 ∪ U1 ∪ U2 ∪ Tset))
    rw [Finset.card_univ, hG.card_eq, h45] at hs; dsimp only [Iset]; omega
  have hF_cl : ∀ u ∈ Fset, g u ∈ Fset := by
    intro u hu; simp only [Fset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl <;> simp [hv0_fix, hv1_fix, hv2_fix]
  have hI_cl : ∀ u ∈ Iset, g u ∈ Iset := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hgu => (Finset.mem_sdiff.mp hu).2 ?_⟩
    have hcl_B : ∀ w ∈ Fset ∪ U0 ∪ U1 ∪ U2 ∪ Tset, g w ∈ Fset ∪ U0 ∪ U1 ∪ U2 ∪ Tset := by
      intro w hw; simp only [Finset.mem_union] at hw ⊢
      rcases hw with (((hw | hw) | hw) | hw) | hw
      · exact Or.inl (Or.inl (Or.inl (Or.inl (hF_cl w hw))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (hU_cl hv0_fix hv1_fix hv2_fix w hw))))
      · exact Or.inl (Or.inl (Or.inr (hU_cl hv1_fix hv0_fix hv2_fix w hw)))
      · exact Or.inl (Or.inr (hU_cl hv2_fix hv0_fix hv1_fix w hw))
      · exact Or.inr (hT_cl w hw)
    have := hcl_B _ (hcl_B _ hgu); rwa [hg3v u] at this
  have hI_fpf : ∀ u ∈ Iset, g u ≠ u := fun u hu hgu =>
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (by rcases (hfix_iff u).mp hgu with rfl | rfl | rfl <;> simp [Fset])))))
  obtain ⟨iR, hiRm, hiRd⟩ :=
    exists_order3_orbits g 18 Iset (by omega) hI_cl (fun _ _ => hg3v _) hI_fpf
  let fixF : Fin 3 → V := ![v₀, v₁, v₂]
  let repF : Fin 32 → V := fun i =>
    if h0 : i.val < 4 then u0R ⟨i.val, h0⟩
    else if h1 : i.val < 8 then u1R ⟨i.val - 4, by omega⟩
    else if h2 : i.val < 12 then u2R ⟨i.val - 8, by omega⟩
    else if h3 : i.val < 14 then tR ⟨i.val - 12, by omega⟩
    else iR ⟨i.val - 14, by omega⟩
  have hpow_cl : ∀ {S : Finset V}, (∀ x ∈ S, g x ∈ S) → ∀ x ∈ S, ∀ s : Fin 3, (g ^ s.val) x ∈ S := by
    intro S hcl x hx s; fin_cases s
    · simpa using hx
    · simpa using hcl x hx
    · simpa [g_pow_eq_iterate] using hcl _ (hcl x hx)
  have hrep_in : ∀ i : Fin 32,
      (i.val < 4 → repF i ∈ U0) ∧
      (4 ≤ i.val ∧ i.val < 8 → repF i ∈ U1) ∧
      (8 ≤ i.val ∧ i.val < 12 → repF i ∈ U2) ∧
      (12 ≤ i.val ∧ i.val < 14 → repF i ∈ Tset) ∧
      (14 ≤ i.val → repF i ∈ Iset) := by
    intro i; refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp only [repF, h, ↓reduceDIte]; exact hu0m ⟨i.val, h⟩
    · simp only [repF, show ¬ i.val < 4 by omega, h.2, ↓reduceDIte]; exact hu1m ⟨i.val - 4, by omega⟩
    · simp only [repF, show ¬ i.val < 4 by omega, show ¬ i.val < 8 by omega, h.2, ↓reduceDIte]
      exact hu2m ⟨i.val - 8, by omega⟩
    · simp only [repF, show ¬ i.val < 4 by omega, show ¬ i.val < 8 by omega,
        show ¬ i.val < 12 by omega, h.2, ↓reduceDIte]
      exact htRm ⟨i.val - 12, by omega⟩
    · simp only [repF, show ¬ i.val < 4 by omega, show ¬ i.val < 8 by omega,
        show ¬ i.val < 12 by omega, show ¬ i.val < 14 by omega, ↓reduceDIte]
      exact hiRm ⟨i.val - 14, by omega⟩
  have hrep_nadj_other : ∀ {r : Fin 3} {i : Fin 32}, i.val / 4 ≠ r.val → ¬ G.Adj (fixF r) (repF i) := by
    intro r i hne hadj
    have hmem_nr : repF i ∈ G.neighborFinset (fixF r) :=
      (SimpleGraph.mem_neighborFinset G _ _).mpr hadj
    have hnotF : repF i ∉ Fset := by
      by_cases h0 : i.val < 4
      · exact fun hf => Finset.disjoint_left.mp hF_disj_U hf
          (Finset.mem_union_left _ (Finset.mem_union_left _ ((hrep_in i).1 h0)))
      · by_cases h1 : i.val < 8
        · exact fun hf => Finset.disjoint_left.mp hF_disj_U hf
            (Finset.mem_union_left _ (Finset.mem_union_right _ ((hrep_in i).2.1 ⟨by omega, h1⟩)))
        · by_cases h2 : i.val < 12
          · exact fun hf => Finset.disjoint_left.mp hF_disj_U hf
              (Finset.mem_union_right _ ((hrep_in i).2.2.1 ⟨by omega, h2⟩))
          · by_cases h3 : i.val < 14
            · exact fun hf => Finset.disjoint_left.mp hT_disj_FU ((hrep_in i).2.2.2.1 ⟨by omega, h3⟩)
                (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hf)))
            · exact fun hf => (Finset.mem_sdiff.mp ((hrep_in i).2.2.2.2 (by omega))).2
                (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ hf))))
    have hmem_Ur : (r = 0 → repF i ∈ U0) ∧ (r = 1 → repF i ∈ U1) ∧ (r = 2 → repF i ∈ U2) := by
      refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_⟩
      · subst hr; exact Finset.mem_sdiff.mpr ⟨hmem_nr, fun h => hnotF (by simp only [Fset, Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)⟩
      · subst hr; exact Finset.mem_sdiff.mpr ⟨hmem_nr, fun h => hnotF (by simp only [Fset, Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)⟩
      · subst hr; exact Finset.mem_sdiff.mpr ⟨hmem_nr, fun h => hnotF (by simp only [Fset, Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto)⟩
    by_cases h0 : i.val < 4
    · have hi0 := (hrep_in i).1 h0
      fin_cases r
      · exact hne (by change i.val / 4 = 0; omega)
      · exact Finset.disjoint_left.mp hD01 hi0 (hmem_Ur.2.1 rfl)
      · exact Finset.disjoint_left.mp hD02 hi0 (hmem_Ur.2.2 rfl)
    · by_cases h1 : i.val < 8
      · have hi1 := (hrep_in i).2.1 ⟨by omega, h1⟩
        fin_cases r
        · exact Finset.disjoint_left.mp hD01 (hmem_Ur.1 rfl) hi1
        · exact hne (by change i.val / 4 = 1; omega)
        · exact Finset.disjoint_left.mp hD12 hi1 (hmem_Ur.2.2 rfl)
      · by_cases h2 : i.val < 12
        · have hi2 := (hrep_in i).2.2.1 ⟨by omega, h2⟩
          fin_cases r
          · exact Finset.disjoint_left.mp hD02 (hmem_Ur.1 rfl) hi2
          · exact Finset.disjoint_left.mp hD12 (hmem_Ur.2.1 rfl) hi2
          · exact hne (by change i.val / 4 = 2; omega)
        · by_cases h3 : i.val < 14
          · have hiT := (hrep_in i).2.2.2.1 ⟨by omega, h3⟩
            fin_cases r
            · exact Finset.disjoint_left.mp hT_disj_FU hiT
                (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hmem_Ur.1 rfl))))
            · exact Finset.disjoint_left.mp hT_disj_FU hiT
                (Finset.mem_union_left _ (Finset.mem_union_right _ (hmem_Ur.2.1 rfl)))
            · exact Finset.disjoint_left.mp hT_disj_FU hiT (Finset.mem_union_right _ (hmem_Ur.2.2 rfl))
          · have hiI := (hrep_in i).2.2.2.2 (by omega)
            fin_cases r
            · exact (Finset.mem_sdiff.mp hiI).2 (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_right _ (hmem_Ur.1 rfl)))))
            · exact (Finset.mem_sdiff.mp hiI).2 (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (hmem_Ur.2.1 rfl))))
            · exact (Finset.mem_sdiff.mp hiI).2 (Finset.mem_union_left _ (Finset.mem_union_right _
                (hmem_Ur.2.2 rfl)))
  refine ⟨{
    hG := hG
    hg3 := hg3
    fix := fixF
    fix_adj := fun r s hrs => by
      fin_cases r <;> fin_cases s <;>
        first | exact (hrs rfl).elim | exact h01 | exact h01.symm | exact h12 | exact h12.symm |
          exact h02 | exact h02.symm
    fix_fixed := fun r => by fin_cases r <;> assumption
    rep := repF
    rep_fix_adj := fun r i => by
      constructor
      · intro hadj; by_contra hne; exact hrep_nadj_other hne hadj
      · intro hdiv
        fin_cases r
        · change i.val / 4 = 0 at hdiv
          exact (SimpleGraph.mem_neighborFinset G _ _).mp
            (Finset.mem_sdiff.mp ((hrep_in i).1 (by omega))).1
        · change i.val / 4 = 1 at hdiv
          exact (SimpleGraph.mem_neighborFinset G _ _).mp
            (Finset.mem_sdiff.mp ((hrep_in i).2.1 (by omega))).1
        · change i.val / 4 = 2 at hdiv
          exact (SimpleGraph.mem_neighborFinset G _ _).mp
            (Finset.mem_sdiff.mp ((hrep_in i).2.2.1 (by omega))).1
    rep_u_pair := fun r => by
      fin_cases r
      · exact ⟨by simpa [repF] using hu0_01, by simpa [repF] using hu0_23⟩
      · exact ⟨by simpa [repF] using hu1_01, by simpa [repF] using hu1_23⟩
      · exact ⟨by simpa [repF] using hu2_01, by simpa [repF] using hu2_23⟩
    rep_t_iff := fun i => by
      constructor
      · intro hadj
        have hmem : repF i ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        by_contra hnot
        by_cases h0 : i.val < 4
        · exact Finset.disjoint_left.mp hT_disj_FU hmem
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ((hrep_in i).1 h0))))
        · by_cases h1 : i.val < 8
          · exact Finset.disjoint_left.mp hT_disj_FU hmem
              (Finset.mem_union_left _ (Finset.mem_union_right _ ((hrep_in i).2.1 ⟨by omega, h1⟩)))
          · by_cases h2 : i.val < 12
            · exact Finset.disjoint_left.mp hT_disj_FU hmem
                (Finset.mem_union_right _ ((hrep_in i).2.2.1 ⟨by omega, h2⟩))
            · have hiI := (hrep_in i).2.2.2.2 (by omega)
              exact (Finset.mem_sdiff.mp hiI).2 (Finset.mem_union_right _ hmem)
      · intro h1213
        exact (Finset.mem_filter.mp ((hrep_in i).2.2.2.1 (by omega))).2
    vert_bij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by
      rw [hG.card_eq, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]⟩ }⟩
  -- Injectivity of `vert_bij` across the 6 pairwise-disjoint `g`-invariant blocks
  let blk : Fin 3 ⊕ (Fin 32 × Fin 3) → Fin 6
    | Sum.inl _ => 0
    | Sum.inr (i, _) =>
      if i.val < 4 then 1 else if i.val < 8 then 2 else if i.val < 12 then 3
      else if i.val < 14 then 4 else 5
  let eval : Fin 3 ⊕ (Fin 32 × Fin 3) → V
    | Sum.inl r => fixF r
    | Sum.inr (i, s) => (g ^ s.val) (repF i)
  let blkSet : Fin 6 → Finset V
    | 0 => Fset
    | 1 => U0
    | 2 => U1
    | 3 => U2
    | 4 => Tset
    | 5 => Iset
  have heval_in : ∀ x, eval x ∈ blkSet (blk x) := by
    rintro (r | ⟨i, s⟩)
    · fin_cases r <;> simp [blk, blkSet, eval, fixF, Fset]
    · dsimp only [blk, eval]
      split_ifs with h0 h1 h2 h3
      · exact hpow_cl (hU_cl hv0_fix hv1_fix hv2_fix) _ ((hrep_in i).1 h0) s
      · exact hpow_cl (hU_cl hv1_fix hv0_fix hv2_fix) _ ((hrep_in i).2.1 ⟨by omega, h1⟩) s
      · exact hpow_cl (hU_cl hv2_fix hv0_fix hv1_fix) _ ((hrep_in i).2.2.1 ⟨by omega, h2⟩) s
      · exact hpow_cl hT_cl _ ((hrep_in i).2.2.2.1 ⟨by omega, h3⟩) s
      · exact hpow_cl hI_cl _ ((hrep_in i).2.2.2.2 (by omega)) s
  have hF_U0 : Disjoint Fset U0 :=
    hF_disj_U.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
  have hF_U1 : Disjoint Fset U1 :=
    hF_disj_U.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)
  have hF_U2 : Disjoint Fset U2 := hF_disj_U.mono_right Finset.subset_union_right
  have hT_F : Disjoint Fset Tset :=
    hT_disj_FU.symm.mono_left
      (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hT_U0 : Disjoint U0 Tset :=
    hT_disj_FU.symm.mono_left
      (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hT_U1 : Disjoint U1 Tset :=
    hT_disj_FU.symm.mono_left (Finset.subset_union_right.trans Finset.subset_union_left)
  have hT_U2 : Disjoint U2 Tset := hT_disj_FU.symm.mono_left Finset.subset_union_right
  have hI_disj : Disjoint (Fset ∪ U0 ∪ U1 ∪ U2 ∪ Tset) Iset := Finset.disjoint_sdiff
  have hblk_disj : ∀ b₁ b₂ : Fin 6, b₁ < b₂ → Disjoint (blkSet b₁) (blkSet b₂) := by
    intro b₁ b₂ hlt
    match b₁, b₂ with
    | 0, 1 => exact hF_U0
    | 0, 2 => exact hF_U1
    | 0, 3 => exact hF_U2
    | 0, 4 => exact hT_F
    | 0, 5 => exact hI_disj.mono_left (Finset.subset_union_left.trans
        (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
    | 1, 2 => exact hD01
    | 1, 3 => exact hD02
    | 1, 4 => exact hT_U0
    | 1, 5 => exact hI_disj.mono_left (Finset.subset_union_right.trans
        (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
    | 2, 3 => exact hD12
    | 2, 4 => exact hT_U1
    | 2, 5 => exact hI_disj.mono_left (Finset.subset_union_right.trans
        (Finset.subset_union_left.trans Finset.subset_union_left))
    | 3, 4 => exact hT_U2
    | 3, 5 => exact hI_disj.mono_left (Finset.subset_union_right.trans Finset.subset_union_left)
    | 4, 5 => exact hI_disj.mono_left Finset.subset_union_right
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 =>
      exact absurd hlt (by decide)
  have hblk_eq : ∀ x₁ x₂, eval x₁ = eval x₂ → blk x₁ = blk x₂ := by
    intro x₁ x₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.disjoint_left.mp (hblk_disj _ _ hlt) (heval_in x₁) (heq ▸ heval_in x₂)
    · exact Finset.disjoint_left.mp (hblk_disj _ _ hgt) (heval_in x₂) (heq.symm ▸ heval_in x₁)
  intro x₁ x₂ heq
  have hb := hblk_eq x₁ x₂ heq
  rcases x₁ with r₁ | ⟨i₁, s₁⟩ <;> rcases x₂ with r₂ | ⟨i₂, s₂⟩
  · congr 1
    fin_cases r₁ <;> fin_cases r₂ <;> dsimp only [eval, fixF] at heq
    · rfl
    · exact absurd heq h01ne
    · exact absurd heq h02ne
    · exact absurd heq.symm h01ne
    · rfl
    · exact absurd heq h12ne
    · exact absurd heq.symm h02ne
    · exact absurd heq.symm h12ne
    · rfl
  · exfalso; dsimp [blk] at hb; split_ifs at hb <;> simp at hb
  · exfalso; dsimp [blk] at hb; split_ifs at hb <;> simp at hb
  · dsimp [blk] at hb; dsimp [eval] at heq
    by_cases h0 : i₁.val < 4
    · have h0' : i₂.val < 4 := by
        split_ifs at hb <;> first | assumption | exact absurd hb (by decide)
      simp only [repF, h0, h0', ↓reduceDIte] at heq
      obtain ⟨hi, hs⟩ := hu0d ⟨i₁.val, h0⟩ ⟨i₂.val, h0'⟩ s₁ s₂ heq
      have hi' : i₁ = i₂ := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) hi)
      exact congrArg Sum.inr (Prod.ext hi' hs)
    · by_cases h1 : i₁.val < 8
      · have h1' : ¬ i₂.val < 4 ∧ i₂.val < 8 := by
          split_ifs at hb <;> first | exact ⟨‹_›, ‹_›⟩ | exact absurd hb (by decide)
        simp only [repF, h0, h1, h1'.1, h1'.2, ↓reduceDIte] at heq
        obtain ⟨hi, hs⟩ := hu1d ⟨i₁.val - 4, by omega⟩ ⟨i₂.val - 4, by omega⟩ s₁ s₂ heq
        have hi' : i₁ = i₂ := Fin.ext (by have := congrArg Fin.val hi; dsimp at this; omega)
        exact congrArg Sum.inr (Prod.ext hi' hs)
      · by_cases h2 : i₁.val < 12
        · have h2' : ¬ i₂.val < 4 ∧ ¬ i₂.val < 8 ∧ i₂.val < 12 := by
            split_ifs at hb <;> first | exact ⟨‹_›, ‹_›, ‹_›⟩ | exact absurd hb (by decide)
          simp only [repF, h0, h1, h2, h2'.1, h2'.2.1, h2'.2.2, ↓reduceDIte] at heq
          obtain ⟨hi, hs⟩ := hu2d ⟨i₁.val - 8, by omega⟩ ⟨i₂.val - 8, by omega⟩ s₁ s₂ heq
          have hi' : i₁ = i₂ := Fin.ext (by have := congrArg Fin.val hi; dsimp at this; omega)
          exact congrArg Sum.inr (Prod.ext hi' hs)
        · by_cases h3 : i₁.val < 14
          · have h3' : ¬ i₂.val < 4 ∧ ¬ i₂.val < 8 ∧ ¬ i₂.val < 12 ∧ i₂.val < 14 := by
              split_ifs at hb <;> first | exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩ | exact absurd hb (by decide)
            simp only [repF, h0, h1, h2, h3, h3'.1, h3'.2.1, h3'.2.2.1, h3'.2.2.2, ↓reduceDIte,
              g_pow_eq_iterate] at heq
            obtain ⟨hi, hs⟩ := htRd ⟨i₁.val - 12, by omega⟩ ⟨i₂.val - 12, by omega⟩ s₁ s₂ heq
            have hi' : i₁ = i₂ := Fin.ext (by have := congrArg Fin.val hi; dsimp at this; omega)
            exact congrArg Sum.inr (Prod.ext hi' hs)
          · have h4' : ¬ i₂.val < 4 ∧ ¬ i₂.val < 8 ∧ ¬ i₂.val < 12 ∧ ¬ i₂.val < 14 := by
              split_ifs at hb <;> first | exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩ | exact absurd hb (by decide)
            simp only [repF, h0, h1, h2, h3, h4'.1, h4'.2.1, h4'.2.2.1, h4'.2.2.2, ↓reduceDIte,
              g_pow_eq_iterate] at heq
            obtain ⟨hi, hs⟩ := hiRd ⟨i₁.val - 14, by omega⟩ ⟨i₂.val - 14, by omega⟩ s₁ s₂ heq
            have hi' : i₁ = i₂ := Fin.ext (by have := congrArg Fin.val hi; dsimp at this; omega)
            exact congrArg Sum.inr (Prod.ext hi' hs)

/-! ### Section 2: Quotient Matrix `Q`, `CardRowDeg`, `CardFix`, `CnSelf`, Unique `t_2`, and `QSq` -/

section Case2Algebra

variable {g : G ≃g G} (F : Case2Frame G g)

/-- Vertex `(i, s)` in size-`3` orbit `i : Fin 32`, shift `s : Fin 3`. -/
def Case2Frame.orbVert (i : Fin 32) (s : Fin 3) : V :=
  (g ^ s.val) (F.rep i)

/-- The `3`-vertex `g`-orbit `orb(i) = {g^s (rep i) | s ∈ Fin 3}`. -/
def Case2Frame.orb (i : Fin 32) : Finset V :=
  Finset.univ.image (F.orbVert i)

/-- Quotient matrix entry `Q[i, j] = |N(rep i) ∩ orb(j)| ∈ {0, 1, 2, 3}`. -/
def Case2Frame.Q (i j : Fin 32) : ℕ :=
  (G.neighborFinset (F.orbVert i 0) ∩ F.orb j).card

/-- Neighborhood block `U_r` (`r ∈ Fin 3`, `4` orbits each). -/
def uBlock (r : Fin 3) : Finset (Fin 32) :=
  Finset.univ.filter fun i : Fin 32 => i.val / 4 = r.val

/-- Triangle-orbit block `T = {12, 13}`. -/
def tBlock : Finset (Fin 32) := {12, 13}

/-- Independent outer-orbit block `I = {14..31}`. -/
def iBlock : Finset (Fin 32) :=
  Finset.univ.filter fun i : Fin 32 => 14 ≤ i.val

/-- The `19`-orbit set `W = T ∪ (I \ {14}) = {12, 13, 15..31}`. -/
def wSet : Finset (Fin 32) :=
  Finset.univ.filter fun i : Fin 32 => i.val = 12 ∨ i.val = 13 ∨ 15 ≤ i.val

/-- Number of fixed vertices adjacent to orbit `i` (`1` on `U`, `0` on `T ∪ I`). -/
def fixDeg (i : Fin 32) : ℕ := if i.val < 12 then 1 else 0

/-- Number of fixed vertices adjacent to both orbit `i` and orbit `j` (`1` iff same `U_r`). -/
def fixC (i j : Fin 32) : ℕ := if i.val < 12 ∧ j.val < 12 ∧ i.val / 4 = j.val / 4 then 1 else 0

lemma Case2Frame.orbVert_inj {i j : Fin 32} {r s : Fin 3}
    (h : F.orbVert i r = F.orbVert j s) : i = j ∧ r = s := by
  have h' := F.vert_bij.1 (a₁ := Sum.inr (i, r)) (a₂ := Sum.inr (j, s)) h
  exact Prod.mk.inj (Sum.inr.inj h')

lemma Case2Frame.fix_inj {r s : Fin 3} (h : F.fix r = F.fix s) : r = s :=
  Sum.inl.inj (F.vert_bij.1 (a₁ := Sum.inl r) (a₂ := Sum.inl s) h)

lemma Case2Frame.fix_ne_orbVert (r : Fin 3) (i : Fin 32) (s : Fin 3) :
    F.fix r ≠ F.orbVert i s := fun h => by
  have h' := F.vert_bij.1 (a₁ := Sum.inl r) (a₂ := Sum.inr (i, s)) h
  simp at h'

lemma Case2Frame.orb_card (i : Fin 32) : (F.orb i).card = 3 := by
  rw [Case2Frame.orb, Finset.card_image_of_injective _ (fun _ _ h => (F.orbVert_inj h).2),
    Finset.card_univ, Fintype.card_fin]

lemma Case2Frame.orb_disjoint {i j : Fin 32} (hij : i ≠ j) : Disjoint (F.orb i) (F.orb j) := by
  rw [Finset.disjoint_left]; intro w h1 h2
  obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨s₂, _, h⟩ := Finset.mem_image.mp h2
  exact hij (F.orbVert_inj h).1.symm

lemma Case2Frame.fix_adj_orbVert (r : Fin 3) (i : Fin 32) (s : Fin 3) :
    G.Adj (F.fix r) (F.orbVert i s) ↔ i.val / 4 = r.val := by
  have hgfix : ∀ k : ℕ, (g ^ k) (F.fix r) = F.fix r := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ']; change g ((g ^ k) (F.fix r)) = _; rw [ih, F.fix_fixed]
  rw [← F.rep_fix_adj r i]
  change G.Adj (F.fix r) ((g ^ s.val) (F.rep i)) ↔ _
  conv_lhs => rw [← hgfix s.val]
  exact (g ^ s.val).map_rel_iff

lemma Case2Frame.Q_eq_filter_card (i j : Fin 32) :
    F.Q i j = (Finset.univ.filter fun s : Fin 3 => G.Adj (F.orbVert i 0) (F.orbVert j s)).card := by
  rw [Case2Frame.Q]
  refine (Finset.card_bij (fun s _ => F.orbVert j s) ?_
    (fun _ _ _ _ h => (F.orbVert_inj h).2) ?_).symm
  · intro s hs
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (Finset.mem_filter.mp hs).2,
       Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · intro w hw
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
    exact ⟨s, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1⟩, rfl⟩

lemma Case2Frame.Q_shift_inv (i j : Fin 32) (r : Fin 3) :
    (G.neighborFinset (F.orbVert i r) ∩ F.orb j).card = F.Q i j := by
  rw [F.Q_eq_filter_card]
  refine (Finset.card_bij (fun s _ => F.orbVert j (s + r)) ?_
    (fun _ _ _ _ h => add_right_cancel (F.orbVert_inj h).2) ?_).symm
  · intro s hs
    have hadj := (g_pow_shift_adj_fin3 F.hg3 0 s r (F.rep i) (F.rep j)).mp (Finset.mem_filter.mp hs).2
    rw [zero_add] at hadj
    exact Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · intro w hw
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
    have hadj := (g_pow_shift_adj_fin3 F.hg3 r s (-r) (F.rep i) (F.rep j)).mp
      ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1)
    rw [add_neg_cancel] at hadj
    refine ⟨s + -r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
    simp [Case2Frame.orbVert, add_assoc]

lemma Case2Frame.Q_symm (i j : Fin 32) : F.Q i j = F.Q j i := by
  rw [F.Q_eq_filter_card, F.Q_eq_filter_card]
  refine Finset.card_bij (fun s _ => -s) ?_ (fun _ _ _ _ h => neg_inj.mp h) ?_
  · intro s hs
    have hadj := (g_pow_shift_adj_fin3 F.hg3 0 s (-s) (F.rep i) (F.rep j)).mp
      (Finset.mem_filter.mp hs).2
    rw [zero_add, add_neg_cancel] at hadj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩
  · intro s hs
    refine ⟨-s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, neg_neg s⟩
    have hadj := (g_pow_shift_adj_fin3 F.hg3 0 s (-s) (F.rep j) (F.rep i)).mp
      (Finset.mem_filter.mp hs).2
    rw [zero_add, add_neg_cancel] at hadj
    exact hadj.symm

lemma Case2Frame.Q_le_three (i j : Fin 32) : F.Q i j ≤ 3 :=
  calc F.Q i j = (G.neighborFinset (F.orbVert i 0) ∩ F.orb j).card := rfl
    _ ≤ (F.orb j).card := Finset.card_le_card Finset.inter_subset_right
    _ = 3 := F.orb_card j

private lemma fin3_ne_cases {r s : Fin 3} (h : r ≠ s) : s = r + 1 ∨ s = r + 2 := by
  revert r s h; decide

private lemma fin3_eq_two_of_ne {s : Fin 3} (h0 : (0 : Fin 3) ≠ s) (h1 : (1 : Fin 3) ≠ s) :
    s = 2 := by
  revert s h0 h1; decide

lemma Case2Frame.orbVert_adj_self (i : Fin 32) {r s : Fin 3} :
    G.Adj (F.orbVert i r) (F.orbVert i s) ↔ (i.val = 12 ∨ i.val = 13) ∧ r ≠ s := by
  constructor
  · intro hadj
    have hrs : r ≠ s := fun h => G.loopless.irrefl _ (h ▸ hadj)
    refine ⟨?_, hrs⟩
    rw [← F.rep_t_iff i]
    rcases fin3_ne_cases hrs with rfl | rfl
    · have h := (g_pow_shift_adj_fin3 F.hg3 r (r + 1) (-r) (F.rep i) (F.rep i)).mp hadj
      have h1 : r + 1 + -r = 1 := by fin_cases r <;> decide
      have h0 : r + -r = 0 := by fin_cases r <;> decide
      rw [h0, h1] at h; simpa using h
    · have h := (g_pow_shift_adj_fin3 F.hg3 r (r + 2) (-(r + 2)) (F.rep i) (F.rep i)).mp hadj
      have h1 : r + -(r + 2) = 1 := by fin_cases r <;> decide
      have h0 : r + 2 + -(r + 2) = 0 := by fin_cases r <;> decide
      rw [h0, h1] at h; simpa using h.symm
  · rintro ⟨ht, hrs⟩
    have hadj0 : G.Adj (F.rep i) (g (F.rep i)) := (F.rep_t_iff i).mpr ht
    rcases fin3_ne_cases hrs with rfl | rfl
    · have h := (g_pow_shift_adj_fin3 F.hg3 0 1 r (F.rep i) (F.rep i)).mp (by simpa using hadj0)
      simpa [Case2Frame.orbVert, add_comm] using h
    · have h := (g_pow_shift_adj_fin3 F.hg3 0 1 (r + 2) (F.rep i) (F.rep i)).mp (by simpa using hadj0)
      have heq : 1 + (r + 2) = r := by fin_cases r <;> decide
      rw [zero_add, heq] at h; exact h.symm

lemma Case2Frame.Q_diag (i : Fin 32) :
    F.Q i i = if i.val = 12 ∨ i.val = 13 then 2 else 0 := by
  rw [F.Q_eq_filter_card]
  by_cases ht : i.val = 12 ∨ i.val = 13
  · rw [ite_eq_left ht]
    have hEq : (Finset.univ.filter fun s : Fin 3 => G.Adj (F.orbVert i 0) (F.orbVert i s)) =
        Finset.univ.filter fun s : Fin 3 => (0 : Fin 3) ≠ s := by
      ext s; simp [F.orbVert_adj_self i, ht]
    rw [hEq]; decide
  · rw [ite_eq_right ht]
    have hEq : (Finset.univ.filter fun s : Fin 3 => G.Adj (F.orbVert i 0) (F.orbVert i s)) = ∅ := by
      ext s; simp [F.orbVert_adj_self i, ht]
    rw [hEq]; rfl

lemma Case2Frame.univ_partition :
    (Finset.univ : Finset V) =
      (Finset.univ.image F.fix) ∪ (Finset.univ : Finset (Fin 32)).biUnion F.orb := by
  ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Case2Frame.orb, true_and, true_iff]
  obtain ⟨x, rfl⟩ := F.vert_bij.2 v
  rcases x with r | ⟨i, s⟩
  · exact Or.inl ⟨r, rfl⟩
  · exact Or.inr ⟨i, s, rfl⟩

lemma Case2Frame.card_eq_fix_add_orbs (S : Finset V) :
    S.card = (S ∩ Finset.univ.image F.fix).card + ∑ j : Fin 32, (S ∩ F.orb j).card := by
  have hdisjF : Disjoint (Finset.univ.image F.fix) ((Finset.univ : Finset (Fin 32)).biUnion F.orb) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hi
    exact F.fix_ne_orbVert r i s hs.symm
  have hpw : ((Finset.univ : Finset (Fin 32)) : Set (Fin 32)).PairwiseDisjoint
      (fun j => S ∩ F.orb j) := fun _ _ _ _ hne =>
    (F.orb_disjoint hne).mono Finset.inter_subset_right Finset.inter_subset_right
  calc S.card = (S ∩ Finset.univ).card := by simp
    _ = (S ∩ (Finset.univ.image F.fix ∪ (Finset.univ : Finset (Fin 32)).biUnion F.orb)).card := by
        rw [← F.univ_partition]
    _ = (S ∩ Finset.univ.image F.fix).card +
          (S ∩ (Finset.univ : Finset (Fin 32)).biUnion F.orb).card := by
        rw [Finset.inter_union_distrib_left,
          Finset.card_union_of_disjoint (hdisjF.mono Finset.inter_subset_right Finset.inter_subset_right)]
    _ = (S ∩ Finset.univ.image F.fix).card + ∑ j : Fin 32, (S ∩ F.orb j).card := by
        rw [Finset.inter_biUnion, Finset.card_biUnion hpw]

lemma Case2Frame.neighbor_fix_card (i : Fin 32) (s : Fin 3) :
    (G.neighborFinset (F.orbVert i s) ∩ Finset.univ.image F.fix).card = fixDeg i := by
  have hbij : (G.neighborFinset (F.orbVert i s) ∩ Finset.univ.image F.fix).card =
      (Finset.univ.filter fun r : Fin 3 => i.val / 4 = r.val).card := by
    refine (Finset.card_bij (fun r _ => F.fix r) ?_ (fun _ _ _ _ h => F.fix_inj h) ?_).symm
    · intro r hr
      exact Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
            ((F.fix_adj_orbVert r i s).mpr (Finset.mem_filter.mp hr).2).symm,
         Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · intro w hw
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (F.fix_adj_orbVert r i s).mp ((SimpleGraph.mem_neighborFinset G _ _).mp
          (Finset.mem_inter.mp hw).1).symm⟩, rfl⟩
  rw [hbij, fixDeg]
  by_cases h12 : i.val < 12
  · rw [ite_eq_left h12]
    refine Finset.card_eq_one.mpr ⟨⟨i.val / 4, by omega⟩, ?_⟩
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  · rw [ite_eq_right h12, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro r hr; have := (Finset.mem_filter.mp hr).2; omega

/-- **Row-Degree Equation (`CardRowDeg(i)`):** `fixDeg i + ∑ j, Q[i, j] = 14`. -/
theorem Case2Frame.cardRowDeg (i : Fin 32) :
    fixDeg i + ∑ j : Fin 32, F.Q i j = 14 := by
  have h := F.card_eq_fix_add_orbs (G.neighborFinset (F.orbVert i 0))
  rw [F.hG.srg.deg, F.neighbor_fix_card i 0] at h
  exact h.symm

/-- **Fixed-Vertex Common-Neighbor Equation (`CardFix(r, i)`):**
every `u ∈ U` has `∑_{j ∈ U_r} Q[u, j] = 1`, and every `x ∈ T ∪ I` has `∑_{j ∈ U_r} Q[x, j] = 2`. -/
theorem Case2Frame.cardFix (r : Fin 3) (i : Fin 32) :
    ∑ j ∈ uBlock r, F.Q i j = if i.val < 12 then 1 else 2 := by
  have hne : F.fix r ≠ F.orbVert i 0 := F.fix_ne_orbVert r i 0
  have hcn_split := F.card_eq_fix_add_orbs (G.neighborFinset (F.fix r) ∩ G.neighborFinset (F.orbVert i 0))
  -- Count fixed common neighbors of `F.fix r` and `F.orbVert i 0`
  have hfix_part : (G.neighborFinset (F.fix r) ∩ G.neighborFinset (F.orbVert i 0) ∩
      Finset.univ.image F.fix).card = if i.val < 12 ∧ i.val / 4 ≠ r.val then 1 else 0 := by
    have hbij : (G.neighborFinset (F.fix r) ∩ G.neighborFinset (F.orbVert i 0) ∩
        Finset.univ.image F.fix).card =
        (Finset.univ.filter fun s : Fin 3 => s ≠ r ∧ i.val / 4 = s.val).card := by
      refine (Finset.card_bij (fun s _ => F.fix s) ?_ (fun _ _ _ _ h => F.fix_inj h) ?_).symm
      · intro s hs
        rcases (Finset.mem_filter.mp hs).2 with ⟨hsr, his⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr (F.fix_adj r s hsr.symm),
           (SimpleGraph.mem_neighborFinset G _ _).mpr ((F.fix_adj_orbVert s i 0).mpr his).symm⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · intro w hw
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
        rcases Finset.mem_inter.mp (Finset.mem_inter.mp hw).1 with ⟨hrw, hiw⟩
        exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => G.loopless.irrefl _ (h ▸ (SimpleGraph.mem_neighborFinset G _ _).mp hrw),
          (F.fix_adj_orbVert s i 0).mp ((SimpleGraph.mem_neighborFinset G _ _).mp hiw).symm⟩, rfl⟩
    rw [hbij]
    by_cases hc : i.val < 12 ∧ i.val / 4 ≠ r.val
    · rw [ite_eq_left hc]
      refine Finset.card_eq_one.mpr ⟨⟨i.val / 4, by omega⟩, ?_⟩
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      exact ⟨fun h => h.2.symm, fun h => ⟨fun hsr => hc.2 (h.symm.trans (congrArg Fin.val hsr)), h.symm⟩⟩
    · rw [ite_eq_right hc, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs; rcases (Finset.mem_filter.mp hs).2 with ⟨hsr, his⟩
      exact hc ⟨by omega, fun h => hsr (Fin.ext (his.symm.trans h))⟩
  -- Orbit terms vanish outside `uBlock r` and equal `F.Q i j` on `uBlock r`
  have horb_sum : ∑ j : Fin 32,
      (G.neighborFinset (F.fix r) ∩ G.neighborFinset (F.orbVert i 0) ∩ F.orb j).card =
      ∑ j ∈ uBlock r, F.Q i j := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 32)))
      (p := fun j => j.val / 4 = r.val)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin 32 => ¬ j.val / 4 = r.val),
        (G.neighborFinset (F.fix r) ∩ G.neighborFinset (F.orbVert i 0) ∩ F.orb j).card = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
      have hfw : G.Adj (F.fix r) (F.orbVert j s) :=
        (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hw).1).1
      exact (Finset.mem_filter.mp hj).2 ((F.fix_adj_orbVert r j s).mp hfw)
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hsub : F.orb j ⊆ G.neighborFinset (F.fix r) := by
      intro w hw; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hw
      exact (SimpleGraph.mem_neighborFinset G _ _).mpr
        ((F.fix_adj_orbVert r j s).mpr (Finset.mem_filter.mp hj).2)
    have hEq : G.neighborFinset (F.fix r) ∩ G.neighborFinset (F.orbVert i 0) ∩ F.orb j =
        G.neighborFinset (F.orbVert i 0) ∩ F.orb j := by
      ext w; simp only [Finset.mem_inter]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h2, h3⟩, fun ⟨h2, h3⟩ => ⟨⟨hsub h3, h2⟩, h3⟩⟩
    rw [hEq]; rfl
  rw [hfix_part, horb_sum] at hcn_split
  by_cases hir : i.val / 4 = r.val
  · have hadj : G.Adj (F.fix r) (F.orbVert i 0) := (F.fix_adj_orbVert r i 0).mpr hir
    rw [F.hG.srg.adj_common hadj] at hcn_split
    have hlt : i.val < 12 := by omega
    simp only [hlt, hir, ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add] at hcn_split ⊢
    exact hcn_split.symm
  · have hna : ¬ G.Adj (F.fix r) (F.orbVert i 0) := fun h => hir ((F.fix_adj_orbVert r i 0).mp h)
    rw [F.hG.srg.nonadj_common hne hna] at hcn_split
    by_cases hlt : i.val < 12
    · simp only [hlt, hir, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hcn_split ⊢; omega
    · simp only [hlt, false_and, ↓reduceIte, zero_add] at hcn_split ⊢; exact hcn_split.symm

lemma Case2Frame.Q_pos_of_adj {i j : Fin 32} (h : G.Adj (F.rep i) (F.rep j)) :
    1 ≤ F.Q i j := by
  rw [F.Q_eq_filter_card]
  exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Case2Frame.orbVert] using h⟩⟩

lemma Case2Frame.Q_uBlock_unique {r : Fin 3} {i j : Fin 32}
    (hi : i.val < 12) (hj : j ∈ uBlock r) (hq : 1 ≤ F.Q i j) :
    F.Q i j = 1 ∧ ∀ j' ∈ uBlock r, j' ≠ j → F.Q i j' = 0 := by
  have hsum := F.cardFix r i
  rw [ite_eq_left hi, ← Finset.add_sum_erase _ _ hj] at hsum
  have hrest : ∑ j' ∈ (uBlock r).erase j, F.Q i j' = 0 := by omega
  refine ⟨by omega, fun j' hj' hne => ?_⟩
  exact (Finset.sum_eq_zero_iff.mp hrest) j' (Finset.mem_erase.mpr ⟨hne, hj'⟩)

lemma Case2Frame.Q_u_internal (r : Fin 3) :
    let a : Fin 32 := ⟨4 * r.val, by omega⟩
    let b : Fin 32 := ⟨4 * r.val + 1, by omega⟩
    let c : Fin 32 := ⟨4 * r.val + 2, by omega⟩
    let d : Fin 32 := ⟨4 * r.val + 3, by omega⟩
    F.Q a b = 1 ∧ F.Q c d = 1 ∧
      F.Q a c = 0 ∧ F.Q a d = 0 ∧ F.Q b c = 0 ∧ F.Q b d = 0 := by
  intro a b c d
  have ha_m : a ∈ uBlock r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [a]; omega⟩
  have hb_m : b ∈ uBlock r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [b]; omega⟩
  have hc_m : c ∈ uBlock r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [c]; omega⟩
  have hd_m : d ∈ uBlock r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [d]; omega⟩
  obtain ⟨hab, hcd⟩ := F.rep_u_pair r
  have ha_u := F.Q_uBlock_unique (by dsimp [a]; omega) hb_m (F.Q_pos_of_adj hab)
  have hb_u := F.Q_uBlock_unique (by dsimp [b]; omega) ha_m (F.Q_pos_of_adj hab.symm)
  have hc_u := F.Q_uBlock_unique (by dsimp [c]; omega) hd_m (F.Q_pos_of_adj hcd)
  refine ⟨ha_u.1, hc_u.1,
    ha_u.2 c hc_m (by intro h; have := congrArg Fin.val h; dsimp [b, c] at this; omega),
    ha_u.2 d hd_m (by intro h; have := congrArg Fin.val h; dsimp [b, d] at this; omega),
    hb_u.2 c hc_m (by intro h; have := congrArg Fin.val h; dsimp [a, c] at this; omega),
    hb_u.2 d hd_m (by intro h; have := congrArg Fin.val h; dsimp [a, d] at this; omega)⟩

lemma Case2Frame.Q_u0_internal :
    F.Q 0 1 = 1 ∧ F.Q 2 3 = 1 ∧ F.Q 0 2 = 0 ∧ F.Q 0 3 = 0 ∧ F.Q 1 2 = 0 ∧ F.Q 1 3 = 0 :=
  F.Q_u_internal 0

lemma Case2Frame.Q_u1_internal :
    F.Q 4 5 = 1 ∧ F.Q 6 7 = 1 ∧ F.Q 4 6 = 0 ∧ F.Q 4 7 = 0 ∧ F.Q 5 6 = 0 ∧ F.Q 5 7 = 0 :=
  F.Q_u_internal 1

private lemma fin3_shift_inter_card (S : Finset (Fin 3)) :
    2 * (S.filter fun s => s - 1 ∈ S).card = S.card * (S.card - 1) := by
  have hcard : ∀ (p : Fin 3 → Prop) [DecidablePred p],
      (Finset.univ.filter p).card =
        (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) := by
    intro p _
    rw [Finset.card_filter, Fin.sum_univ_three]
  have hS : S.card = (if (0 : Fin 3) ∈ S then 1 else 0) +
      (if (1 : Fin 3) ∈ S then 1 else 0) + (if (2 : Fin 3) ∈ S then 1 else 0) := by
    have hEq : S = Finset.univ.filter (fun s : Fin 3 => s ∈ S) := by ext s; simp
    conv_lhs => rw [hEq]
    exact hcard (fun s => s ∈ S)
  have hF : (S.filter fun s => s - 1 ∈ S).card =
      (if (0 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S then 1 else 0) +
      (if (1 : Fin 3) ∈ S ∧ (0 : Fin 3) ∈ S then 1 else 0) +
      (if (2 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S then 1 else 0) := by
    have hEq : (S.filter fun s => s - 1 ∈ S) =
        Finset.univ.filter (fun s : Fin 3 => s ∈ S ∧ s - 1 ∈ S) := by
      ext s; simp
    rw [hEq, hcard]
    rfl
  rw [hS, hF]
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h0, h1, h2]

/-- **Self Common-Neighbor Equation (`CnSelf(i)`):**
`2 * fixDeg i + Q[i, i] + ∑_{j ≠ i} Q[i, j] * (Q[i, j] - 1) = if i ∈ T then 2 else 4`. -/
theorem Case2Frame.cnSelf (i : Fin 32) :
    2 * fixDeg i + F.Q i i + ∑ j ∈ Finset.univ.erase i, F.Q i j * (F.Q i j - 1) =
      if i.val = 12 ∨ i.val = 13 then 2 else 4 := by
  have hne : F.orbVert i 0 ≠ F.orbVert i 1 := fun h => absurd (F.orbVert_inj h).2 (by decide)
  have hcn := F.card_eq_fix_add_orbs
    (G.neighborFinset (F.orbVert i 0) ∩ G.neighborFinset (F.orbVert i 1))
  -- Fixed common neighbors of `orbVert i 0` and `orbVert i 1` = `fixDeg i`
  have hfix_eq : (G.neighborFinset (F.orbVert i 0) ∩ G.neighborFinset (F.orbVert i 1) ∩
      Finset.univ.image F.fix).card = fixDeg i := by
    have hEq : G.neighborFinset (F.orbVert i 0) ∩ G.neighborFinset (F.orbVert i 1) ∩
        Finset.univ.image F.fix = G.neighborFinset (F.orbVert i 0) ∩ Finset.univ.image F.fix := by
      ext w; simp only [Finset.mem_inter]
      refine ⟨fun ⟨⟨h0, _⟩, hf⟩ => ⟨h0, hf⟩, fun ⟨h0, hf⟩ => ⟨⟨h0, ?_⟩, hf⟩⟩
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hf
      exact (SimpleGraph.mem_neighborFinset G _ _).mpr
        ((F.fix_adj_orbVert r i 1).mpr ((F.fix_adj_orbVert r i 0).mp
          ((SimpleGraph.mem_neighborFinset G _ _).mp h0).symm)).symm
    rw [hEq, F.neighbor_fix_card i 0]
  -- Self-orbit common neighbors of `orbVert i 0` and `orbVert i 1`: `1` if `i ∈ T`, `0` otherwise
  have hself_eq : 2 * (G.neighborFinset (F.orbVert i 0) ∩ G.neighborFinset (F.orbVert i 1) ∩
      F.orb i).card = F.Q i i := by
    rw [F.Q_diag]
    by_cases ht : i.val = 12 ∨ i.val = 13
    · rw [ite_eq_left ht]
      have h1 : G.neighborFinset (F.orbVert i 0) ∩ G.neighborFinset (F.orbVert i 1) ∩ F.orb i =
          {F.orbVert i 2} := by
        ext w; simp only [Finset.mem_inter, Case2Frame.orb, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h0, h1⟩, s, rfl⟩
          have hs0 : (0 : Fin 3) ≠ s :=
            ((F.orbVert_adj_self i).mp ((SimpleGraph.mem_neighborFinset G _ _).mp h0)).2
          have hs1 : (1 : Fin 3) ≠ s :=
            ((F.orbVert_adj_self i).mp ((SimpleGraph.mem_neighborFinset G _ _).mp h1)).2
          have hs2 : s = 2 := fin3_eq_two_of_ne hs0 hs1
          rw [hs2]
        · rintro rfl
          exact ⟨⟨(SimpleGraph.mem_neighborFinset G _ _).mpr ((F.orbVert_adj_self i).mpr ⟨ht, by decide⟩),
            (SimpleGraph.mem_neighborFinset G _ _).mpr ((F.orbVert_adj_self i).mpr ⟨ht, by decide⟩)⟩,
            2, rfl⟩
      rw [h1, Finset.card_singleton]
    · rw [ite_eq_right ht]
      have h0 : G.neighborFinset (F.orbVert i 0) ∩ G.neighborFinset (F.orbVert i 1) ∩ F.orb i = ∅ := by
        ext w; simp only [Finset.mem_inter, Case2Frame.orb, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨h0, _⟩, s, rfl⟩
        exact ht ((F.orbVert_adj_self i).mp ((SimpleGraph.mem_neighborFinset G _ _).mp h0)).1
      rw [h0, Finset.card_empty]
  -- Off-diagonal orbit `j ≠ i`: `2 * |N(i, 0) ∩ N(i, 1) ∩ orb(j)| = Q[i, j] * (Q[i, j] - 1)`
  have hoff_eq : ∀ j : Fin 32,
      2 * (G.neighborFinset (F.orbVert i 0) ∩ G.neighborFinset (F.orbVert i 1) ∩ F.orb j).card =
        F.Q i j * (F.Q i j - 1) := by
    intro j
    let S : Finset (Fin 3) := Finset.univ.filter fun s : Fin 3 => G.Adj (F.orbVert i 0) (F.orbVert j s)
    have hbij : (G.neighborFinset (F.orbVert i 0) ∩ G.neighborFinset (F.orbVert i 1) ∩ F.orb j).card =
        (S.filter fun s => s - 1 ∈ S).card := by
      refine (Finset.card_bij (fun s _ => F.orbVert j s) ?_
        (fun _ _ _ _ h => (F.orbVert_inj h).2) ?_).symm
      · intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hs0, hs1⟩
        have h0 : G.Adj (F.orbVert i 0) (F.orbVert j s) := (Finset.mem_filter.mp hs0).2
        have h1' := (g_pow_shift_adj_fin3 F.hg3 0 (s - 1) 1 (F.rep i) (F.rep j)).mp
          (Finset.mem_filter.mp hs1).2
        have h1 : G.Adj (F.orbVert i 1) (F.orbVert j s) := by
          simpa [Case2Frame.orbVert] using h1'
        exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr h0,
           (SimpleGraph.mem_neighborFinset G _ _).mpr h1⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · intro w hw
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
        rcases Finset.mem_inter.mp (Finset.mem_inter.mp hw).1 with ⟨h0, h1⟩
        have ha0 : G.Adj (F.orbVert i 0) (F.orbVert j s) := (SimpleGraph.mem_neighborFinset G _ _).mp h0
        have ha1' := (g_pow_shift_adj_fin3 F.hg3 1 s (-1) (F.rep i) (F.rep j)).mp
          ((SimpleGraph.mem_neighborFinset G _ _).mp h1)
        have ha1 : G.Adj (F.orbVert i 0) (F.orbVert j (s - 1)) := by
          simpa [Case2Frame.orbVert, sub_eq_add_neg] using ha1'
        exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩⟩, rfl⟩
    rw [hbij, fin3_shift_inter_card S, F.Q_eq_filter_card]
  rw [hfix_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hcn
  have h2 := congrArg (2 * ·) hcn
  rw [mul_add, mul_add, hself_eq, Finset.mul_sum,
    Finset.sum_congr rfl fun j _ => hoff_eq j] at h2
  by_cases ht : i.val = 12 ∨ i.val = 13
  · rw [ite_eq_left ht]
    have hadj : G.Adj (F.orbVert i 0) (F.orbVert i 1) := (F.orbVert_adj_self i).mpr ⟨ht, by decide⟩
    rw [F.hG.srg.adj_common hadj] at h2; omega
  · rw [ite_eq_right ht]
    have hna : ¬ G.Adj (F.orbVert i 0) (F.orbVert i 1) := fun h => ht ((F.orbVert_adj_self i).mp h).1
    rw [F.hG.srg.nonadj_common hne hna] at h2; omega

lemma Case2Frame.Q_le_one_of_tBlock {i j : Fin 32} (hi : i.val = 12 ∨ i.val = 13) (hne : j ≠ i) :
    F.Q i j ≤ 1 := by
  have h := F.cnSelf i
  rw [ite_eq_left hi, F.Q_diag, ite_eq_left hi, fixDeg, ite_eq_right (by omega)] at h
  have hzero : ∑ k ∈ Finset.univ.erase i, F.Q i k * (F.Q i k - 1) = 0 := by omega
  have hj := Finset.sum_eq_zero_iff.mp hzero j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  have hle := F.Q_le_three i j
  interval_cases F.Q i j
  · omega
  · omega
  · norm_num at hj
  · norm_num at hj

lemma Case2Frame.Q_le_two (i j : Fin 32) : F.Q i j ≤ 2 := by
  by_cases hij : j = i
  · subst hij; rw [F.Q_diag]; split_ifs <;> omega
  · have h := F.cnSelf i
    have hterm : F.Q i j * (F.Q i j - 1) ≤ ∑ k ∈ Finset.univ.erase i, F.Q i k * (F.Q i k - 1) :=
      Finset.single_le_sum (f := fun k => F.Q i k * (F.Q i k - 1))
        (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)
    have hle := F.Q_le_three i j
    interval_cases F.Q i j
    · omega
    · omega
    · omega
    · split_ifs at h <;> omega

/-- Every `u ∈ U = U_0 ∪ U_1 ∪ U_2` has a unique `Q = 2` partner `t_2(u) ∈ I`, and `Q[u, l] ≤ 1`
for all `l ≠ t_2(u)`. -/
theorem Case2Frame.existsUnique_t2 {u : Fin 32} (hu : u.val < 12) :
    ∃! j : Fin 32, 14 ≤ j.val ∧ F.Q u j = 2 := by
  have h := F.cnSelf u
  rw [ite_eq_right (by omega), F.Q_diag, ite_eq_right (by omega), fixDeg, ite_eq_left hu] at h
  have hsum2 : ∑ k ∈ Finset.univ.erase u, F.Q u k * (F.Q u k - 1) = 2 := by omega
  have hval : ∀ k : Fin 32, F.Q u k * (F.Q u k - 1) = if F.Q u k = 2 then 2 else 0 := by
    intro k; have hle := F.Q_le_two u k; interval_cases F.Q u k <;> decide
  rw [Finset.sum_congr rfl fun k _ => hval k, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul] at hsum2
  obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp (by omega : ((Finset.univ.erase u).filter fun k => F.Q u k = 2).card = 1)
  have hj_mem : j ∈ (Finset.univ.erase u).filter fun k => F.Q u k = 2 := by rw [hj_eq]; simp
  have hj_ne : j ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hj_mem).1).1
  have hj_q2 : F.Q u j = 2 := (Finset.mem_filter.mp hj_mem).2
  have hj_I : 14 ≤ j.val := by
    by_contra hlt; push Not at hlt
    by_cases hj12 : j.val < 12
    · let r : Fin 3 := ⟨j.val / 4, by omega⟩
      have hfix := F.cardFix r u
      rw [ite_eq_left hu] at hfix
      have hle : F.Q u j ≤ ∑ k ∈ uBlock r, F.Q u k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      omega
    · have ht : j.val = 12 ∨ j.val = 13 := by omega
      have := F.Q_le_one_of_tBlock ht hj_ne.symm
      rw [F.Q_symm] at this; omega
  refine ⟨j, ⟨hj_I, hj_q2⟩, fun j' ⟨hj'I, hj'q2⟩ => ?_⟩
  have hm : j' ∈ (Finset.univ.erase u).filter fun k => F.Q u k = 2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by intro heq; subst heq; omega, Finset.mem_univ _⟩, hj'q2⟩
  rw [hj_eq, Finset.mem_singleton] at hm; exact hm

lemma Case2Frame.Q_le_one_of_u_ne_t2 {u j l : Fin 32} (hu : u.val < 12) (huj : F.Q u j = 2)
    (hl : l ≠ j) : F.Q u l ≤ 1 := by
  have hle := F.Q_le_two u l
  by_contra hgt
  have hq2 : F.Q u l = 2 := by omega
  have h := F.cnSelf u
  rw [ite_eq_right (by omega), F.Q_diag, ite_eq_right (by omega), fixDeg, ite_eq_left hu] at h
  have hju : j ≠ u := fun heq => by subst heq; rw [F.Q_diag, ite_eq_right (by omega)] at huj; omega
  have hlu : l ≠ u := fun heq => by subst heq; rw [F.Q_diag, ite_eq_right (by omega)] at hq2; omega
  have hsub : ({j, l} : Finset (Fin 32)) ⊆ Finset.univ.erase u := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_erase.mpr ⟨‹_›, Finset.mem_univ _⟩
  have hle_sum : ∑ k ∈ ({j, l} : Finset (Fin 32)), F.Q u k * (F.Q u k - 1) ≤
      ∑ k ∈ Finset.univ.erase u, F.Q u k * (F.Q u k - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hl.symm, huj, hq2] at hle_sum; omega

lemma Case2Frame.Q_le_one_of_i_ne_pair {x a b l : Fin 32} (hx : 14 ≤ x.val) (hab : a ≠ b)
    (hxa : F.Q x a = 2) (hxb : F.Q x b = 2) (hla : l ≠ a) (hlb : l ≠ b) : F.Q x l ≤ 1 := by
  have hle := F.Q_le_two x l
  by_contra hgt
  have hq2 : F.Q x l = 2 := by omega
  have h := F.cnSelf x
  rw [ite_eq_right (by omega), F.Q_diag, ite_eq_right (by omega), fixDeg, ite_eq_right (by omega)] at h
  have hax : a ≠ x := fun heq => by subst heq; rw [F.Q_diag, ite_eq_right (by omega)] at hxa; omega
  have hbx : b ≠ x := fun heq => by subst heq; rw [F.Q_diag, ite_eq_right (by omega)] at hxb; omega
  have hlx : l ≠ x := fun heq => by subst heq; rw [F.Q_diag, ite_eq_right (by omega)] at hq2; omega
  have hsub : ({a, b, l} : Finset (Fin 32)) ⊆ Finset.univ.erase x := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> exact Finset.mem_erase.mpr ⟨‹_›, Finset.mem_univ _⟩
  have hle_sum : ∑ k ∈ ({a, b, l} : Finset (Fin 32)), F.Q x k * (F.Q x k - 1) ≤
      ∑ k ∈ Finset.univ.erase x, F.Q x k * (F.Q x k - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simp [hab, hla.symm]), Finset.sum_pair hlb.symm, hxa, hxb, hq2] at hle_sum
  omega

/-- **Quadratic Quotient Identity (`QSq(i, j)`):** for all distinct `i ≠ j : Fin 32`,
`∑ l : Fin 32, Q[i, l] * Q[l, j] + Q[i, j] + 3 * fixC(i, j) = 6`. -/
theorem Case2Frame.qSq {i j : Fin 32} (hij : i ≠ j) :
    (∑ l : Fin 32, F.Q i l * F.Q l j) + F.Q i j + 3 * fixC i j = 6 := by
  let u := F.orbVert i 0
  -- LHS: `∑ y ∈ orb j, |N(u) ∩ N(y)| = 6 - Q[i, j]`
  have hLHS : (∑ y ∈ F.orb j, (G.neighborFinset u ∩ G.neighborFinset y).card) + F.Q i j = 6 := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := F.orb j) (p := fun y => G.Adj u y)]
    have hfilt_eq : ((F.orb j).filter (fun y => G.Adj u y)).card = F.Q i j := by
      dsimp only [u, Case2Frame.Q]; congr 1; ext y; simp [SimpleGraph.mem_neighborFinset, and_comm]
    have h1 : ∑ y ∈ (F.orb j).filter (fun y => G.Adj u y),
        (G.neighborFinset u ∩ G.neighborFinset y).card = F.Q i j := by
      have hterm : ∀ y ∈ (F.orb j).filter (fun y => G.Adj u y),
          (G.neighborFinset u ∩ G.neighborFinset y).card = 1 := fun y hy =>
        F.hG.srg.adj_common (Finset.mem_filter.mp hy).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one, hfilt_eq]
    have h2 : ∑ y ∈ (F.orb j).filter (fun y => ¬ G.Adj u y),
        (G.neighborFinset u ∩ G.neighborFinset y).card =
        2 * ((F.orb j).filter (fun y => ¬ G.Adj u y)).card := by
      have hterm : ∀ y ∈ (F.orb j).filter (fun y => ¬ G.Adj u y),
          (G.neighborFinset u ∩ G.neighborFinset y).card = 2 := by
        intro y hy
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
        have hne : u ≠ F.orbVert j s := fun h => hij (F.orbVert_inj h).1
        exact F.hG.srg.nonadj_common hne (Finset.mem_filter.mp hy).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsplit_card : ((F.orb j).filter (fun y => G.Adj u y)).card +
        ((F.orb j).filter (fun y => ¬ G.Adj u y)).card = 3 := by
      have hs := Finset.sum_filter_add_sum_filter_not (s := F.orb j)
        (p := fun y => G.Adj u y) (f := fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, F.orb_card j] at hs
      exact hs
    rw [h1, h2]; omega
  -- RHS: swap order and partition `N(u)` into `Fix` and `orb(l)`
  have hRHS : ∑ y ∈ F.orb j, (G.neighborFinset u ∩ G.neighborFinset y).card =
      3 * fixC i j + ∑ l : Fin 32, F.Q i l * F.Q l j := by
    have hcomm : ∑ y ∈ F.orb j, (G.neighborFinset u ∩ G.neighborFinset y).card =
        ∑ w ∈ G.neighborFinset u, (G.neighborFinset w ∩ F.orb j).card := by
      have h1 : ∑ y ∈ F.orb j, (G.neighborFinset u ∩ G.neighborFinset y).card =
          ∑ y ∈ F.orb j, (G.neighborFinset y ∩ G.neighborFinset u).card :=
        Finset.sum_congr rfl fun _ _ => by rw [Finset.inter_comm]
      rw [h1, sum_inter_comm]
    have hdisjF : Disjoint (Finset.univ.image F.fix)
        ((Finset.univ : Finset (Fin 32)).biUnion F.orb) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hl
      exact F.fix_ne_orbVert r l s hs.symm
    have hpw : ((Finset.univ : Finset (Fin 32)) : Set (Fin 32)).PairwiseDisjoint
        (fun l => G.neighborFinset u ∩ F.orb l) := fun _ _ _ _ hne =>
      (F.orb_disjoint hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hNu : G.neighborFinset u =
        (G.neighborFinset u ∩ Finset.univ.image F.fix) ∪
          (Finset.univ : Finset (Fin 32)).biUnion (fun l => G.neighborFinset u ∩ F.orb l) := by
      rw [← Finset.inter_biUnion, ← Finset.inter_union_distrib_left, ← F.univ_partition,
        Finset.inter_univ]
    have hdisj_Nu : Disjoint (G.neighborFinset u ∩ Finset.univ.image F.fix)
        ((Finset.univ : Finset (Fin 32)).biUnion (fun l => G.neighborFinset u ∩ F.orb l)) := by
      rw [← Finset.inter_biUnion]
      exact hdisjF.mono Finset.inter_subset_right Finset.inter_subset_right
    have hpart1 : ∑ w ∈ G.neighborFinset u ∩ Finset.univ.image F.fix,
        (G.neighborFinset w ∩ F.orb j).card = 3 * fixC i j := by
      have hterm : ∀ w ∈ G.neighborFinset u ∩ Finset.univ.image F.fix,
          (G.neighborFinset w ∩ F.orb j).card = 3 * fixC i j := by
        intro w hw
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
        have hir : i.val / 4 = r.val :=
          (F.fix_adj_orbVert r i 0).mp ((SimpleGraph.mem_neighborFinset G _ _).mp
            (Finset.mem_inter.mp hw).1).symm
        by_cases hjr : j.val / 4 = r.val
        · have hEq : G.neighborFinset (F.fix r) ∩ F.orb j = F.orb j := by
            refine Finset.inter_eq_right.mpr fun z hz => ?_
            obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz
            exact (SimpleGraph.mem_neighborFinset G _ _).mpr ((F.fix_adj_orbVert r j s).mpr hjr)
          rw [hEq, F.orb_card j, fixC, ite_eq_left ⟨by omega, by omega, hir.trans hjr.symm⟩, mul_one]
        · have hEq : G.neighborFinset (F.fix r) ∩ F.orb j = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
            obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
            exact hjr ((F.fix_adj_orbVert r j s).mp
              ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hz).1))
          rw [hEq, Finset.card_empty, fixC, ite_eq_right (fun h => hjr (h.2.2.symm.trans hir)), mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, F.neighbor_fix_card i 0]
      by_cases hi12 : i.val < 12
      · simp [fixDeg, hi12]
      · simp [fixDeg, fixC, hi12]
    have hpart2 : ∑ l : Fin 32, ∑ w ∈ G.neighborFinset u ∩ F.orb l,
        (G.neighborFinset w ∩ F.orb j).card = ∑ l : Fin 32, F.Q i l * F.Q l j := by
      refine Finset.sum_congr rfl fun l _ => ?_
      have hterm : ∀ w ∈ G.neighborFinset u ∩ F.orb l, (G.neighborFinset w ∩ F.orb j).card = F.Q l j := by
        intro w hw
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
        exact F.Q_shift_inv l j s
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]; rfl
    calc ∑ y ∈ F.orb j, (G.neighborFinset u ∩ G.neighborFinset y).card
        = ∑ w ∈ G.neighborFinset u, (G.neighborFinset w ∩ F.orb j).card := hcomm
      _ = ∑ w ∈ (G.neighborFinset u ∩ Finset.univ.image F.fix) ∪
            (Finset.univ : Finset (Fin 32)).biUnion (fun l => G.neighborFinset u ∩ F.orb l),
            (G.neighborFinset w ∩ F.orb j).card := by rw [← hNu]
      _ = (∑ w ∈ G.neighborFinset u ∩ Finset.univ.image F.fix, (G.neighborFinset w ∩ F.orb j).card) +
          ∑ l : Fin 32, ∑ w ∈ G.neighborFinset u ∩ F.orb l, (G.neighborFinset w ∩ F.orb j).card := by
            rw [Finset.sum_union hdisj_Nu, Finset.sum_biUnion hpw]
      _ = 3 * fixC i j + ∑ l : Fin 32, F.Q i l * F.Q l j := by rw [hpart1, hpart2]
  omega

/-! ### Section 3: Collision Setup (`Q[0, 4] = 1`, `t_2(0) = t_2(4) = 14`) & `A, B, C` Equations -/

/-- The neighborhood of orbit `0` inside `W = T ∪ (I \ {14})`. -/
def Case2Frame.setA : Finset (Fin 32) := wSet.filter fun l => F.Q 0 l = 1

/-- The neighborhood of orbit `4` inside `W = T ∪ (I \ {14})`. -/
def Case2Frame.setB : Finset (Fin 32) := wSet.filter fun l => F.Q 4 l = 1

/-- The neighborhood of orbit `14` inside `W = T ∪ (I \ {14})`. -/
def Case2Frame.setC : Finset (Fin 32) := wSet.filter fun l => F.Q 14 l = 1

private lemma uBlock0_eq : uBlock 0 = {0, 1, 2, 3} := by
  ext i
  simp only [uBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  change i.val / 4 = 0 ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3
  omega

private lemma uBlock1_eq : uBlock 1 = {4, 5, 6, 7} := by
  ext i
  simp only [uBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  change i.val / 4 = 1 ↔ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7
  omega

private lemma uBlock2_eq : uBlock 2 = {8, 9, 10, 11} := by
  ext i
  simp only [uBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  change i.val / 4 = 2 ↔ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11
  omega

private lemma card_uBlock2 : (uBlock 2).card = 4 := by
  rw [uBlock2_eq, Finset.card_insert_of_notMem (by decide),
    Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]

private lemma univ_fin32_split :
    (Finset.univ : Finset (Fin 32)) = uBlock 0 ∪ uBlock 1 ∪ uBlock 2 ∪ {14} ∪ wSet := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, uBlock, wSet,
    Finset.mem_filter, true_and, true_iff, Fin.ext_iff]
  change (((i.val / 4 = 0 ∨ i.val / 4 = 1) ∨ i.val / 4 = 2) ∨ i.val = 14) ∨
    (i.val = 12 ∨ i.val = 13 ∨ 15 ≤ i.val)
  omega

private lemma sum_fin32_split (f : Fin 32 → ℕ) :
    ∑ l : Fin 32, f l =
      (∑ l ∈ uBlock 0, f l) + (∑ l ∈ uBlock 1, f l) + (∑ l ∈ uBlock 2, f l) +
        f 14 + ∑ l ∈ wSet, f l := by
  have h01 : Disjoint (uBlock 0) (uBlock 1) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [uBlock, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have h012 : Disjoint (uBlock 0 ∪ uBlock 1) (uBlock 2) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [uBlock, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have h012_14 : Disjoint (uBlock 0 ∪ uBlock 1 ∪ uBlock 2) ({14} : Finset (Fin 32)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [uBlock, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.ext_iff] at h1 h2
    omega
  have hall_w : Disjoint (uBlock 0 ∪ uBlock 1 ∪ uBlock 2 ∪ {14}) wSet := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [uBlock, wSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.ext_iff] at h1 h2
    omega
  conv_lhs => rw [univ_fin32_split]
  rw [Finset.sum_union hall_w, Finset.sum_union h012_14, Finset.sum_union h012,
    Finset.sum_union h01, Finset.sum_singleton]

private lemma card_wSet : wSet.card = 19 := by
  have h := sum_fin32_split (fun _ : Fin 32 => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
  have hc0 : (uBlock 0).card = 4 := by
    rw [uBlock0_eq, Finset.card_insert_of_notMem (by decide),
      Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have hc1 : (uBlock 1).card = 4 := by
    rw [uBlock1_eq, Finset.card_insert_of_notMem (by decide),
      Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  rw [hc0, hc1, card_uBlock2] at h
  omega

private lemma sum_uBlock0 (f : Fin 32 → ℕ) :
    ∑ l ∈ uBlock 0, f l = f 0 + f 1 + f 2 + f 3 := by
  rw [uBlock0_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]; omega

private lemma sum_uBlock1 (f : Fin 32 → ℕ) :
    ∑ l ∈ uBlock 1, f l = f 4 + f 5 + f 6 + f 7 := by
  rw [uBlock1_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]; omega

lemma Case2Frame.existsUnique_u2_neighbor {u : Fin 32} (hu : u.val < 12) :
    ∃! w ∈ uBlock 2, F.Q u w = 1 := by
  have hsum := F.cardFix 2 u
  rw [ite_eq_left hu] at hsum
  obtain ⟨w, hw, hpos⟩ : ∃ w ∈ uBlock 2, 0 < F.Q u w := by
    by_contra hall; push Not at hall
    have h0 := Finset.sum_eq_zero fun x hx => Nat.eq_zero_of_le_zero (hall x hx)
    omega
  have huniq := F.Q_uBlock_unique hu hw hpos
  exact ⟨w, ⟨hw, huniq.1⟩, fun w' ⟨hw', hq'⟩ => by
    by_contra hne; have := huniq.2 w' hw' hne; omega⟩

lemma Case2Frame.Q_u0_14_zero (h014 : F.Q 0 14 = 2) :
    F.Q 14 1 = 0 ∧ F.Q 14 2 = 0 ∧ F.Q 14 3 = 0 := by
  have hsum := F.cardFix 0 14
  rw [ite_eq_right (by decide), sum_uBlock0, F.Q_symm 14 0, h014] at hsum
  omega

lemma Case2Frame.Q_u1_14_zero (h414 : F.Q 4 14 = 2) :
    F.Q 14 5 = 0 ∧ F.Q 14 6 = 0 ∧ F.Q 14 7 = 0 := by
  have hsum := F.cardFix 1 14
  rw [ite_eq_right (by decide), sum_uBlock1, F.Q_symm 14 4, h414] at hsum
  omega

lemma Case2Frame.Q_0_4_14_le_one_on_wSet (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    {l : Fin 32} (hl : l ∈ wSet) :
    F.Q 0 l ≤ 1 ∧ F.Q 4 l ≤ 1 ∧ F.Q 14 l ≤ 1 := by
  have hl14 : l ≠ 14 := by
    intro h; subst h; simp [wSet] at hl
  have hl0 : l ≠ 0 := by intro h; subst h; simp [wSet] at hl
  have hl4 : l ≠ 4 := by intro h; subst h; simp [wSet] at hl
  exact ⟨F.Q_le_one_of_u_ne_t2 (by decide) h014 hl14,
    F.Q_le_one_of_u_ne_t2 (by decide) h414 hl14,
    F.Q_le_one_of_i_ne_pair (by decide) (by decide)
      (by rw [F.Q_symm]; exact h014) (by rw [F.Q_symm]; exact h414) hl0 hl4⟩

lemma Case2Frame.card_setA_B_C (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2) :
    F.setA.card = 8 ∧ F.setB.card = 8 ∧ F.setC.card = 8 := by
  have h0 := F.cardRowDeg 0
  have h4 := F.cardRowDeg 4
  have h14 := F.cardRowDeg 14
  rw [sum_fin32_split, F.cardFix 0 0, F.cardFix 1 0, F.cardFix 2 0, h014] at h0
  rw [sum_fin32_split, F.cardFix 0 4, F.cardFix 1 4, F.cardFix 2 4, h414] at h4
  rw [sum_fin32_split, F.cardFix 0 14, F.cardFix 1 14, F.cardFix 2 14, F.Q_diag 14] at h14
  have hsumA : ∑ l ∈ wSet, F.Q 0 l = F.setA.card := by
    rw [Case2Frame.setA, Finset.card_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hle := (F.Q_0_4_14_le_one_on_wSet h014 h414 hl).1
    interval_cases F.Q 0 l <;> rfl
  have hsumB : ∑ l ∈ wSet, F.Q 4 l = F.setB.card := by
    rw [Case2Frame.setB, Finset.card_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hle := (F.Q_0_4_14_le_one_on_wSet h014 h414 hl).2.1
    interval_cases F.Q 4 l <;> rfl
  have hsumC : ∑ l ∈ wSet, F.Q 14 l = F.setC.card := by
    rw [Case2Frame.setC, Finset.card_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hle := (F.Q_0_4_14_le_one_on_wSet h014 h414 hl).2.2
    interval_cases F.Q 14 l <;> rfl
  rw [hsumA] at h0; rw [hsumB] at h4; rw [hsumC] at h14
  have h0lt : (0 : Fin 32).val < 12 := by decide
  have h4lt : (4 : Fin 32).val < 12 := by decide
  have h14nlt : ¬ (14 : Fin 32).val < 12 := by decide
  have h14nt : ¬ ((14 : Fin 32).val = 12 ∨ (14 : Fin 32).val = 13) := by decide
  simp only [fixDeg, h0lt, h4lt, h14nlt, h14nt, ↓reduceIte] at h0 h4 h14
  omega

lemma Case2Frame.inter_AB_AC_BC_eq (h04 : F.Q 0 4 = 1) (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    {w₀ w₄ : Fin 32} (hw₀ : w₀ ∈ uBlock 2) (h0w₀ : F.Q 0 w₀ = 1)
    (hw₄ : w₄ ∈ uBlock 2) (h4w₄ : F.Q 4 w₄ = 1) :
    (F.setA ∩ F.setB).card + (if w₀ = w₄ then 1 else 0) = 1 ∧
    (F.setA ∩ F.setC).card + F.Q 14 w₀ = 2 ∧
    (F.setB ∩ F.setC).card + F.Q 14 w₄ = 2 := by
  have hu0 := F.Q_uBlock_unique (by decide) (show (4 : Fin 32) ∈ uBlock 1 by decide) (by omega : 1 ≤ F.Q 0 4)
  have hu4 := F.Q_uBlock_unique (by decide) (show (0 : Fin 32) ∈ uBlock 0 by decide)
    (by rw [F.Q_symm]; omega : 1 ≤ F.Q 4 0)
  have hu0w := F.Q_uBlock_unique (by decide) hw₀ (by omega : 1 ≤ F.Q 0 w₀)
  have hu4w := F.Q_uBlock_unique (by decide) hw₄ (by omega : 1 ≤ F.Q 4 w₄)
  have hint0 := F.Q_u0_internal
  have hint1 := F.Q_u1_internal
  have h14_0 := F.Q_u0_14_zero h014
  have h14_1 := F.Q_u1_14_zero h414
  have h0d : F.Q 0 0 = 0 := by rw [F.Q_diag 0]; decide
  have h4d : F.Q 4 4 = 0 := by rw [F.Q_diag 4]; decide
  have h14d : F.Q 14 14 = 0 := by rw [F.Q_diag 14]; decide
  have hfc04 : fixC 0 4 = 0 := by decide
  have hfc014 : fixC 0 14 = 0 := by decide
  have hfc414 : fixC 4 14 = 0 := by decide
  -- (1) `QSq(0, 4)`
  have h04_sq := F.qSq (i := 0) (j := 4) (by decide)
  rw [sum_fin32_split, sum_uBlock0, sum_uBlock1, h04] at h04_sq
  have h04_u2 : ∑ l ∈ uBlock 2, F.Q 0 l * F.Q l 4 = if w₀ = w₄ then 1 else 0 := by
    rw [← Finset.add_sum_erase _ _ hw₀]
    have hrest : ∑ l ∈ (uBlock 2).erase w₀, F.Q 0 l * F.Q l 4 = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [hu0w.2 l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl), zero_mul]
    rw [hrest, add_zero, h0w₀, one_mul, F.Q_symm w₀ 4]
    by_cases hww : w₀ = w₄
    · subst hww; simp [h4w₄]
    · simp [hww, hu4w.2 w₀ hw₀ hww]
  have h04_w : ∑ l ∈ wSet, F.Q 0 l * F.Q l 4 = (F.setA ∩ F.setB).card := by
    have hfilt : F.setA ∩ F.setB = wSet.filter fun l => F.Q 0 l = 1 ∧ F.Q 4 l = 1 := by
      ext l; simp [Case2Frame.setA, Case2Frame.setB, and_assoc, and_left_comm]
    rw [hfilt, Finset.card_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [F.Q_symm l 4]
    obtain ⟨ha, hb, _⟩ := F.Q_0_4_14_le_one_on_wSet h014 h414 hl
    interval_cases F.Q 0 l <;> interval_cases F.Q 4 l <;> rfl
  rw [h04_u2, h04_w, h0d, h4d, hfc04, F.Q_symm 1 4, F.Q_symm 2 4, F.Q_symm 3 4,
    F.Q_symm 14 4, h014, h414,
    hu4.2 1 (by decide) (by decide), hu4.2 2 (by decide) (by decide), hu4.2 3 (by decide) (by decide),
    hu0.2 5 (by decide) (by decide), hu0.2 6 (by decide) (by decide), hu0.2 7 (by decide) (by decide)] at h04_sq
  -- (2) `QSq(0, 14)`
  have h014_sq := F.qSq (i := 0) (j := 14) (by decide)
  rw [sum_fin32_split, sum_uBlock0, sum_uBlock1, h014] at h014_sq
  have h014_u2 : ∑ l ∈ uBlock 2, F.Q 0 l * F.Q l 14 = F.Q 14 w₀ := by
    rw [← Finset.add_sum_erase _ _ hw₀]
    have hrest : ∑ l ∈ (uBlock 2).erase w₀, F.Q 0 l * F.Q l 14 = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [hu0w.2 l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl), zero_mul]
    rw [hrest, add_zero, h0w₀, one_mul, F.Q_symm]
  have h014_w : ∑ l ∈ wSet, F.Q 0 l * F.Q l 14 = (F.setA ∩ F.setC).card := by
    have hfilt : F.setA ∩ F.setC = wSet.filter fun l => F.Q 0 l = 1 ∧ F.Q 14 l = 1 := by
      ext l; simp [Case2Frame.setA, Case2Frame.setC, and_assoc, and_left_comm]
    rw [hfilt, Finset.card_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [F.Q_symm l 14]
    obtain ⟨ha, _, hc⟩ := F.Q_0_4_14_le_one_on_wSet h014 h414 hl
    interval_cases F.Q 0 l <;> interval_cases F.Q 14 l <;> rfl
  rw [h014_u2, h014_w, h0d, h14d, hfc014, F.Q_symm 1 14, F.Q_symm 2 14, F.Q_symm 3 14,
    F.Q_symm 5 14, F.Q_symm 6 14, F.Q_symm 7 14,
    h04, h414, h14_0.1, h14_0.2.1, h14_0.2.2, h14_1.1, h14_1.2.1, h14_1.2.2] at h014_sq
  -- (3) `QSq(4, 14)`
  have h414_sq := F.qSq (i := 4) (j := 14) (by decide)
  rw [sum_fin32_split, sum_uBlock0, sum_uBlock1, h414] at h414_sq
  have h414_u2 : ∑ l ∈ uBlock 2, F.Q 4 l * F.Q l 14 = F.Q 14 w₄ := by
    rw [← Finset.add_sum_erase _ _ hw₄]
    have hrest : ∑ l ∈ (uBlock 2).erase w₄, F.Q 4 l * F.Q l 14 = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [hu4w.2 l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl), zero_mul]
    rw [hrest, add_zero, h4w₄, one_mul, F.Q_symm]
  have h414_w : ∑ l ∈ wSet, F.Q 4 l * F.Q l 14 = (F.setB ∩ F.setC).card := by
    have hfilt : F.setB ∩ F.setC = wSet.filter fun l => F.Q 4 l = 1 ∧ F.Q 14 l = 1 := by
      ext l; simp [Case2Frame.setB, Case2Frame.setC, and_assoc, and_left_comm]
    rw [hfilt, Finset.card_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [F.Q_symm l 14]
    obtain ⟨_, hb, hc⟩ := F.Q_0_4_14_le_one_on_wSet h014 h414 hl
    interval_cases F.Q 4 l <;> interval_cases F.Q 14 l <;> rfl
  rw [h414_u2, h414_w, h4d, h14d, hfc414, F.Q_symm 4 0, h04, h014,
    F.Q_symm 1 14, F.Q_symm 2 14, F.Q_symm 3 14, F.Q_symm 5 14, F.Q_symm 6 14, F.Q_symm 7 14,
    h14_0.1, h14_0.2.1, h14_0.2.2, h14_1.1, h14_1.2.1, h14_1.2.2] at h414_sq
  exact ⟨by omega, by omega, by omega⟩

/-! ### Section 4: 3-Way Inclusion-Exclusion, Corollary 1 (`K_3` Thm A), Corollary 2 (`W`-Partition) -/

/-- Exact 3-way inclusion-exclusion identity on finite sets (in `ℕ`, subtraction-free). -/
lemma finset_card_union_three {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card =
      A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  have h1 := Finset.card_union_add_card_inter (A ∪ B) C
  have h2 := Finset.card_union_add_card_inter A B
  have h3 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have hd : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := Finset.union_inter_distrib_right A B C
  have hi : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by ext x; simp only [Finset.mem_inter]; tauto
  rw [hd] at h1; rw [hi] at h3; omega

/-- **Corollary 1 (`K_3` Theorem A):** under a `Q[0, 4] = 1` collision `t_2(0) = t_2(4) = 14`,
orbits `0` and `4` cannot share their `U_2`-neighbor (`w₀ = w₄` is impossible). -/
theorem case2_k3_impossible (h04 : F.Q 0 4 = 1) (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    {w₀ w₄ : Fin 32} (hw₀ : w₀ ∈ uBlock 2) (h0w₀ : F.Q 0 w₀ = 1)
    (hw₄ : w₄ ∈ uBlock 2) (h4w₄ : F.Q 4 w₄ = 1) (heq : w₀ = w₄) : False := by
  obtain ⟨hA, hB, hC⟩ := F.card_setA_B_C h014 h414
  obtain ⟨hAB, hAC, hBC⟩ := F.inter_AB_AC_BC_eq h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄
  rw [ite_eq_left heq] at hAB
  have hie := finset_card_union_three F.setA F.setB F.setC
  have hsub : F.setA ∪ F.setB ∪ F.setC ⊆ wSet :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have hle : (F.setA ∪ F.setB ∪ F.setC).card ≤ 19 := card_wSet ▸ Finset.card_le_card hsub
  omega

/-- The `6` parts of `W = T ∪ (I \ {14})` and the `5`-element double-hit set `S = Z ∪ AC ∪ BC`. -/
def Case2Frame.partZ : Finset (Fin 32) := F.setA ∩ F.setB
def Case2Frame.partAC : Finset (Fin 32) := F.setA ∩ F.setC
def Case2Frame.partBC : Finset (Fin 32) := F.setB ∩ F.setC
def Case2Frame.partA' : Finset (Fin 32) := F.setA \ (F.setB ∪ F.setC)
def Case2Frame.partB' : Finset (Fin 32) := F.setB \ (F.setA ∪ F.setC)
def Case2Frame.partC' : Finset (Fin 32) := F.setC \ (F.setA ∪ F.setB)
def Case2Frame.setS : Finset (Fin 32) := F.partZ ∪ F.partAC ∪ F.partBC

/-- **Corollary 2 (Exact `W`-Partition and Forced `N_{U_2}(14)`):**
Under a `Q[0, 4] = 1` collision `t_2(0) = t_2(4) = 14`:
1. `w₀ ≠ w₄` and `N_{U_2}(14) = U_2 \ {w₀, w₄}` (`Q[14, w₀] = Q[14, w₄] = 0`, `Q[14, w] = 1` on
   the other two orbits of `U_2`).
2. `A ∩ B ∩ C = ∅` and `A ∪ B ∪ C = W`.
3. Exact 6-way partition sizes `(|Z|, |AC|, |BC|, |A'|, |B'|, |C'|) = (1, 2, 2, 5, 5, 4)` and
   `|S| = 5`, with `Q[0, l] + Q[4, l] + Q[14, l] = 1 + 1_{l ∈ S}` for every `l ∈ W`. -/
theorem case2_w_partition_exact (h04 : F.Q 0 4 = 1) (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    {w₀ w₄ : Fin 32} (hw₀ : w₀ ∈ uBlock 2) (h0w₀ : F.Q 0 w₀ = 1)
    (hw₄ : w₄ ∈ uBlock 2) (h4w₄ : F.Q 4 w₄ = 1) :
    w₀ ≠ w₄ ∧
    (∀ w ∈ uBlock 2, F.Q 14 w = if w = w₀ ∨ w = w₄ then 0 else 1) ∧
    F.setA ∩ F.setB ∩ F.setC = ∅ ∧
    F.setA ∪ F.setB ∪ F.setC = wSet ∧
    (F.partZ.card = 1 ∧ F.partAC.card = 2 ∧ F.partBC.card = 2 ∧
      F.partA'.card = 5 ∧ F.partB'.card = 5 ∧ F.partC'.card = 4 ∧ F.setS.card = 5) ∧
    (∀ l ∈ wSet, F.Q 0 l + F.Q 4 l + F.Q 14 l = 1 + if l ∈ F.setS then 1 else 0) := by
  have hne : w₀ ≠ w₄ := fun h => case2_k3_impossible F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄ h
  obtain ⟨hA, hB, hC⟩ := F.card_setA_B_C h014 h414
  obtain ⟨hAB, hAC, hBC⟩ := F.inter_AB_AC_BC_eq h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄
  rw [ite_eq_right hne] at hAB
  have hie := finset_card_union_three F.setA F.setB F.setC
  have hsub : F.setA ∪ F.setB ∪ F.setC ⊆ wSet :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have hle : (F.setA ∪ F.setB ∪ F.setC).card ≤ 19 := card_wSet ▸ Finset.card_le_card hsub
  have hcard_u : (F.setA ∪ F.setB ∪ F.setC).card = 19 := by omega
  have hcard_i3 : (F.setA ∩ F.setB ∩ F.setC).card = 0 := by omega
  have hq14_w0 : F.Q 14 w₀ = 0 := by omega
  have hq14_w4 : F.Q 14 w₄ = 0 := by omega
  have hAB1 : (F.setA ∩ F.setB).card = 1 := by omega
  have hAC2 : (F.setA ∩ F.setC).card = 2 := by omega
  have hBC2 : (F.setB ∩ F.setC).card = 2 := by omega
  have hUeq : F.setA ∪ F.setB ∪ F.setC = wSet :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_wSet, hcard_u])
  have hI3eq : F.setA ∩ F.setB ∩ F.setC = ∅ := Finset.card_eq_zero.mp hcard_i3
  -- Exact `Q[14, w]` on `uBlock 2`
  have hU2_14 : ∀ w ∈ uBlock 2, F.Q 14 w = if w = w₀ ∨ w = w₄ then 0 else 1 := by
    have hsum14 := F.cardFix 2 14
    rw [ite_eq_right (by decide)] at hsum14
    have h14_le1 : ∀ w ∈ uBlock 2, F.Q 14 w ≤ 1 := fun w hw => by
      have hw0 : w ≠ 0 := by intro h; subst h; simp [uBlock] at hw
      have hw4 : w ≠ 4 := by intro h; subst h; simp [uBlock] at hw
      exact F.Q_le_one_of_i_ne_pair (by decide) (by decide)
        (by rw [F.Q_symm]; exact h014) (by rw [F.Q_symm]; exact h414) hw0 hw4
    let R := (uBlock 2 \ {w₀, w₄})
    have hsub2 : ({w₀, w₄} : Finset (Fin 32)) ⊆ uBlock 2 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hR_card : R.card = 2 := by
      have hs := Finset.card_sdiff_add_card_eq_card hsub2
      rw [Finset.card_pair hne, card_uBlock2] at hs; dsimp only [R]; omega
    have hsumR : ∑ w ∈ R, F.Q 14 w = 2 := by
      have hsp := Finset.sum_sdiff hsub2 (f := fun w => F.Q 14 w)
      rw [Finset.sum_pair hne, hq14_w0, hq14_w4, hsum14] at hsp; dsimp only [R]; omega
    have hR_eq1 : ∀ w ∈ R, F.Q 14 w = 1 := by
      have hEq : ∑ w ∈ R, F.Q 14 w = ∑ _w ∈ R, 1 := by rw [hsumR, Finset.sum_const, smul_eq_mul, hR_card, mul_one]
      exact (Finset.sum_eq_sum_iff_of_le fun w hw => h14_le1 w (Finset.mem_sdiff.mp hw).1).mp hEq
    intro w hw
    by_cases hww : w = w₀ ∨ w = w₄
    · rw [ite_eq_left hww]; rcases hww with rfl | rfl <;> assumption
    · rw [ite_eq_right hww]
      exact hR_eq1 w (Finset.mem_sdiff.mpr ⟨hw, by simp [hww]⟩)
  -- Disjointness of `Z`, `AC`, `BC` from `A ∩ B ∩ C = ∅`
  have hd_Z_AC : Disjoint F.partZ F.partAC := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact Finset.notMem_empty x (hI3eq ▸ Finset.mem_inter.mpr ⟨hx1, (Finset.mem_inter.mp hx2).2⟩)
  have hd_Z_BC : Disjoint F.partZ F.partBC := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact Finset.notMem_empty x (hI3eq ▸ Finset.mem_inter.mpr ⟨hx1, (Finset.mem_inter.mp hx2).2⟩)
  have hd_AC_BC : Disjoint F.partAC F.partBC := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact Finset.notMem_empty x (hI3eq ▸ Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).1, (Finset.mem_inter.mp hx2).1⟩,
       (Finset.mem_inter.mp hx1).2⟩)
  have hS_card : F.setS.card = 5 := by
    rw [Case2Frame.setS, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_Z_BC, hd_AC_BC⟩),
      Finset.card_union_of_disjoint hd_Z_AC, Case2Frame.partZ, Case2Frame.partAC, Case2Frame.partBC,
      hAB1, hAC2, hBC2]
  have hA'_card : F.partA'.card = 5 := by
    have hsp := Finset.card_sdiff_add_card_inter F.setA (F.setB ∪ F.setC)
    have hd : Disjoint (F.setA ∩ F.setB) (F.setA ∩ F.setC) := hd_Z_AC
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hd, hA, hAB1, hAC2] at hsp
    change F.partA'.card + (1 + 2) = 8 at hsp; omega
  have hB'_card : F.partB'.card = 5 := by
    have hsp := Finset.card_sdiff_add_card_inter F.setB (F.setA ∪ F.setC)
    have hd : Disjoint (F.setB ∩ F.setA) (F.setB ∩ F.setC) := by
      rw [Finset.inter_comm F.setB F.setA]; exact hd_Z_BC
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hd, Finset.inter_comm F.setB F.setA,
      hB, hAB1, hBC2] at hsp
    change F.partB'.card + (1 + 2) = 8 at hsp; omega
  have hC'_card : F.partC'.card = 4 := by
    have hsp := Finset.card_sdiff_add_card_inter F.setC (F.setA ∪ F.setB)
    have hd : Disjoint (F.setC ∩ F.setA) (F.setC ∩ F.setB) := by
      rw [Finset.inter_comm F.setC F.setA, Finset.inter_comm F.setC F.setB]; exact hd_AC_BC
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hd,
      Finset.inter_comm F.setC F.setA, Finset.inter_comm F.setC F.setB, hC, hAC2, hBC2] at hsp
    change F.partC'.card + (2 + 2) = 8 at hsp; omega
  have hsum_w : ∀ l ∈ wSet, F.Q 0 l + F.Q 4 l + F.Q 14 l = 1 + if l ∈ F.setS then 1 else 0 := by
    intro l hl
    obtain ⟨h0l, h4l, h14l⟩ := F.Q_0_4_14_le_one_on_wSet h014 h414 hl
    have hlU : l ∈ F.setA ∪ F.setB ∪ F.setC := hUeq.symm ▸ hl
    have hlN3 : l ∉ F.setA ∩ F.setB ∩ F.setC := hI3eq ▸ Finset.notMem_empty l
    simp only [Case2Frame.setS, Case2Frame.partZ, Case2Frame.partAC, Case2Frame.partBC,
      Case2Frame.setA, Case2Frame.setB, Case2Frame.setC, Finset.mem_union, Finset.mem_inter,
      Finset.mem_filter, hl, true_and] at hlU hlN3 ⊢
    interval_cases F.Q 0 l <;> interval_cases F.Q 4 l <;> interval_cases F.Q 14 l <;>
      simp at hlU hlN3 ⊢
  exact ⟨hne, hU2_14, hI3eq, hUeq, ⟨hAB1, hAC2, hBC2, hA'_card, hB'_card, hC'_card, hS_card⟩, hsum_w⟩

/-! ### Section 5: Corollary 3 (`biC_4` `Q = 1` Theorem B, `CardC22Rx`, Hoffman Coclique `C_22`) -/

/-- **Master Linear Identity for Corollary 3:**
Summing `QSq(x, 0) + QSq(x, 4) + QSq(x, 14)` and substituting `CardRowDeg(x)`, `CardFix(0, x)`,
and `CardFix(1, x)` yields for every `x ∉ {0, 4, 14}`:
`4 (Q[x, 0] + Q[x, 4] + Q[x, 14]) + Q[x, 1] + Q[x, 5] + ∑_{l ∈ S} Q[x, l] = 4 / 7 / 8`. -/
theorem case2_master_c22_identity (h04 : F.Q 0 4 = 1) (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    {w₀ w₄ : Fin 32} (hw₀ : w₀ ∈ uBlock 2) (h0w₀ : F.Q 0 w₀ = 1)
    (hw₄ : w₄ ∈ uBlock 2) (h4w₄ : F.Q 4 w₄ = 1)
    {x : Fin 32} (hx0 : x ≠ 0) (hx4 : x ≠ 4) (hx14 : x ≠ 14) :
    4 * (F.Q x 0 + F.Q x 4 + F.Q x 14) + F.Q x 1 + F.Q x 5 + ∑ l ∈ F.setS, F.Q x l =
      if x.val < 8 then 4 else if x.val < 12 then 7 else 8 := by
  obtain ⟨hne, hU2_14, _, _, _, hsum_w⟩ :=
    case2_w_partition_exact F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄
  have hu0 := F.Q_uBlock_unique (by decide) (show (4 : Fin 32) ∈ uBlock 1 by decide) (by omega : 1 ≤ F.Q 0 4)
  have hu4 := F.Q_uBlock_unique (by decide) (show (0 : Fin 32) ∈ uBlock 0 by decide)
    (by rw [F.Q_symm]; omega : 1 ≤ F.Q 4 0)
  have hu0w := F.Q_uBlock_unique (by decide) hw₀ (by omega : 1 ≤ F.Q 0 w₀)
  have hu4w := F.Q_uBlock_unique (by decide) hw₄ (by omega : 1 ≤ F.Q 4 w₄)
  have hint0 := F.Q_u0_internal
  have hint1 := F.Q_u1_internal
  have h14_0 := F.Q_u0_14_zero h014
  have h14_1 := F.Q_u1_14_zero h414
  -- Evaluate `c(l) := Q[0, l] + Q[4, l] + Q[14, l]` on each block
  let c : Fin 32 → ℕ := fun l => F.Q 0 l + F.Q 4 l + F.Q 14 l
  have hc0 : c 0 = 3 := by dsimp [c]; rw [F.Q_diag 0, F.Q_symm 4 0, h04, F.Q_symm 14 0, h014]; simp
  have hc1 : c 1 = 1 := by
    dsimp [c]; rw [hint0.1, F.Q_symm 4 1, F.Q_symm 1 4, hu4.2 1 (by decide) (by decide), h14_0.1]
  have hc2 : c 2 = 0 := by
    dsimp [c]; rw [hint0.2.2.1, hu4.2 2 (by decide) (by decide), h14_0.2.1]
  have hc3 : c 3 = 0 := by
    dsimp [c]; rw [hint0.2.2.2.1, hu4.2 3 (by decide) (by decide), h14_0.2.2]
  have hc4 : c 4 = 3 := by dsimp [c]; rw [h04, F.Q_diag 4, F.Q_symm 14 4, h414]; simp
  have hc5 : c 5 = 1 := by
    dsimp [c]; rw [hu0.2 5 (by decide) (by decide), hint1.1, h14_1.1]
  have hc6 : c 6 = 0 := by
    dsimp [c]; rw [hu0.2 6 (by decide) (by decide), hint1.2.2.1, h14_1.2.1]
  have hc7 : c 7 = 0 := by
    dsimp [c]; rw [hu0.2 7 (by decide) (by decide), hint1.2.2.2.1, h14_1.2.2]
  have hc14 : c 14 = 4 := by dsimp [c]; rw [h014, h414, F.Q_diag 14]; simp
  have hcU2 : ∀ l ∈ uBlock 2, c l = 1 := by
    intro l hl; dsimp [c]; rw [hU2_14 l hl]
    by_cases hl0 : l = w₀
    · rw [hl0]; simp [h0w₀, hu4w.2 w₀ hw₀ hne]
    · by_cases hl4 : l = w₄
      · rw [hl4]; simp [h4w₄, hu0w.2 w₄ hw₄ hne.symm]
      · simp [hl0, hl4, hu0w.2 l hl hl0, hu4w.2 l hl hl4]
  -- Add the three `QSq` identities for `(x, 0)`, `(x, 4)`, `(x, 14)`
  have hsq0 := F.qSq hx0
  have hsq4 := F.qSq hx4
  have hsq14 := F.qSq hx14
  have hsum_sq :
      (∑ l : Fin 32, F.Q x l * c l) + (F.Q x 0 + F.Q x 4 + F.Q x 14) +
        3 * (fixC x 0 + fixC x 4 + fixC x 14) = 18 := by
    have hcomb : ∑ l : Fin 32, F.Q x l * c l =
        (∑ l : Fin 32, F.Q x l * F.Q l 0) + (∑ l : Fin 32, F.Q x l * F.Q l 4) +
          (∑ l : Fin 32, F.Q x l * F.Q l 14) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp [c]; rw [F.Q_symm l 0, F.Q_symm l 4, F.Q_symm l 14]; ring
    rw [hcomb]; omega
  -- Evaluate `∑ l, Q[x, l] * c l` block by block
  have hS_sub_w : F.setS ⊆ wSet :=
    Finset.union_subset (Finset.union_subset
      (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
      (Finset.inter_subset_left.trans (Finset.filter_subset _ _)))
      (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
  have hsum_c_eval :
      ∑ l : Fin 32, F.Q x l * c l =
        3 * F.Q x 0 + F.Q x 1 + 3 * F.Q x 4 + F.Q x 5 +
        (∑ l ∈ uBlock 2, F.Q x l) + 4 * F.Q x 14 +
        (∑ l ∈ wSet, F.Q x l) + ∑ l ∈ F.setS, F.Q x l := by
    rw [sum_fin32_split, sum_uBlock0, sum_uBlock1, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc14]
    have hU2_s : ∑ l ∈ uBlock 2, F.Q x l * c l = ∑ l ∈ uBlock 2, F.Q x l :=
      Finset.sum_congr rfl fun l hl => by rw [hcU2 l hl, mul_one]
    have hw_s : ∑ l ∈ wSet, F.Q x l * c l = (∑ l ∈ wSet, F.Q x l) + ∑ l ∈ F.setS, F.Q x l := by
      have hterm : ∀ l ∈ wSet, F.Q x l * c l = F.Q x l + if l ∈ F.setS then F.Q x l else 0 := by
        intro l hl; dsimp [c]; rw [hsum_w l hl]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite,
        Finset.sum_const_zero, add_zero]
      congr 1; exact Finset.sum_congr (by ext l; simp; exact fun h => hS_sub_w h) fun _ _ => rfl
    rw [hU2_s, hw_s]; ring
  -- Express `∑_{U_2} Q[x, l] + ∑_{wSet} Q[x, l]` via `CardRowDeg(x)` and `CardFix(0, x), CardFix(1, x)`
  have hdeg := F.cardRowDeg x
  rw [sum_fin32_split] at hdeg
  have hcf0 := F.cardFix 0 x
  have hcf1 := F.cardFix 1 x
  rw [hsum_c_eval] at hsum_sq
  have hfc14 : fixC x 14 = 0 := by simp [fixC]
  rw [hfc14, add_zero] at hsum_sq
  by_cases hx8 : x.val < 8
  · rw [ite_eq_left hx8]
    have hx12 : x.val < 12 := by omega
    rw [ite_eq_left hx12] at hcf0 hcf1
    have hfd : fixDeg x = 1 := by simp [fixDeg, hx12]
    have hfc04 : fixC x 0 + fixC x 4 = 1 := by
      simp only [fixC, show x.val < 12 by omega, true_and]
      by_cases hx4' : x.val < 4
      · have h1 : x.val / 4 = 0 := by omega
        simp [h1]
      · have h1 : x.val / 4 = 1 := by omega
        simp [h1]
    omega
  · rw [ite_eq_right hx8]
    by_cases hx12 : x.val < 12
    · rw [ite_eq_left hx12]
      rw [ite_eq_left hx12] at hcf0 hcf1
      have hfd : fixDeg x = 1 := by simp [fixDeg, hx12]
      have hfc0 : fixC x 0 = 0 := by simp [fixC]; omega
      have hfc4 : fixC x 4 = 0 := by simp [fixC]; omega
      omega
    · rw [ite_eq_right hx12]
      rw [ite_eq_right hx12] at hcf0 hcf1
      have hfd : fixDeg x = 0 := by simp [fixDeg, hx12]
      have hfc0 : fixC x 0 = 0 := by simp [fixC, hx12]
      have hfc4 : fixC x 4 = 0 := by simp [fixC, hx12]
      omega

/-- **Corollary 3a (`biC_4` `Q = 1` Theorem B):**
Under a `Q[0, 4] = 1` collision `t_2(0) = t_2(4) = 14`, the mates `1` (of `0`) and `5` (of `4`)
satisfy **`Q[1, 5] = 0`**, and neither `1` nor `5` has any edge to `S`. -/
theorem case2_biC4_q1_impossible (h04 : F.Q 0 4 = 1) (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    {w₀ w₄ : Fin 32} (hw₀ : w₀ ∈ uBlock 2) (h0w₀ : F.Q 0 w₀ = 1)
    (hw₄ : w₄ ∈ uBlock 2) (h4w₄ : F.Q 4 w₄ = 1) :
    F.Q 1 5 = 0 ∧ (∀ l ∈ F.setS, F.Q 1 l = 0 ∧ F.Q 5 l = 0) := by
  have hm1 := case2_master_c22_identity F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄
    (x := 1) (by decide) (by decide) (by decide)
  have hm5 := case2_master_c22_identity F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄
    (x := 5) (by decide) (by decide) (by decide)
  have hint0 := F.Q_u0_internal
  have hint1 := F.Q_u1_internal
  have h10 : F.Q 1 0 = 1 := by rw [F.Q_symm]; exact hint0.1
  have h54 : F.Q 5 4 = 1 := by rw [F.Q_symm]; exact hint1.1
  have h11 : F.Q 1 1 = 0 := by rw [F.Q_diag 1]; simp
  have h55 : F.Q 5 5 = 0 := by rw [F.Q_diag 5]; simp
  simp only [show (1 : Fin 32).val < 8 by decide, show (5 : Fin 32).val < 8 by decide, ↓reduceIte,
    h10, h54, h11, h55] at hm1 hm5
  have h15 : F.Q 1 5 = 0 := by omega
  have hR1 : ∑ l ∈ F.setS, F.Q 1 l = 0 := by omega
  have hR5 : ∑ l ∈ F.setS, F.Q 5 l = 0 := by omega
  exact ⟨h15, fun l hl => ⟨Finset.sum_eq_zero_iff.mp hR1 l hl, Finset.sum_eq_zero_iff.mp hR5 l hl⟩⟩

/-- **Corollary 3b (`T ∩ S = ∅`):** neither triangle orbit `12` nor `13` can lie in `S`. -/
theorem case2_tBlock_disjoint_setS (h04 : F.Q 0 4 = 1) (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    {w₀ w₄ : Fin 32} (hw₀ : w₀ ∈ uBlock 2) (h0w₀ : F.Q 0 w₀ = 1)
    (hw₄ : w₄ ∈ uBlock 2) (h4w₄ : F.Q 4 w₄ = 1) :
    (12 : Fin 32) ∉ F.setS ∧ (13 : Fin 32) ∉ F.setS := by
  obtain ⟨_, _, _, _, _, hsum_w⟩ :=
    case2_w_partition_exact F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄
  have hnot : ∀ x : Fin 32, (x = 12 ∨ x = 13) → x ∉ F.setS := by
    intro x hx hxS
    have hx0 : x ≠ 0 := by rcases hx with rfl | rfl <;> decide
    have hx4 : x ≠ 4 := by rcases hx with rfl | rfl <;> decide
    have hx14 : x ≠ 14 := by rcases hx with rfl | rfl <;> decide
    have hxw : x ∈ wSet := by rcases hx with rfl | rfl <;> decide
    have hm := case2_master_c22_identity F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄ hx0 hx4 hx14
    have hsx : F.Q x 0 + F.Q x 4 + F.Q x 14 = 2 := by
      rw [F.Q_symm x 0, F.Q_symm x 4, F.Q_symm x 14, hsum_w x hxw, ite_eq_left hxS]
    have hdiag : F.Q x x = 2 := by rw [F.Q_diag x, ite_eq_left (by rcases hx with rfl | rfl <;> simp)]
    have hle : F.Q x x ≤ ∑ l ∈ F.setS, F.Q x l :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hxS
    have h8 : ¬ x.val < 8 := by rcases hx with rfl | rfl <;> decide
    have h12 : ¬ x.val < 12 := by rcases hx with rfl | rfl <;> decide
    rw [ite_eq_right h8, ite_eq_right h12, hsx] at hm
    omega
  exact ⟨hnot 12 (Or.inl rfl), hnot 13 (Or.inr rfl)⟩

/-- **Corollary 3c (`S` is Independent in `Q` and Non-Adjacent to `{1, 5}`):**
every `x ∈ S` lies in `I \ {14}` (`15 ≤ x.val`) and satisfies `Q[x, 1] = Q[x, 5] = 0` and
`Q[x, l] = 0` for all `l ∈ S`. -/
theorem case2_setS_independent (h04 : F.Q 0 4 = 1) (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    {w₀ w₄ : Fin 32} (hw₀ : w₀ ∈ uBlock 2) (h0w₀ : F.Q 0 w₀ = 1)
    (hw₄ : w₄ ∈ uBlock 2) (h4w₄ : F.Q 4 w₄ = 1)
    {x : Fin 32} (hxS : x ∈ F.setS) :
    15 ≤ x.val ∧ F.Q x 1 = 0 ∧ F.Q x 5 = 0 ∧ ∀ l ∈ F.setS, F.Q x l = 0 := by
  obtain ⟨_, _, _, _, _, hsum_w⟩ :=
    case2_w_partition_exact F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄
  obtain ⟨h12n, h13n⟩ := case2_tBlock_disjoint_setS F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄
  have hxw : x ∈ wSet :=
    Finset.union_subset (Finset.union_subset
      (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
      (Finset.inter_subset_left.trans (Finset.filter_subset _ _)))
      (Finset.inter_subset_left.trans (Finset.filter_subset _ _)) hxS
  have hx15 : 15 ≤ x.val := by
    have hmem := (Finset.mem_filter.mp hxw).2
    rcases hmem with h12 | h13 | h15
    · have hx12 : x = 12 := Fin.ext h12
      exact absurd (hx12 ▸ hxS) h12n
    · have hx13 : x = 13 := Fin.ext h13
      exact absurd (hx13 ▸ hxS) h13n
    · exact h15
  have hx0 : x ≠ 0 := fun h => by rw [h] at hx15; norm_num at hx15
  have hx4 : x ≠ 4 := fun h => by rw [h] at hx15; norm_num at hx15
  have hx14 : x ≠ 14 := fun h => by rw [h] at hx15; norm_num at hx15
  have hm := case2_master_c22_identity F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄ hx0 hx4 hx14
  have hsx : F.Q x 0 + F.Q x 4 + F.Q x 14 = 2 := by
    rw [F.Q_symm x 0, F.Q_symm x 4, F.Q_symm x 14, hsum_w x hxw, ite_eq_left hxS]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), hsx] at hm
  have hR : ∑ l ∈ F.setS, F.Q x l = 0 := by omega
  exact ⟨hx15, by omega, by omega, fun l hl => Finset.sum_eq_zero_iff.mp hR l hl⟩

/-- **Corollary 3d (`CardC22Rx(x)` Exact Linear Degree Equations):**
For every outer orbit `x ∉ {0, 1, 4, 5, 14} ∪ S`:
`∑_{l ∈ S} Q[x, l] + Q[x, 1] + Q[x, 5] = 3` if `x ∈ U_2`, and `= 4` otherwise. -/
theorem case2_cardC22Rx (h04 : F.Q 0 4 = 1) (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    {w₀ w₄ : Fin 32} (hw₀ : w₀ ∈ uBlock 2) (h0w₀ : F.Q 0 w₀ = 1)
    (hw₄ : w₄ ∈ uBlock 2) (h4w₄ : F.Q 4 w₄ = 1)
    {x : Fin 32} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hx4 : x ≠ 4) (hx5 : x ≠ 5) (hx14 : x ≠ 14)
    (hxS : x ∉ F.setS) :
    (∑ l ∈ F.setS, F.Q x l) + F.Q x 1 + F.Q x 5 =
      if 8 ≤ x.val ∧ x.val < 12 then 3 else 4 := by
  obtain ⟨hne, hU2_14, _, _, _, hsum_w⟩ :=
    case2_w_partition_exact F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄
  have hm := case2_master_c22_identity F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄ hx0 hx4 hx14
  have hu0 := F.Q_uBlock_unique (by decide) (show (4 : Fin 32) ∈ uBlock 1 by decide) (by omega : 1 ≤ F.Q 0 4)
  have hu4 := F.Q_uBlock_unique (by decide) (show (0 : Fin 32) ∈ uBlock 0 by decide)
    (by rw [F.Q_symm]; omega : 1 ≤ F.Q 4 0)
  have hu0w := F.Q_uBlock_unique (by decide) hw₀ (by omega : 1 ≤ F.Q 0 w₀)
  have hu4w := F.Q_uBlock_unique (by decide) hw₄ (by omega : 1 ≤ F.Q 4 w₄)
  have hint0 := F.Q_u0_internal
  have hint1 := F.Q_u1_internal
  have h14_0 := F.Q_u0_14_zero h014
  have h14_1 := F.Q_u1_14_zero h414
  by_cases hx8 : x.val < 8
  · rw [ite_eq_left hx8] at hm; rw [ite_eq_right (by omega)]
    have hsx0 : F.Q x 0 + F.Q x 4 + F.Q x 14 = 0 := by
      have hcases : x = 2 ∨ x = 3 ∨ x = 6 ∨ x = 7 := by
        have hv : x.val ≠ 0 ∧ x.val ≠ 1 ∧ x.val ≠ 4 ∧ x.val ≠ 5 :=
          ⟨fun h => hx0 (Fin.ext h), fun h => hx1 (Fin.ext h),
           fun h => hx4 (Fin.ext h), fun h => hx5 (Fin.ext h)⟩
        have : x.val = 2 ∨ x.val = 3 ∨ x.val = 6 ∨ x.val = 7 := by omega
        rcases this with h | h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [F.Q_symm 2 0, hint0.2.2.1, F.Q_symm 2 4, hu4.2 2 (by decide) (by decide),
          F.Q_symm 2 14, h14_0.2.1]
      · rw [F.Q_symm 3 0, hint0.2.2.2.1, F.Q_symm 3 4, hu4.2 3 (by decide) (by decide),
          F.Q_symm 3 14, h14_0.2.2]
      · rw [F.Q_symm 6 0, hu0.2 6 (by decide) (by decide), F.Q_symm 6 4, hint1.2.2.1,
          F.Q_symm 6 14, h14_1.2.1]
      · rw [F.Q_symm 7 0, hu0.2 7 (by decide) (by decide), F.Q_symm 7 4, hint1.2.2.2.1,
          F.Q_symm 7 14, h14_1.2.2]
    omega
  · by_cases hx12 : x.val < 12
    · rw [ite_eq_right hx8, ite_eq_left hx12] at hm; rw [ite_eq_left ⟨by omega, hx12⟩]
      have hxU2 : x ∈ uBlock 2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hsx1 : F.Q x 0 + F.Q x 4 + F.Q x 14 = 1 := by
        rw [F.Q_symm x 0, F.Q_symm x 4, F.Q_symm x 14, hU2_14 x hxU2]
        by_cases h0 : x = w₀
        · rw [h0]; simp [h0w₀, hu4w.2 w₀ hw₀ hne]
        · by_cases h4 : x = w₄
          · rw [h4]; simp [h4w₄, hu0w.2 w₄ hw₄ hne.symm]
          · simp [h0, h4, hu0w.2 x hxU2 h0, hu4w.2 x hxU2 h4]
      omega
    · rw [ite_eq_right hx8, ite_eq_right hx12] at hm; rw [ite_eq_right (by omega)]
      have hxw : x ∈ wSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h14' : x.val ≠ 14 := fun h => hx14 (Fin.ext h); omega⟩
      have hsx1 : F.Q x 0 + F.Q x 4 + F.Q x 14 = 1 := by
        rw [F.Q_symm x 0, F.Q_symm x 4, F.Q_symm x 14, hsum_w x hxw, ite_eq_right hxS]
      omega

/-- The `22`-vertex Hoffman coclique `C_22 = {v₂} ∪ orb(1) ∪ orb(5) ∪ ⋃_{s ∈ S} orb(s)`. -/
def Case2Frame.cocliqueC22 : Finset V :=
  {F.fix 2} ∪ F.orb 1 ∪ F.orb 5 ∪ F.setS.biUnion F.orb

/-- **Corollary 3e (Hoffman Coclique `C_22` Theorem):**
Under a `Q[0, 4] = 1` collision `t_2(0) = t_2(4) = 14`, the set
`C_22 = {v₂} ∪ orb(1) ∪ orb(5) ∪ ⋃_{s ∈ S} orb(s)` is a `g`-invariant independent set
(coclique) of exact size `22 = 99 · 4 / (14 + 4)` (meeting the Hoffman bound), and every
vertex `v ∉ C_22` has exact degree `4` into `C_22`. -/
theorem case2_hoffman_coclique_C22 (h04 : F.Q 0 4 = 1) (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    {w₀ w₄ : Fin 32} (hw₀ : w₀ ∈ uBlock 2) (h0w₀ : F.Q 0 w₀ = 1)
    (hw₄ : w₄ ∈ uBlock 2) (h4w₄ : F.Q 4 w₄ = 1) :
    F.cocliqueC22.card = 22 ∧
    (∀ u ∈ F.cocliqueC22, ∀ w ∈ F.cocliqueC22, ¬ G.Adj u w) ∧
    (∀ v : V, v ∉ F.cocliqueC22 → (G.neighborFinset v ∩ F.cocliqueC22).card = 4) ∧
    (∀ v ∈ F.cocliqueC22, g v ∈ F.cocliqueC22) := by
  obtain ⟨_, _, _, _, ⟨hZ1, hAC2, hBC2, _, _, _, hS5⟩, _⟩ :=
    case2_w_partition_exact F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄
  obtain ⟨hQ15, hQ15S⟩ := case2_biC4_q1_impossible F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄
  have hS_ge15 : ∀ s ∈ F.setS, 15 ≤ s.val := fun s hs =>
    (case2_setS_independent F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄ hs).1
  -- Orbit index set `C_orbs = {1, 5} ∪ S`
  let Corbs : Finset (Fin 32) := insert 1 (insert 5 F.setS)
  have h1_notS : (1 : Fin 32) ∉ F.setS := fun h => by have := hS_ge15 1 h; omega
  have h5_notS : (5 : Fin 32) ∉ F.setS := fun h => by have := hS_ge15 5 h; omega
  have hC_eq : F.cocliqueC22 = {F.fix 2} ∪ Corbs.biUnion F.orb := by
    ext v; simp [Case2Frame.cocliqueC22, Corbs, Finset.biUnion_insert, Finset.union_assoc]
  have hdisj_f : Disjoint ({F.fix 2} : Finset V) (Corbs.biUnion F.orb) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    rw [Finset.mem_singleton] at hv1; subst hv1
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv2
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hi
    exact F.fix_ne_orbVert 2 i s hs.symm
  have hpw_C : (Corbs : Set (Fin 32)).PairwiseDisjoint F.orb := fun _ _ _ _ hne => F.orb_disjoint hne
  -- (1) Cardinality = `22`
  have hcard : F.cocliqueC22.card = 22 := by
    rw [hC_eq, Finset.card_union_of_disjoint hdisj_f, Finset.card_singleton,
      Finset.card_biUnion hpw_C, Finset.sum_congr rfl fun i _ => F.orb_card i,
      Finset.sum_const, smul_eq_mul,
      Finset.card_insert_of_notMem (by simp [h1_notS]),
      Finset.card_insert_of_notMem h5_notS, hS5]
  -- Helper: `Q[i, j] = 0 ↔ ∀ s₁ s₂, ¬ G.Adj (orbVert i s₁) (orbVert j s₂)`
  have hQ_zero_iff : ∀ i j : Fin 32,
      F.Q i j = 0 ↔ ∀ s₁ s₂ : Fin 3, ¬ G.Adj (F.orbVert i s₁) (F.orbVert j s₂) := by
    intro i j; constructor
    · intro h0 s₁ s₂ hadj
      have hpos : 0 < (G.neighborFinset (F.orbVert i s₁) ∩ F.orb j).card :=
        Finset.card_pos.mpr ⟨F.orbVert j s₂, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj,
           Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
      rw [F.Q_shift_inv] at hpos; omega
    · intro hna; rw [F.Q_eq_filter_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs; exact hna 0 s (Finset.mem_filter.mp hs).2
  have hC_Q0 : ∀ i ∈ Corbs, ∀ j ∈ Corbs, F.Q i j = 0 := by
    intro i hi j hj
    simp only [Corbs, Finset.mem_insert] at hi hj
    rcases hi with rfl | rfl | hiS <;> rcases hj with rfl | rfl | hjS
    · rw [F.Q_diag 1]; simp
    · exact hQ15
    · exact (hQ15S j hjS).1
    · rw [F.Q_symm]; exact hQ15
    · rw [F.Q_diag 5]; simp
    · exact (hQ15S j hjS).2
    · exact (case2_setS_independent F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄ hiS).2.1
    · exact (case2_setS_independent F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄ hiS).2.2.1
    · exact (case2_setS_independent F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄ hiS).2.2.2 j hjS
  have hC_nadj_v2 : ∀ i ∈ Corbs, i.val / 4 ≠ 2 := by
    intro i hi; simp only [Corbs, Finset.mem_insert] at hi
    rcases hi with rfl | rfl | hiS
    · decide
    · decide
    · have := hS_ge15 i hiS; omega
  -- (2) Independence
  have hind : ∀ u ∈ F.cocliqueC22, ∀ w ∈ F.cocliqueC22, ¬ G.Adj u w := by
    intro u hu w hw hadj
    rw [hC_eq, Finset.mem_union] at hu hw
    rcases hu with hu2 | huO <;> rcases hw with hw2 | hwO
    · rw [Finset.mem_singleton] at hu2 hw2; subst hu2 hw2; exact G.loopless.irrefl _ hadj
    · rw [Finset.mem_singleton] at hu2; subst hu2
      obtain ⟨j, hjC, hjw⟩ := Finset.mem_biUnion.mp hwO
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hjw
      exact hC_nadj_v2 j hjC ((F.fix_adj_orbVert 2 j s).mp hadj)
    · rw [Finset.mem_singleton] at hw2; subst hw2
      obtain ⟨i, hiC, hiu⟩ := Finset.mem_biUnion.mp huO
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hiu
      exact hC_nadj_v2 i hiC ((F.fix_adj_orbVert 2 i s).mp hadj.symm)
    · obtain ⟨i, hiC, hiu⟩ := Finset.mem_biUnion.mp huO
      obtain ⟨j, hjC, hjw⟩ := Finset.mem_biUnion.mp hwO
      obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hiu
      obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp hjw
      exact (hQ_zero_iff i j).mp (hC_Q0 i hiC j hjC) s₁ s₂ hadj
  -- (3) Every `v ∉ C_22` has exact degree `4` into `C_22`
  have hdeg4 : ∀ v : V, v ∉ F.cocliqueC22 → (G.neighborFinset v ∩ F.cocliqueC22).card = 4 := by
    intro v hv
    have hsplit_deg : (G.neighborFinset v ∩ F.cocliqueC22).card =
        (G.neighborFinset v ∩ {F.fix 2}).card + ∑ j ∈ Corbs, (G.neighborFinset v ∩ F.orb j).card := by
      rw [hC_eq, Finset.inter_union_distrib_left,
        Finset.card_union_of_disjoint (hdisj_f.mono Finset.inter_subset_right Finset.inter_subset_right),
        Finset.inter_biUnion, Finset.card_biUnion (fun _ h₁ _ h₂ hne =>
          (hpw_C h₁ h₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right)]
    rw [hsplit_deg]
    obtain ⟨x, rfl⟩ := F.vert_bij.2 v
    rcases x with r | ⟨i, s⟩
    · -- Fixed vertex `F.fix r` (`r ∈ {0, 1}` since `F.fix 2 ∈ C_22`)
      have hr2 : r ≠ 2 := fun h => hv (by subst h; rw [hC_eq]; simp)
      have hfix_hit : (G.neighborFinset (F.fix r) ∩ {F.fix 2}).card = 1 := by
        have hEq : G.neighborFinset (F.fix r) ∩ {F.fix 2} = {F.fix 2} :=
          Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr
            ((SimpleGraph.mem_neighborFinset G _ _).mpr (F.fix_adj r 2 hr2)))
        rw [hEq, Finset.card_singleton]
      have horb_hit : ∀ j : Fin 32, (G.neighborFinset (F.fix r) ∩ F.orb j).card =
          if j.val / 4 = r.val then 3 else 0 := by
        intro j
        by_cases hjr : j.val / 4 = r.val
        · rw [ite_eq_left hjr]
          have hEq : G.neighborFinset (F.fix r) ∩ F.orb j = F.orb j :=
            Finset.inter_eq_right.mpr fun w hw => by
              obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hw
              exact (SimpleGraph.mem_neighborFinset G _ _).mpr ((F.fix_adj_orbVert r j t).mpr hjr)
          rw [hEq, F.orb_card j]
        · rw [ite_eq_right hjr, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
          exact hjr ((F.fix_adj_orbVert r j t).mp
            ((SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hw).1))
      rw [hfix_hit, Finset.sum_congr rfl fun j _ => horb_hit j]
      rw [Finset.sum_insert (by simp [h1_notS]), Finset.sum_insert h5_notS]
      have hS_zero : ∑ j ∈ F.setS, (if j.val / 4 = r.val then 3 else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have := hS_ge15 j hj; rw [ite_eq_right (by omega)]
      rw [hS_zero, add_zero]
      fin_cases r
      · decide
      · decide
      · exact (hr2 rfl).elim
    · -- Orbit vertex `F.orbVert i s` with `i ∉ Corbs`
      have hiC : i ∉ Corbs := fun hm => hv (by
        rw [hC_eq]; exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, hm, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩))
      have hi1 : i ≠ 1 := fun h => hiC (by subst h; simp [Corbs])
      have hi5 : i ≠ 5 := fun h => hiC (by subst h; simp [Corbs])
      have hiS : i ∉ F.setS := fun h => hiC (by simp [Corbs, h])
      have hfix_hit : (G.neighborFinset (F.orbVert i s) ∩ {F.fix 2}).card =
          if i.val / 4 = 2 then 1 else 0 := by
        by_cases h2 : i.val / 4 = 2
        · rw [ite_eq_left h2]
          have hEq : G.neighborFinset (F.orbVert i s) ∩ {F.fix 2} = {F.fix 2} :=
            Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr
              ((SimpleGraph.mem_neighborFinset G _ _).mpr ((F.fix_adj_orbVert 2 i s).mpr h2).symm))
          rw [hEq, Finset.card_singleton]
        · rw [ite_eq_right h2, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
          rw [Finset.mem_singleton] at hw2; subst hw2
          exact h2 ((F.fix_adj_orbVert 2 i s).mp ((SimpleGraph.mem_neighborFinset G _ _).mp hw1).symm)
      have horb_sum : ∑ j ∈ Corbs, (G.neighborFinset (F.orbVert i s) ∩ F.orb j).card =
          F.Q i 1 + F.Q i 5 + ∑ j ∈ F.setS, F.Q i j := by
        rw [Finset.sum_congr rfl fun j _ => F.Q_shift_inv i j s,
          Finset.sum_insert (by simp [h1_notS]), Finset.sum_insert h5_notS]; omega
      change (G.neighborFinset (F.orbVert i s) ∩ {F.fix 2}).card +
        ∑ j ∈ Corbs, (G.neighborFinset (F.orbVert i s) ∩ F.orb j).card = 4
      rw [hfix_hit, horb_sum]
      by_cases hi0 : i = 0
      · subst hi0
        have hint0 := F.Q_u0_internal
        have hu0 := F.Q_uBlock_unique (by decide) (show (4 : Fin 32) ∈ uBlock 1 by decide) (by omega : 1 ≤ F.Q 0 4)
        have hsumS : ∑ j ∈ F.setS, F.Q 0 j = 3 := by
          have hS_split : F.setS = F.partZ ∪ F.partAC ∪ F.partBC := rfl
          have hd_Z_AC : Disjoint F.partZ F.partAC := by
            rw [Finset.disjoint_left]; intro y hy1 hy2
            have hI3 := (case2_w_partition_exact F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄).2.2.1
            exact Finset.notMem_empty y (hI3 ▸ Finset.mem_inter.mpr ⟨hy1, (Finset.mem_inter.mp hy2).2⟩)
          have hd_Z_BC : Disjoint F.partZ F.partBC := by
            rw [Finset.disjoint_left]; intro y hy1 hy2
            have hI3 := (case2_w_partition_exact F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄).2.2.1
            exact Finset.notMem_empty y (hI3 ▸ Finset.mem_inter.mpr ⟨hy1, (Finset.mem_inter.mp hy2).2⟩)
          have hd_AC_BC : Disjoint F.partAC F.partBC := by
            rw [Finset.disjoint_left]; intro y hy1 hy2
            have hI3 := (case2_w_partition_exact F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄).2.2.1
            exact Finset.notMem_empty y (hI3 ▸ Finset.mem_inter.mpr
              ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy1).1, (Finset.mem_inter.mp hy2).1⟩,
               (Finset.mem_inter.mp hy1).2⟩)
          rw [hS_split, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_Z_BC, hd_AC_BC⟩),
            Finset.sum_union hd_Z_AC]
          have h1 : ∑ j ∈ F.partZ, F.Q 0 j = 1 := by
            have hq : ∀ j ∈ F.partZ, F.Q 0 j = 1 := fun j hj =>
              (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
            rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, hZ1]
          have h2 : ∑ j ∈ F.partAC, F.Q 0 j = 2 := by
            have hq : ∀ j ∈ F.partAC, F.Q 0 j = 1 := fun j hj =>
              (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
            rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, hAC2]
          have h3 : ∑ j ∈ F.partBC, F.Q 0 j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hI3 := (case2_w_partition_exact F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄).2.2.1
            have hjw : j ∈ wSet := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).1
            have hle := (F.Q_0_4_14_le_one_on_wSet h014 h414 hjw).1
            have hne1 : F.Q 0 j ≠ 1 := fun hq1 =>
              Finset.notMem_empty j (hI3 ▸ Finset.mem_inter.mpr
                ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hjw, hq1⟩, (Finset.mem_inter.mp hj).1⟩,
                 (Finset.mem_inter.mp hj).2⟩)
            omega
          rw [h1, h2, h3]
        rw [hint0.1, hu0.2 5 (by decide) (by decide), hsumS]; decide
      · by_cases hi4 : i = 4
        · subst hi4
          have hint1 := F.Q_u1_internal
          have hu4 := F.Q_uBlock_unique (by decide) (show (0 : Fin 32) ∈ uBlock 0 by decide)
            (by rw [F.Q_symm]; omega : 1 ≤ F.Q 4 0)
          have hsumS : ∑ j ∈ F.setS, F.Q 4 j = 3 := by
            have hI3 := (case2_w_partition_exact F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄).2.2.1
            have hd_Z_AC : Disjoint F.partZ F.partAC := by
              rw [Finset.disjoint_left]; intro y hy1 hy2
              exact Finset.notMem_empty y (hI3 ▸ Finset.mem_inter.mpr ⟨hy1, (Finset.mem_inter.mp hy2).2⟩)
            have hd_Z_BC : Disjoint F.partZ F.partBC := by
              rw [Finset.disjoint_left]; intro y hy1 hy2
              exact Finset.notMem_empty y (hI3 ▸ Finset.mem_inter.mpr ⟨hy1, (Finset.mem_inter.mp hy2).2⟩)
            have hd_AC_BC : Disjoint F.partAC F.partBC := by
              rw [Finset.disjoint_left]; intro y hy1 hy2
              exact Finset.notMem_empty y (hI3 ▸ Finset.mem_inter.mpr
                ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy1).1, (Finset.mem_inter.mp hy2).1⟩,
                 (Finset.mem_inter.mp hy1).2⟩)
            rw [Case2Frame.setS, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_Z_BC, hd_AC_BC⟩),
              Finset.sum_union hd_Z_AC]
            have h1 : ∑ j ∈ F.partZ, F.Q 4 j = 1 := by
              have hq : ∀ j ∈ F.partZ, F.Q 4 j = 1 := fun j hj =>
                (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
              rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, hZ1]
            have h2 : ∑ j ∈ F.partAC, F.Q 4 j = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hjw : j ∈ wSet := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).1
              have hle := (F.Q_0_4_14_le_one_on_wSet h014 h414 hjw).2.1
              have hne1 : F.Q 4 j ≠ 1 := fun hq1 =>
                Finset.notMem_empty j (hI3 ▸ Finset.mem_inter.mpr
                  ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hj).1, Finset.mem_filter.mpr ⟨hjw, hq1⟩⟩,
                   (Finset.mem_inter.mp hj).2⟩)
              omega
            have h3 : ∑ j ∈ F.partBC, F.Q 4 j = 2 := by
              have hq : ∀ j ∈ F.partBC, F.Q 4 j = 1 := fun j hj =>
                (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
              rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, hBC2]
            rw [h1, h2, h3]
          rw [hu4.2 1 (by decide) (by decide), hint1.1, hsumS]; decide
        · by_cases hi14 : i = 14
          · subst hi14
            have h14_0 := F.Q_u0_14_zero h014
            have h14_1 := F.Q_u1_14_zero h414
            have hsumS : ∑ j ∈ F.setS, F.Q 14 j = 4 := by
              have hI3 := (case2_w_partition_exact F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄).2.2.1
              have hd_Z_AC : Disjoint F.partZ F.partAC := by
                rw [Finset.disjoint_left]; intro y hy1 hy2
                exact Finset.notMem_empty y (hI3 ▸ Finset.mem_inter.mpr ⟨hy1, (Finset.mem_inter.mp hy2).2⟩)
              have hd_Z_BC : Disjoint F.partZ F.partBC := by
                rw [Finset.disjoint_left]; intro y hy1 hy2
                exact Finset.notMem_empty y (hI3 ▸ Finset.mem_inter.mpr ⟨hy1, (Finset.mem_inter.mp hy2).2⟩)
              have hd_AC_BC : Disjoint F.partAC F.partBC := by
                rw [Finset.disjoint_left]; intro y hy1 hy2
                exact Finset.notMem_empty y (hI3 ▸ Finset.mem_inter.mpr
                  ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy1).1, (Finset.mem_inter.mp hy2).1⟩,
                   (Finset.mem_inter.mp hy1).2⟩)
              rw [Case2Frame.setS, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_Z_BC, hd_AC_BC⟩),
                Finset.sum_union hd_Z_AC]
              have h1 : ∑ j ∈ F.partZ, F.Q 14 j = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                have hjw : j ∈ wSet := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).1
                have hle := (F.Q_0_4_14_le_one_on_wSet h014 h414 hjw).2.2
                have hne1 : F.Q 14 j ≠ 1 := fun hq1 =>
                  Finset.notMem_empty j (hI3 ▸ Finset.mem_inter.mpr
                    ⟨hj, Finset.mem_filter.mpr ⟨hjw, hq1⟩⟩)
                omega
              have h2 : ∑ j ∈ F.partAC, F.Q 14 j = 2 := by
                have hq : ∀ j ∈ F.partAC, F.Q 14 j = 1 := fun j hj =>
                  (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
                rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, hAC2]
              have h3 : ∑ j ∈ F.partBC, F.Q 14 j = 2 := by
                have hq : ∀ j ∈ F.partBC, F.Q 14 j = 1 := fun j hj =>
                  (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
                rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, hBC2]
              rw [h1, h2, h3]
            rw [h14_0.1, h14_1.1, hsumS]; decide
          · have hrx := case2_cardC22Rx F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄ hi0 hi1 hi4 hi5 hi14 hiS
            by_cases hU2 : 8 ≤ i.val ∧ i.val < 12
            · rw [ite_eq_left (by omega : i.val / 4 = 2)]
              rw [ite_eq_left hU2] at hrx; omega
            · rw [ite_eq_right (by omega : ¬ i.val / 4 = 2)]
              rw [ite_eq_right hU2] at hrx; omega
  -- (4) `g`-invariance of `C_22`
  have hinv : ∀ v ∈ F.cocliqueC22, g v ∈ F.cocliqueC22 := by
    intro v hv
    rw [hC_eq, Finset.mem_union] at hv ⊢
    rcases hv with hv2 | hvO
    · rw [Finset.mem_singleton] at hv2; subst hv2
      exact Or.inl (by rw [F.fix_fixed 2]; exact Finset.mem_singleton_self _)
    · obtain ⟨i, hiC, hvi⟩ := Finset.mem_biUnion.mp hvO
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hvi
      refine Or.inr (Finset.mem_biUnion.mpr ⟨i, hiC, Finset.mem_image.mpr ⟨s + 1, Finset.mem_univ _, ?_⟩⟩)
      exact (g_pow_succ_fin3 F.hg3 s (F.rep i)).symm
  exact ⟨hcard, hind, hdeg4, hinv⟩

/-! ### Section 6: Exact `107`-Case `parts5` Enumeration -/

/-- Part index `0..5` in the exact `W`-partition (`0=Z, 1=AC, 2=BC, 3=A', 4=B', 5=C'`). -/
def Case2Frame.partOf (l : Fin 32) : Fin 6 :=
  if l ∈ F.partZ then 0
  else if l ∈ F.partAC then 1
  else if l ∈ F.partBC then 2
  else if l ∈ F.partA' then 3
  else if l ∈ F.partB' then 4
  else 5

/-- Capacity of each of the `6` parts `[1, 2, 2, 5, 5, 4]`. -/
def partCap : Fin 6 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 5
  | 4 => 5
  | 5 => 4

/-- Canonical `parts5` domain for `(p₁₂, p₁₃, p₁₅, p₁₆, p₁₇)`:
- `p₁₂, p₁₃ ∈ {3, 4, 5}` with `p₁₂ ≤ p₁₃` (`T ∩ S = ∅` + `12 ↔ 13` symmetry),
- `p₁₅ ∈ {4, 5}` (`Q[0, 15] = 0` and `Q[1, 15] = 2 ⇒ 15 ∉ S`),
- `p₁₆, p₁₇ ∈ {2, 4, 5}` (`Q[0, 16] = Q[0, 17] = 0`),
- capacity check `count(p) ≤ partCap(p)` for all `p : Fin 6`. -/
def case2Parts5Domain : Finset (Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  (({3, 4, 5} : Finset (Fin 6)) ×ˢ ({3, 4, 5} : Finset (Fin 6)) ×ˢ
    ({4, 5} : Finset (Fin 6)) ×ˢ ({2, 4, 5} : Finset (Fin 6)) ×ˢ
    ({2, 4, 5} : Finset (Fin 6))).filter fun t =>
    let (p12, p13, p15, p16, p17) := t
    p12 ≤ p13 ∧ ∀ p : Fin 6, ([p12, p13, p15, p16, p17].count p) ≤ partCap p

private lemma list_count_five_eq (a b c d e p : Fin 6) :
    [a, b, c, d, e].count p =
      (if a = p then 1 else 0) + (if b = p then 1 else 0) + (if c = p then 1 else 0) +
        (if d = p then 1 else 0) + (if e = p then 1 else 0) := by
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

private lemma parts5_cap_iff {p12 p13 p15 p16 p17 : Fin 6}
    (h12 : p12 = 3 ∨ p12 = 4 ∨ p12 = 5) (h13 : p13 = 3 ∨ p13 = 4 ∨ p13 = 5)
    (h15 : p15 = 4 ∨ p15 = 5) (h16 : p16 = 2 ∨ p16 = 4 ∨ p16 = 5)
    (h17 : p17 = 2 ∨ p17 = 4 ∨ p17 = 5) :
    (∀ p : Fin 6, ([p12, p13, p15, p16, p17].count p) ≤ partCap p) ↔
      ¬ (p12 = 5 ∧ p13 = 5 ∧ p15 = 5 ∧ p16 = 5 ∧ p17 = 5) := by
  constructor
  · intro hall ⟨e12, e13, e15, e16, e17⟩
    have h5 := hall 5
    rw [e12, e13, e15, e16, e17, list_count_five_eq] at h5
    simp [partCap] at h5
  · intro hnot5 p
    rw [list_count_five_eq]
    fin_cases p <;> dsimp [partCap]
    · have ha : p12 ≠ 0 := by rcases h12 with rfl | rfl | rfl <;> decide
      have hb : p13 ≠ 0 := by rcases h13 with rfl | rfl | rfl <;> decide
      have hc : p15 ≠ 0 := by rcases h15 with rfl | rfl <;> decide
      have hd : p16 ≠ 0 := by rcases h16 with rfl | rfl | rfl <;> decide
      have he : p17 ≠ 0 := by rcases h17 with rfl | rfl | rfl <;> decide
      simp [ha, hb, hc, hd, he]
    · have ha : p12 ≠ 1 := by rcases h12 with rfl | rfl | rfl <;> decide
      have hb : p13 ≠ 1 := by rcases h13 with rfl | rfl | rfl <;> decide
      have hc : p15 ≠ 1 := by rcases h15 with rfl | rfl <;> decide
      have hd : p16 ≠ 1 := by rcases h16 with rfl | rfl | rfl <;> decide
      have he : p17 ≠ 1 := by rcases h17 with rfl | rfl | rfl <;> decide
      simp [ha, hb, hc, hd, he]
    · have ha : p12 ≠ 2 := by rcases h12 with rfl | rfl | rfl <;> decide
      have hb : p13 ≠ 2 := by rcases h13 with rfl | rfl | rfl <;> decide
      have hc : p15 ≠ 2 := by rcases h15 with rfl | rfl <;> decide
      simp only [ha, hb, hc, ↓reduceIte, zero_add]
      split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs
      · exfalso; exact hnot5 ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
      all_goals omega

/-- Exact `107`-case count for the canonical `parts5` domain (`6 · 2 · 3 · 3 - 1 = 107`). -/
theorem card_case2Parts5Domain : case2Parts5Domain.card = 107 := by
  let pairs345 : Finset (Fin 6 × Fin 6) := {(3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)}
  let s45 : Finset (Fin 6) := {4, 5}
  let s245 : Finset (Fin 6) := {2, 4, 5}
  let prodSet : Finset (Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
    (pairs345 ×ˢ (s45 ×ˢ (s245 ×ˢ s245))).image fun x => (x.1.1, x.1.2, x.2.1, x.2.2.1, x.2.2.2)
  have hinj : Function.Injective
      (fun x : (Fin 6 × Fin 6) × (Fin 6 × (Fin 6 × Fin 6)) =>
        (x.1.1, x.1.2, x.2.1, x.2.2.1, x.2.2.2)) := by
    rintro ⟨⟨a₁, b₁⟩, c₁, d₁, e₁⟩ ⟨⟨a₂, b₂⟩, c₂, d₂, e₂⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
  have hmem_pairs : ∀ a b : Fin 6, (a, b) ∈ pairs345 ↔
      (a = 3 ∨ a = 4 ∨ a = 5) ∧ (b = 3 ∨ b = 4 ∨ b = 5) ∧ a ≤ b := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hEq : case2Parts5Domain = prodSet.erase (5, 5, 5, 5, 5) := by
    ext ⟨a, b, c, d, e⟩
    simp only [case2Parts5Domain, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_erase, prodSet, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb, hc, hd, he⟩, hab, hcap⟩
      have hne5 : ¬ (a = 5 ∧ b = 5 ∧ c = 5 ∧ d = 5 ∧ e = 5) :=
        (parts5_cap_iff ha hb hc hd he).mp hcap
      refine ⟨fun h => hne5 (by simpa [Prod.mk.injEq] using h),
        ⟨(a, b), c, d, e⟩, ⟨(hmem_pairs a b).mpr ⟨ha, hb, hab⟩, ?_, ?_, ?_⟩,
        rfl, rfl, rfl, rfl, rfl⟩
      · simp [s45, hc]
      · simp [s245, hd]
      · simp [s245, he]
    · rintro ⟨hne5, ⟨⟨a', b'⟩, c', d', e'⟩, ⟨hp, hc', hd', he'⟩, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨ha, hb, hab⟩ := (hmem_pairs a' b').mp hp
      have hc : c' = 4 ∨ c' = 5 := by simpa [s45] using hc'
      have hd : d' = 2 ∨ d' = 4 ∨ d' = 5 := by simpa [s245] using hd'
      have he : e' = 2 ∨ e' = 4 ∨ e' = 5 := by simpa [s245] using he'
      have hne5' : ¬ (a' = 5 ∧ b' = 5 ∧ c' = 5 ∧ d' = 5 ∧ e' = 5) := by
        rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; exact hne5 rfl
      exact ⟨⟨ha, hb, hc, hd, he⟩, hab, (parts5_cap_iff ha hb hc hd he).mpr hne5'⟩
  have h5_mem : ((5 : Fin 6), (5 : Fin 6), (5 : Fin 6), (5 : Fin 6), (5 : Fin 6)) ∈ prodSet :=
    Finset.mem_image.mpr ⟨((5, 5), 5, 5, 5), by simp [pairs345, s45, s245], rfl⟩
  have hp_card : pairs345.card = 6 := by
    dsimp only [pairs345]
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
      Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
      Finset.card_pair (by decide)]
  have h45_card : s45.card = 2 := Finset.card_pair (by decide)
  have h245_card : s245.card = 3 := by
    dsimp only [s245]
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  rw [hEq, Finset.card_erase_of_mem h5_mem, Finset.card_image_of_injective _ hinj,
    Finset.card_product, Finset.card_product, Finset.card_product, hp_card, h45_card, h245_card]

/-- Under a normalized `Q[0, 4] = 1` collision (`t_2(0) = t_2(4) = 14`, `t_2(1) = 15`,
`t_2(2) = 16`, `t_2(3) = 17`, `partOf 12 ≤ partOf 13`), the 5-tuple
`(partOf 12, partOf 13, partOf 15, partOf 16, partOf 17)` lies in `case2Parts5Domain`. -/
theorem case2_parts5_mem_domain (h04 : F.Q 0 4 = 1) (h014 : F.Q 0 14 = 2) (h414 : F.Q 4 14 = 2)
    (h115 : F.Q 1 15 = 2) (h216 : F.Q 2 16 = 2) (h317 : F.Q 3 17 = 2)
    {w₀ w₄ : Fin 32} (hw₀ : w₀ ∈ uBlock 2) (h0w₀ : F.Q 0 w₀ = 1)
    (hw₄ : w₄ ∈ uBlock 2) (h4w₄ : F.Q 4 w₄ = 1)
    (hsym : F.partOf 12 ≤ F.partOf 13) :
    (F.partOf 12, F.partOf 13, F.partOf 15, F.partOf 16, F.partOf 17) ∈ case2Parts5Domain := by
  obtain ⟨_, _, hI3, hUeq, ⟨hZ1, hAC2, hBC2, hA'5, hB'5, hC'4, _⟩, _⟩ :=
    case2_w_partition_exact F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄
  obtain ⟨h12n, h13n⟩ := case2_tBlock_disjoint_setS F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄
  obtain ⟨_, hQ15S⟩ := case2_biC4_q1_impossible F h04 h014 h414 hw₀ h0w₀ hw₄ h4w₄
  -- `Q[0, 15] = Q[0, 16] = Q[0, 17] = 0` from `CardFix(0, 15/16/17)`
  have hQ0_15 : F.Q 0 15 = 0 := by
    have h := F.cardFix 0 15
    rw [ite_eq_right (by decide), sum_uBlock0, F.Q_symm 15 1, h115, F.Q_symm 15 0] at h; omega
  have hQ0_16 : F.Q 0 16 = 0 := by
    have h := F.cardFix 0 16
    rw [ite_eq_right (by decide), sum_uBlock0, F.Q_symm 16 2, h216, F.Q_symm 16 0] at h; omega
  have hQ0_17 : F.Q 0 17 = 0 := by
    have h := F.cardFix 0 17
    rw [ite_eq_right (by decide), sum_uBlock0, F.Q_symm 17 3, h317, F.Q_symm 17 0] at h; omega
  have h15_notS : (15 : Fin 32) ∉ F.setS := fun h => by
    have := (hQ15S 15 h).1; omega
  have hpart_notS : ∀ l ∈ wSet, l ∉ F.setS → F.partOf l = 3 ∨ F.partOf l = 4 ∨ F.partOf l = 5 := by
    intro l _ hlS
    have hZ : l ∉ F.partZ := fun h => hlS (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hAC : l ∉ F.partAC := fun h => hlS (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hBC : l ∉ F.partBC := fun h => hlS (Finset.mem_union_right _ h)
    dsimp [Case2Frame.partOf]
    rw [ite_eq_right hZ, ite_eq_right hAC, ite_eq_right hBC]
    split_ifs <;> simp
  have hpart_notA : ∀ l ∈ wSet, F.Q 0 l = 0 → F.partOf l = 2 ∨ F.partOf l = 4 ∨ F.partOf l = 5 := by
    intro l _ hq0
    have hlA : l ∉ F.setA := fun h => by have := (Finset.mem_filter.mp h).2; omega
    have hZ : l ∉ F.partZ := fun h => hlA (Finset.mem_inter.mp h).1
    have hAC : l ∉ F.partAC := fun h => hlA (Finset.mem_inter.mp h).1
    have hA' : l ∉ F.partA' := fun h => hlA (Finset.mem_sdiff.mp h).1
    dsimp [Case2Frame.partOf]
    rw [ite_eq_right hZ, ite_eq_right hAC, ite_eq_right hA']
    split_ifs <;> simp
  have hp12 := hpart_notS 12 (by decide) h12n
  have hp13 := hpart_notS 13 (by decide) h13n
  have hp15 : F.partOf 15 = 4 ∨ F.partOf 15 = 5 := by
    have h1 := hpart_notS 15 (by decide) h15_notS
    have h2 := hpart_notA 15 (by decide) hQ0_15
    rcases h1 with h | h | h <;> rcases h2 with h' | h' | h'
    · exact absurd (h.symm.trans h') (by decide)
    · exact Or.inl h'
    · exact Or.inr h'
    · exact absurd (h.symm.trans h') (by decide)
    · exact Or.inl h'
    · exact Or.inr h'
    · exact absurd (h.symm.trans h') (by decide)
    · exact Or.inl h'
    · exact Or.inr h'
  have hp16 := hpart_notA 16 (by decide) hQ0_16
  have hp17 := hpart_notA 17 (by decide) hQ0_17
  -- If `partOf l = 5`, then `l ∈ partC'` (for `l ∈ wSet`)
  have hmem_C' : ∀ l ∈ wSet, F.partOf l = 5 → l ∈ F.partC' := by
    intro l hlw hp5
    have hU : l ∈ F.setA ∪ F.setB ∪ F.setC := hUeq.symm ▸ hlw
    dsimp [Case2Frame.partOf] at hp5
    split_ifs at hp5 with hZ hAC hBC hA' hB'
    all_goals try exact absurd hp5 (by decide)
    have hnotA : l ∉ F.setA := fun hA => by
      by_cases hB : l ∈ F.setB
      · exact hZ (Finset.mem_inter.mpr ⟨hA, hB⟩)
      · by_cases hC : l ∈ F.setC
        · exact hAC (Finset.mem_inter.mpr ⟨hA, hC⟩)
        · exact hA' (Finset.mem_sdiff.mpr ⟨hA, by simp [hB, hC]⟩)
    have hnotB : l ∉ F.setB := fun hB => by
      by_cases hC : l ∈ F.setC
      · exact hBC (Finset.mem_inter.mpr ⟨hB, hC⟩)
      · exact hB' (Finset.mem_sdiff.mpr ⟨hB, by simp [hnotA, hC]⟩)
    have hC : l ∈ F.setC := by
      rcases Finset.mem_union.mp hU with hAB | hC
      · rcases Finset.mem_union.mp hAB with hA | hB
        · exact absurd hA hnotA
        · exact absurd hB hnotB
      · exact hC
    exact Finset.mem_sdiff.mpr ⟨hC, by simp [hnotA, hnotB]⟩
  -- Only `(5, 5, 5, 5, 5)` could violate capacity `|C'| = 4`
  have hnot_all5 : ¬ (F.partOf 12 = 5 ∧ F.partOf 13 = 5 ∧ F.partOf 15 = 5 ∧
      F.partOf 16 = 5 ∧ F.partOf 17 = 5) := by
    rintro ⟨h12, h13, h15, h16, h17⟩
    have hsub : ({12, 13, 15, 16, 17} : Finset (Fin 32)) ⊆ F.partC' := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hmem_C' 12 (by decide) h12
      · exact hmem_C' 13 (by decide) h13
      · exact hmem_C' 15 (by decide) h15
      · exact hmem_C' 16 (by decide) h16
      · exact hmem_C' 17 (by decide) h17
    have hle := Finset.card_le_card hsub
    have hc5 : ({12, 13, 15, 16, 17} : Finset (Fin 32)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
        Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
    omega
  dsimp only [case2Parts5Domain]
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product,
    Finset.mem_product]
  refine ⟨⟨by simpa using hp12, by simpa using hp13, by simpa using hp15,
    by simpa using hp16, by simpa using hp17⟩,
    hsym, (parts5_cap_iff hp12 hp13 hp15 hp16 hp17).mpr hnot_all5⟩

end Case2Algebra

end Case2Coclique

end Graphs.Conway99
